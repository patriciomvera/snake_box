import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s34814 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473749) (lf 7674701306558673305632) (lf 90117)) (node (lf 1035920284480454790) (lf 6862999537914772619308) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 16107839688) (lf 117653516222542) (lf 16107839688) (lf 16107839688)) (node (lf 9224444023323630321834) (lf 82472767504396) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1006739467) (lf 3441021) (lf 8117504232420335550502) (lf 1006739467)) (node (lf 11216124826914660876304) (lf 125356405981236) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 8120901719) (lf 9298194958719975735382) (lf 8120901719) (lf 8120901719)) (node (lf 2056437) (lf 7674566188674247294990) (lf 2056437) (lf 2056437))) (node (node (lf 10182836929063844724740) (lf 17046683655) (lf 8117504248913009967172) (lf 10182836929063844724740)) (node (lf 136901614280873) (lf 136355548954736) (lf 136901614280873) (lf 136901614280873)) (node (lf 8523604059) (lf 1022408384944848918) (lf 8523604059) (lf 8523604059)) (node (lf 136905641107641) (lf 8191147083631627206676) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 2214813719) (lf 136347495596039) (lf 2214813719) (lf 2214813719)) (node (lf 98531217821732469624815622) (lf 5637783606) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9076870068535266394278) (lf 1022421581366280248) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3326229) (lf 7969849206241004863510) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1335435) (lf 3539291) (lf 8560289137286418513952) (lf 1335435)) (node (lf 12416524455) (lf 1144008871808253996) (lf 12416524455) (lf 12416524455)) (node (lf 14430134419) (lf 1135026961187029070) (lf 14430134419) (lf 14430134419)) (node (lf 15906676909) (lf 972854491232043020) (lf 15906676909) (lf 15906676909))) (node (node (lf 9887652990688889487364) (lf 94567060127788) (lf 107763951239216) (lf 9887652990688889487364)) (node (lf 12550824099) (lf 17046683702) (lf 12550824099) (lf 12550824099)) (node (lf 136354006106264) (lf 9298194966416557129828) (lf 136354006106264) (lf 136354006106264)) (node (lf 8389599349) (lf 7674638246268285353998) (lf 8389599349) (lf 8389599349))) (node (node (lf 1677910037) (lf 8926167094) (lf 122059079008326) (lf 1677910037)) (node (lf 1126004372998078618) (lf 837768491972378676) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6376071201) (lf 1022421579353014298) (lf 6376071201) (lf 6376071201)) (node (lf 2056379) (lf 7969930269934786052116) (lf 2056379) (lf 2056379))) (node (node (lf 4228046863) (lf 1080983766396960858) (lf 4228046863) (lf 4228046863)) (node (lf 5973352521) (lf 1117012562409111606) (lf 5973352521) (lf 5973352521)) (node (lf 108807751456828358694338600) (lf 16845881406) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3457325) (lf 8560289131788860375062) (lf 3457325) (lf 3457325)))) (node (node (node (lf 188423) (lf 3457383) (lf 8560118002699601379364) (lf 188423)) (node (lf 12550774955) (lf 981879282807242796) (lf 12550774955) (lf 12550774955)) (node (lf 52232775721031) (lf 1144031961552699476) (lf 52232775721031) (lf 52232775721031)) (node (lf 62129454063665) (lf 5903624714399380570126) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3288473613) (lf 12080685108) (lf 8117504242315940200504) (lf 3288473613)) (node (lf 101716973740181) (lf 16107044942) (lf 101716973740181) (lf 101716973740181)) (node (lf 9224371956933029609626) (lf 1022413881831981068) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1135043461982748852) (lf 107761669537806) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 14563877013) (lf 102263641767994) (lf 127558113624156) (lf 14563877013)) (node (lf 8523341879) (lf 1116991671688134708) (lf 8523341879) (lf 8523341879)) (node (lf 1876195) (lf 1022439171941974048) (lf 1876195) (lf 1876195)) (node (lf 14093884496544365527102) (lf 7674539171474529533974) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 12013838499) (lf 1144039658738401380) (lf 12013838499) (lf 12013838499)) (node (lf 6107553867) (lf 963872580610670650) (lf 6107553867) (lf 6107553867)) (node (lf 136905372803241) (lf 16846028880) (lf 136905372803241) (lf 136905372803241)) (node (lf 3277113) (lf 96767358402586) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1187975) (lf 3424627) (lf 120957285662756) (lf 1187975)) (node (lf 97318390292645) (lf 8855464070661142249516) (lf 97318390292645) (lf 97318390292645)) (node (lf 122609976631495) (lf 1117024657037197396) (lf 122609976631495) (lf 122609976631495)) (node (lf 8892402629997261095088) (lf 82472901722126) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1204243) (lf 14630838362) (lf 13959299132) (lf 1204243)) (node (lf 34638307581975) (lf 138552827412566) (lf 34638307581975) (lf 34638307581975)) (node (lf 1826911) (lf 16845488142) (lf 1826911) (lf 1826911)) (node (lf 17114783959) (lf 7010438369321756573716) (lf 17114783959) (lf 17114783959))) (node (node (lf 981886983751221386) (lf 131950321729614) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 14161584323) (lf 9298185932829023305780) (lf 14161584323) (lf 14161584323)) (node (lf 9003074085041039229124) (lf 124805710315558) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3178761) (lf 87970996813846) (lf 3178761) (lf 3178761))) (node (node (lf 125906229469349) (lf 1144050653854679160) (lf 125906229469349) (lf 125906229469349)) (node (lf 12249124504285802430476) (lf 8855401027962940342330) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 811051) (lf 6493893502061884063756) (lf 811051) (lf 811051)) (node (lf 3342661) (lf 127553684439066) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 286739) (lf 3473751) (lf 8191237162221244547104) (lf 286739)) (node (lf 2751782949) (lf 8043591158634331406380) (lf 2751782949) (lf 2751782949)) (node (lf 131955422724240) (lf 136347495596110) (lf 131955422724240) (lf 131955422724240)) (node (lf 925805) (lf 87970325725196) (lf 925805) (lf 925805))) (node (node (lf 9597722763) (lf 3359103) (lf 8191345251910836518950) (lf 9597722763)) (node (lf 16174686381) (lf 138550545711156) (lf 16174686381) (lf 16174686381)) (node (lf 5973385241) (lf 9298276023513268551766) (lf 5973385241) (lf 5973385241)) (node (lf 2056439) (lf 8560009904213916385294) (lf 2056439) (lf 2056439))) (node (node (lf 12147957909) (lf 98965106835508) (lf 8117540277710028996676) (lf 12147957909)) (node (lf 1116994424494424216) (lf 139654620758136) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 8523604047) (lf 1022424877619511318) (lf 8523604047) (lf 8523604047)) (node (lf 1121531563521802424) (lf 8117396136133673811988) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 2214780943) (lf 139647037456468) (lf 2214780943) (lf 2214780943)) (node (lf 963880284776317062) (lf 131948912164918) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1908841) (lf 16845832248) (lf 1908841) (lf 1908841)) (node (lf 3293463) (lf 104463671476246) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1597603) (lf 3440993) (lf 747687702123823140) (lf 1597603)) (node (lf 15637749925) (lf 8043618180232095678508) (lf 15637749925) (lf 15637749925)) (node (lf 48933972369477) (lf 1135032458745249870) (lf 48933972369477) (lf 48933972369477)) (node (lf 7584211047) (lf 8191237151226128269324) (lf 7584211047) (lf 7584211047))) (node (node (lf 774698310208405636) (lf 94563637493767) (lf 118759067680816) (lf 774698310208405636)) (node (lf 31339638579221) (lf 119859250413626) (lf 31339638579221) (lf 31339638579221)) (node (lf 104576584825608357357961242) (lf 9372063007504822370404) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8389566565) (lf 101164599672846) (lf 8389566565) (lf 8389566565))) (node (node (lf 2214797333) (lf 125353386082358) (lf 8560262142076933308496) (lf 2214797333)) (node (lf 33539064504365) (lf 8412553066105004310580) (lf 33539064504365) (lf 33539064504365)) (node (lf 6241787937) (lf 15234973722) (lf 6241787937) (lf 6241787937)) (node (lf 14020088513050675216444) (lf 8191327227616722354196) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1318945) (lf 1135026961925505114) (lf 1318945) (lf 1318945)) (node (lf 14027399367) (lf 1135032458745249846) (lf 14027399367) (lf 14027399367)) (node (lf 136904835916005) (lf 1022435875957178438) (lf 136904835916005) (lf 136904835916005)) (node (lf 3260721) (lf 720660606801412122) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1237127) (lf 3391851) (lf 972867685371576356) (lf 1237127)) (node (lf 837764100167843978) (lf 1135001672419541036) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 103367511432038939215151174) (lf 1117012562409111636) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 13577312605488510795824) (lf 5903633721598635327502) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 5436219409) (lf 1089590) (lf 118759604551736) (lf 5436219409)) (node (lf 134702591025301) (lf 14362001492) (lf 134702591025301) (lf 134702591025301)) (node (lf 6241869909) (lf 1022431474018287628) (lf 6241869909) (lf 6241869909)) (node (lf 8121147479) (lf 8117504219226196017166) (lf 8121147479) (lf 8121147479))) (node (node (lf 7969822190145161576596) (lf 1026922978682372154) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12819308705) (lf 8855401024664405458996) (lf 12819308705) (lf 12819308705)) (node (lf 1876069) (lf 1022408385884373028) (lf 1876069) (lf 1876069)) (node (lf 140203773386943) (lf 8559982887014198624278) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1351717) (lf 1144040758250029158) (lf 1351717) (lf 1351717)) (node (lf 5436432397) (lf 1116994970222968890) (lf 5436432397) (lf 5436432397)) (node (lf 9150634525732254580904) (lf 14496325720) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3440955) (lf 7674701303260138422298) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1187973) (lf 3252619) (lf 8191147093527231856678) (lf 1187973)) (node (lf 130304007577765) (lf 9298194935630231552044) (lf 130304007577765) (lf 130304007577765)) (node (lf 122609976533143) (lf 1144050653250650196) (lf 122609976533143) (lf 122609976533143)) (node (lf 974965) (lf 7231817309306648477710) (lf 974965) (lf 974965))) (node (node (lf 1812127763) (lf 15436128358) (lf 14764703804) (lf 1812127763)) (node (lf 1515577) (lf 136354072559706) (lf 1515577) (lf 1515577)) (node (lf 778331) (lf 1022413882368851988) (lf 778331) (lf 778331)) (node (lf 66528305946681) (lf 6789122476433113088020) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10403094669) (lf 138547391594574) (lf 10403094669) (lf 10403094669)) (node (lf 1613893) (lf 9298194940028278063156) (lf 1613893) (lf 1613893)) (node (lf 9003074083391570215076) (lf 1044959919260631078) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3293449) (lf 8117315072439892623382) (lf 3293449) (lf 3293449))) (node (node (lf 8412526037914533249156) (lf 98967589650476) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 52232104501263) (lf 8855419042361449857082) (lf 52232104501263) (lf 52232104501263)) (node (lf 1941731) (lf 8190993956846249820172) (lf 1941731) (lf 1941731)) (node (lf 3375437) (lf 91270202834976) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1204357) (lf 3277145) (lf 8117504229121800667168) (lf 1204357)) (node (lf 3288670245) (lf 9297969755648862617644) (lf 3288670245) (lf 3288670245)) (node (lf 6107603027) (lf 1026938369496236110) (lf 6107603027) (lf 6107603027)) (node (lf 7315693613) (lf 90169349013516) (lf 7315693613) (lf 7315693613))) (node (node (lf 10403045515) (lf 3473791) (lf 8560118009296671146032) (lf 10403045515)) (node (lf 1080961228892078224) (lf 688182) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 103972048106303450790821912) (lf 9298185953719744233562) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 2056419) (lf 738668408241160206) (lf 2056419) (lf 2056419))) (node (node (lf 5838921751) (lf 1026919677798285319) (lf 120959433146436) (lf 5838921751)) (node (lf 94905178124558541550665770) (lf 98961684086836) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 139652943790294) (lf 1022438071759241238) (lf 139652943790294) (lf 139652943790294)) (node (lf 2056315) (lf 990873288056471572) (lf 2056315) (lf 2056315))) (node (node (lf 6375612431) (lf 1144031961552699397) (lf 6375612431) (lf 6375612431)) (node (lf 1646665) (lf 125351037141046) (lf 1646665) (lf 1646665)) (node (lf 66528037642343) (lf 124809065988156) (lf 66528037642343) (lf 66528037642343)) (node (lf 3227941) (lf 108861718052886) (lf 3227941) (lf 3227941)))) (node (node (node (lf 303109) (lf 3375461) (lf 91270471270436) (lf 303109)) (node (lf 8560118009301034123428) (lf 9297996777246626889772) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 51133264076821) (lf 1144046255204073550) (lf 51133264076821) (lf 51133264076821)) (node (lf 7449927759) (lf 114358605185036) (lf 7449927759) (lf 7449927759))) (node (node (lf 9664848006) (lf 1035922481355735084) (lf 127555160834096) (lf 9664848006)) (node (lf 33538930286613) (lf 136351925076026) (lf 33538930286613) (lf 33538930286613)) (node (lf 122610379350227) (lf 9372081023002843512934) (lf 122610379350227) (lf 122610379350227)) (node (lf 7852564533) (lf 7674701296663068655630) (lf 7852564533) (lf 7852564533))) (node (node (lf 5972959257) (lf 136348502523958) (lf 122059750096976) (lf 5972959257)) (node (lf 1423171021246464044) (lf 9371783757939645825076) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 1585318752055656480) (lf 1022413883174158368) (lf 1585318752055656480) (lf 1585318752055656480)) (node (lf 1139548161054703836) (lf 8560289130689348747284) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1319057) (lf 1080989263955099748) (lf 1319057) (lf 1319057)) (node (lf 14564270277) (lf 1144040757645852726) (lf 14564270277) (lf 14564270277)) (node (lf 132506789404841) (lf 15235334214) (lf 132506789404841) (lf 132506789404841)) (node (lf 3473717) (lf 8117288053041151606810) (lf 3473717) (lf 3473717)))) (node (node (node (lf 598023) (lf 3375473) (lf 104464611000356) (lf 598023)) (node (lf 33538124898317) (lf 8855401020266358947884) (lf 33538124898317) (lf 33538124898317)) (node (lf 119311441748167) (lf 1080989262411497556) (lf 119311441748167) (lf 119311441748167)) (node (lf 132507192074417) (lf 7010438366023221690382) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14026940559) (lf 12483338298) (lf 127555697705016) (lf 14026940559)) (node (lf 9002839869819446395028) (lf 16107044948) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 68725718605909) (lf 16845471756) (lf 68725718605909) (lf 68725718605909)) (node (lf 8523800631) (lf 118756785979406) (lf 8523800631) (lf 8523800631))) (node (node (lf 6107389979) (lf 1135009369739460666) (lf 6107389979) (lf 6107389979)) (node (lf 12752191664) (lf 8486484157588052852788) (lf 12752191664) (lf 12752191664)) (node (lf 107598678076773038304280612) (lf 137999715631140) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 1148555359906676926) (lf 720658407778156566) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 88255274378863047984037892) (lf 1144046255204073479) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 6241787917) (lf 981886979388637242) (lf 6241787917) (lf 6241787917)) (node (lf 893027) (lf 16846127196) (lf 893027) (lf 893027)) (node (lf 3244349) (lf 104463939911706) (lf 3244349) (lf 3244349)))) (node (node (node (lf 1253521) (lf 3449251) (lf 8560118003799113007142) (lf 1253521)) (node (lf 1062946280693907620) (lf 9372062976718496792620) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8191327264458147414166) (lf 9150566962934502342742) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 974947) (lf 8191048001141289992206) (lf 974947) (lf 974947))) (node (node (lf 14161191059) (lf 16107044871) (lf 114361960628286) (lf 14161191059)) (node (lf 66524279136297) (lf 131956697071716) (lf 66524279136297) (lf 66524279136297)) (node (lf 8523604047) (lf 1130511268542185492) (lf 8523604047) (lf 8523604047)) (node (lf 13872496543863466033208) (lf 87970862596116) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 14832378005) (lf 139647037456462) (lf 14832378005) (lf 14832378005)) (node (lf 109964384813188) (lf 9372062981116543303732) (lf 109964384813188) (lf 109964384813188)) (node (lf 108203214782563847118798918) (lf 138000520937520) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3244301) (lf 8191147084731138834454) (lf 3244301) (lf 3244301))) (node (node (lf 56628540137507) (lf 119858310889516) (lf 56628540137507) (lf 56628540137507)) (node (lf 1712209) (lf 8855464078357723643962) (lf 1712209) (lf 1712209)) (node (lf 1958115) (lf 7231790286609372577804) (lf 1958115) (lf 1958115)) (node (lf 3490125) (lf 7674674284960909033504) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1204359) (lf 3391835) (lf 8191327234213792120864) (lf 1204359)) (node (lf 7046832169) (lf 94563637575724) (lf 7046832169) (lf 7046832169)) (node (lf 6107586627) (lf 1144031961552699470) (lf 6107586627) (lf 6107586627)) (node (lf 16175177957) (lf 96766418878476) (lf 16175177957) (lf 16175177957))) (node (node (lf 13624369291) (lf 11543814188) (lf 999895880608219184) (lf 13624369291)) (node (lf 3959873587) (lf 15435874358) (lf 3959873587) (lf 3959873587)) (node (lf 119311374549144) (lf 9298276025712291807322) (lf 119311374549144) (lf 119311374549144)) (node (lf 1859763) (lf 7969741115451901263886) (lf 1859763) (lf 1859763))) (node (node (lf 963853893275631750) (lf 1135006071204577332) (lf 114362497499206) (lf 963853893275631750)) (node (lf 94905178124557991190806554) (lf 1035926877187260468) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 6376104025) (lf 16845553686) (lf 6376104025) (lf 6376104025)) (node (lf 1007675) (lf 7674728321559367811092) (lf 1007675) (lf 1007675))) (node (node (lf 6375563287) (lf 1026940570734198874) (lf 6375563287) (lf 6375563287)) (node (lf 7047028807) (lf 1117010363385823286) (lf 7047028807) (lf 7047028807)) (node (lf 66527500738601) (lf 1022424880303865918) (lf 66527500738601) (lf 66527500738601)) (node (lf 3227943) (lf 8191327228716233981974) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1351813) (lf 3506533) (lf 828752495416639524) (lf 1351813)) (node (lf 3020251147) (lf 1116987273641574444) (lf 3020251147) (lf 3020251147)) (node (lf 102762974726248130400632852) (lf 981902372551442516) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17114718439) (lf 120955675049996) (lf 17114718439) (lf 17114718439))) (node (node (lf 2214731791) (lf 1135001673023848492) (lf 104465953177656) (lf 2214731791)) (node (lf 93091568025198314593337364) (lf 14362001486) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 122610245066907) (lf 9372081032898448162936) (lf 122610245066907) (lf 122610245066907)) (node (lf 16712114357) (lf 8560145012202737745934) (lf 16712114357) (lf 16712114357))) (node (node (lf 12416393367) (lf 139646903238710) (lf 120960775323736) (lf 12416393367)) (node (lf 1564735) (lf 1144013269854961716) (lf 1564735) (lf 1564735)) (node (lf 1859683) (lf 1022425977802244128) (lf 1859683) (lf 1859683)) (node (lf 2089087) (lf 6493947550754970746902) (lf 2089087) (lf 2089087))) (node (node (lf 2886000675) (lf 1135032459349426276) (lf 2886000675) (lf 2886000675)) (node (lf 15638143177) (lf 1135043453861691446) (lf 15638143177) (lf 15638143177)) (node (lf 132506789388457) (lf 1022438075651555408) (lf 132506789388457) (lf 132506789388457)) (node (lf 3522871) (lf 90170288537626) (lf 3522871) (lf 3522871)))) (node (node (node (lf 598041) (lf 3482023) (lf 108862657576996) (lf 598041)) (node (lf 33538124849165) (lf 8855419034664868462636) (lf 33538124849165) (lf 33538124849165)) (node (lf 122610110881943) (lf 1080990361923141716) (lf 122610110881943) (lf 122610110881943)) (node (lf 132507057660081) (lf 7969669057857863204878) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 11879587985) (lf 1089620) (lf 936856480001851452) (lf 11879587985)) (node (lf 34638441930791) (lf 119861129461846) (lf 34638441930791) (lf 34638441930791)) (node (lf 1024093) (lf 1022425976594284558) (lf 1024093) (lf 1024093)) (node (lf 17114800375) (lf 122055320911886) (lf 17114800375) (lf 17114800375))) (node (node (lf 14698111115) (lf 117656804573262) (lf 14698111115) (lf 14698111115)) (node (lf 12349472928) (lf 9371927873127721943092) (lf 12349472928) (lf 12349472928)) (node (lf 130307766132901) (lf 1044959919126413348) (lf 130307766132901) (lf 130307766132901)) (node (lf 3293443) (lf 7969714098252183502870) (lf 3293443) (lf 3293443))) (node (node (lf 99517413499043) (lf 1135043453861691399) (lf 99517413499043) (lf 99517413499043)) (node (lf 12249052440094292082700) (lf 1135009369000935482) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 1007727) (lf 16846225512) (lf 1007727) (lf 1007727)) (node (lf 3547567) (lf 8191345245313766752282) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1646745) (lf 3219847) (lf 11140562982) (lf 1646745)) (node (lf 1062946280693858444) (lf 12080234548) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 9076798001593970114710) (lf 8855464093750886432854) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 811059) (lf 6493974567954688507918) (lf 811059) (lf 811059))) (node (node (lf 12013756563) (lf 16912523388) (lf 122058542137406) (lf 12013756563)) (node (lf 11511308765289616048152) (lf 131956831289446) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 69825364451415) (lf 16845537300) (lf 69825364451415) (lf 69825364451415)) (node (lf 136905775456441) (lf 8560027921910960783380) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 120957017735316) (lf 125351037140999) (lf 120957017735316) (lf 120957017735316)) (node (lf 1630279) (lf 981886979388424246) (lf 1630279) (lf 1630279)) (node (lf 128108608413863) (lf 1022438073504071728) (lf 128108608413863) (lf 128108608413863)) (node (lf 3195157) (lf 990874387568099350) (lf 3195157) (lf 3195157))) (node (node (lf 10847144912192706764806) (lf 136350985551916) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 7583965263) (lf 9298239979323086733370) (lf 7583965263) (lf 7583965263)) (node (lf 1859787) (lf 5903633720499123699724) (lf 1859787) (lf 1859787)) (node (lf 3490127) (lf 855771894291857440) (lf 3490127) (lf 3490127)))))) (node (node (node (node (node (lf 155655) (lf 3490133) (lf 8117423164328507850784) (lf 155655)) (node (lf 126455112851590) (lf 810742496161595436) (lf 126455112851590) (lf 126455112851590)) (node (lf 14027391120) (lf 119852807913550) (lf 14027391120) (lf 14027391120)) (node (lf 1941613) (lf 84671790792716) (lf 1941613) (lf 1941613))) (node (node (lf 1812045835) (lf 3473789) (lf 8191291208715307974694) (lf 1812045835)) (node (lf 11879686313) (lf 126455917625396) (lf 11879686313) (lf 11879686313)) (node (lf 5973401625) (lf 9150666042126304673878) (lf 5973401625) (lf 5973401625)) (node (lf 2007267) (lf 7969714093854136991758) (lf 2007267) (lf 2007267))) (node (node (lf 10182981044251920580612) (lf 17046757502) (lf 8191291225207982391364) (lf 10182981044251920580612)) (node (lf 136901614280857) (lf 138554572243056) (lf 136901614280857) (lf 136901614280857)) (node (lf 69825364418639) (lf 1022413882503069718) (lf 69825364418639) (lf 69825364418639)) (node (lf 136904835801273) (lf 96766955749396) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 2214813711) (lf 138547391594580) (lf 2214813711) (lf 2214813711)) (node (lf 118210990497987) (lf 117653516173366) (lf 118210990497987) (lf 118210990497987)) (node (lf 8781695141208057757862) (lf 882806688678707256) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3162391) (lf 8117423158830949711894) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1597579) (lf 3318163) (lf 122056528871456) (lf 1597579)) (node (lf 15637749927) (lf 837764093925867564) (lf 15637749927) (lf 15637749927)) (node (lf 14698569923) (lf 1144034160575987790) (lf 14698569923) (lf 14698569923)) (node (lf 16980484269) (lf 999876089398919180) (lf 16980484269) (lf 16980484269))) (node (node (lf 9731940491) (lf 837764097616855084) (lf 108863462883376) (lf 9731940491)) (node (lf 12550824083) (lf 12482887738) (lf 12550824083) (lf 12550824083)) (node (lf 1794139) (lf 9371981942711529554020) (lf 1794139) (lf 1794139)) (node (lf 8121131109) (lf 96766553096206) (lf 8121131109) (lf 8121131109))) (node (node (lf 2214797335) (lf 9060384822) (lf 127556637229126) (lf 2214797335)) (node (lf 1126004372998013082) (lf 837768492375031860) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6376005665) (lf 1022435873004388378) (lf 6376005665) (lf 6376005665)) (node (lf 2072701) (lf 8191291198819703324692) (lf 2072701) (lf 2072701))) (node (node (lf 6375530511) (lf 1117012562409111557) (lf 6375530511) (lf 6375530511)) (node (lf 7047094345) (lf 1135026961187029046) (lf 7047094345) (lf 7047094345)) (node (lf 108807751488355205487591464) (lf 1022425980218163268) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3522861) (lf 122055857782806) (lf 3522861) (lf 3522861)))) (node (node (node (lf 319495) (lf 3506535) (lf 101166076067876) (lf 319495)) (node (lf 11611234443) (lf 1026915279752036396) (lf 11611234443) (lf 11611234443)) (node (lf 52232775720983) (lf 1026940568519524436) (lf 52232775720983) (lf 52232775720983)) (node (lf 13577312605488510992464) (lf 8191020979543525720078) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5435957261) (lf 12080021511) (lf 8191291218610912624696) (lf 5435957261)) (node (lf 99517816152213) (lf 16643981390) (lf 99517816152213) (lf 99517816152213)) (node (lf 9224362949183415074970) (lf 124803965485068) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2023543) (lf 7674737325460087685134) (lf 2023543) (lf 2023543))) (node (node (lf 12416458905) (lf 963872583899070522) (lf 127558247841886) (lf 12416458905)) (node (lf 17114325179) (lf 1135006070466052148) (lf 17114325179) (lf 17114325179)) (node (lf 1892579) (lf 1044959918857977888) (lf 1892579) (lf 1892579)) (node (lf 115457101795695841518534718) (lf 7969687076654419230742) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 11476983971) (lf 1117019160485757030) (lf 11476983971) (lf 11476983971)) (node (lf 14698504387) (lf 981886979388588090) (lf 14698504387) (lf 14698504387)) (node (lf 9150666052579048063176) (lf 1022438076188426328) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3309881) (lf 101165404979226) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1253511) (lf 3473779) (lf 122056797306916) (lf 1253511)) (node (lf 97318390292621) (lf 9298185928430976794668) (lf 97318390292621) (lf 97318390292621)) (node (lf 122609976631447) (lf 1135039055815114836) (lf 122609976631447) (lf 122609976631447)) (node (lf 1085498367919390896) (lf 5903651735997144842254) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1543675923) (lf 15301910628) (lf 990910671452045372) (lf 1543675923)) (node (lf 93696104730989123407855654) (lf 125358956118106) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6376087639) (lf 1022399588717477908) (lf 6376087639) (lf 6376087639)) (node (lf 16577781975) (lf 8191029990041315360788) (lf 16577781975) (lf 16577781975))) (node (node (lf 10805797013) (lf 131950455947342) (lf 10805797013) (lf 10805797013)) (node (lf 13624729795) (lf 9371972909123995729972) (lf 13624729795) (lf 13624729795)) (node (lf 9003074085041039229092) (lf 1022424878693253158) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3211529) (lf 6789140491931134230550) (lf 3211529) (lf 3211529))) (node (node (lf 125906229502117) (lf 1144052852743716988) (lf 125906229502117) (lf 125906229502117)) (node (lf 52232238784583) (lf 9150548933142830039098) (lf 52232238784583) (lf 52232238784583)) (node (lf 614443) (lf 639588116927201292) (lf 614443) (lf 614443)) (node (lf 3162439) (lf 6789140497428692369440) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 548883) (lf 3490135) (lf 107762877497376) (lf 548883)) (node (lf 3288670247) (lf 8412526040109193527340) (lf 3288670247) (lf 3288670247)) (node (lf 131955422724240) (lf 138546787287118) (lf 131955422724240) (lf 131955422724240)) (node (lf 7584194605) (lf 7674584201973245181964) (lf 7584194605) (lf 7584194605))) (node (node (lf 10403029131) (lf 3383707) (lf 122056931524646) (lf 10403029131)) (node (lf 132503030833297) (lf 139650057355316) (lf 132503030833297) (lf 132503030833297)) (node (lf 66526426865737) (lf 9372081014206750490710) (lf 66526426865737) (lf 66526426865737)) (node (lf 2023651) (lf 87970459942926) (lf 2023651) (lf 2023651))) (node (node (lf 810731505810817156) (lf 98961684070407) (lf 8560262135479863541828) (lf 810731505810817156)) (node (lf 1531963) (lf 139654889193596) (lf 1531963) (lf 1531963)) (node (lf 140202699612375) (lf 1022425977131155478) (lf 140202699612375) (lf 140202699612375)) (node (lf 9187586568371679461560) (lf 8191183112428646236180) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 4228128791) (lf 1026938369496236039) (lf 4228128791) (lf 4228128791)) (node (lf 1035937878814244998) (lf 136347495546934) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 62129454243941) (lf 124807723647036) (lf 62129454243941) (lf 62129454243941)) (node (lf 3391779) (lf 7674728322658879438870) (lf 3391779) (lf 3391779)))) (node (node (node (lf 7158066364012550996100) (lf 3473761) (lf 7010510435711887654948) (lf 7158066364012550996100)) (node (lf 12416589993) (lf 8412553061706957799468) (lf 12416589993) (lf 12416589993)) (node (lf 48933972369429) (lf 1144039658134208590) (lf 48933972369429) (lf 48933972369429)) (node (lf 8523751535) (lf 107761535320076) (lf 8523751535) (lf 8523751535))) (node (node (lf 5301739535) (lf 94567060373548) (lf 8191345257408394657840) (lf 5301739535)) (node (lf 33538661834773) (lf 125356808634426) (lf 33538661834773) (lf 33538661834773)) (node (lf 104576584825608357357895706) (lf 9372081021903331885156) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8389566549) (lf 990869989521588238) (lf 8389566549) (lf 8389566549))) (node (node (lf 3825410069) (lf 126452897726518) (lf 118761215164496) (lf 3825410069)) (node (lf 68723570860085) (lf 8855274923874838855732) (lf 68723570860085) (lf 68723570860085)) (node (lf 5973352481) (lf 16845586458) (lf 5973352481) (lf 5973352481)) (node (lf 14020088513050138345532) (lf 118757188632596) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 270361) (lf 1144034161046044762) (lf 270361) (lf 270361)) (node (lf 14564270279) (lf 1144039658134208566) (lf 14564270279) (lf 14564270279)) (node (lf 128108608659657) (lf 1022438074980466758) (lf 128108608659657) (lf 128108608659657)) (node (lf 3309873) (lf 7010483408616565243930) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1368199) (lf 3457387) (lf 990882084149493796) (lf 1368199)) (node (lf 1417261) (lf 1144008871808499756) (lf 1417261) (lf 1417261)) (node (lf 103367511432038939215151126) (lf 1135026961187029076) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13577312605488242360368) (lf 6124994650483552600078) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 9731956877) (lf 442375) (lf 8191345261806441168952) (lf 9731956877)) (node (lf 828761849185206420) (lf 14630469716) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 761947) (lf 1022435872064864268) (lf 761947) (lf 761947)) (node (lf 8121147447) (lf 8191291195521168441358) (lf 8121147447) (lf 8121147447))) (node (node (lf 1269787) (lf 1035930177937129530) (lf 1269787) (lf 1269787)) (node (lf 12819243169) (lf 9298122882434240004148) (lf 12819243169) (lf 12819243169)) (node (lf 59930430971941) (lf 1022413883442593828) (lf 59930430971941) (lf 59930430971941)) (node (lf 1148555360443678942) (lf 84672461881366) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 55528894308389) (lf 1135039056553410672) (lf 55528894308389) (lf 55528894308389)) (node (lf 5033730061) (lf 1135009369000886330) (lf 5033730061) (lf 5033730061)) (node (lf 9150666052579047833768) (lf 15235481688) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3473723) (lf 7969849208440028119066) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1253509) (lf 3375481) (lf 8560081975002093977638) (lf 1253509)) (node (lf 130304007577741) (lf 9371981911925203976236) (lf 130304007577741) (lf 130304007577741)) (node (lf 135804653068439) (lf 1144052852273938516) (lf 135804653068439) (lf 135804653068439)) (node (lf 958563) (lf 7674539167076483022862) (lf 958563) (lf 958563))) (node (node (lf 10134659219) (lf 15436144742) (lf 14898937916) (lf 10134659219)) (node (lf 31339772813353) (lf 138553095848026) (lf 31339772813353) (lf 31339772813353)) (node (lf 6376054863) (lf 1022418280415428628) (lf 6376054863) (lf 6376054863)) (node (lf 66527500640313) (lf 7674566191972782178324) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14832328853) (lf 138546787237895) (lf 14832328853) (lf 14832328853)) (node (lf 6778691653) (lf 9150666023434607001652) (lf 6778691653) (lf 6778691653)) (node (lf 1892455) (lf 15235072038) (lf 1892455) (lf 1892455)) (node (lf 3326217) (lf 91269531746326) (lf 3326217) (lf 3326217))) (node (node (lf 8412526040113556504708) (lf 11543167020) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 100949364644900102929465414) (lf 9150566947541339553850) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2056429) (lf 78074720927756) (lf 2056429) (lf 2056429)) (node (lf 3391821) (lf 7674638256163890004000) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1335429) (lf 3293529) (lf 8191291205416773091360) (lf 1335429)) (node (lf 3825541157) (lf 9371756731943835041836) (lf 3825541157) (lf 3825541157)) (node (lf 5704933443) (lf 1080981565829988430) (lf 5704933443) (lf 5704933443)) (node (lf 1024109) (lf 91268860657676) (lf 1024109) (lf 1024109))) (node (node (lf 11476787339) (lf 3506559) (lf 101166881374256) (lf 11476787339)) (node (lf 1466419) (lf 14362001462) (lf 1466419) (lf 1466419)) (node (lf 136903762043081) (lf 9371972930014716657754) (lf 136903762043081) (lf 136903762043081)) (node (lf 2056403) (lf 90169483231246) (lf 2056403) (lf 2056403))) (node (node (lf 84023517546404981246148614) (lf 1026919680147488820) (lf 122058944790596) (lf 84023517546404981246148614)) (node (lf 94905178124558541550665754) (lf 963869282075590708) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 17047478490) (lf 1022439171270885398) (lf 17047478490) (lf 17047478490)) (node (lf 1024123) (lf 1044916484390223892) (lf 1024123) (lf 1024123))) (node (node (lf 6375858209) (lf 1144031962022789206) (lf 6375858209) (lf 6375858209)) (node (lf 4899528773) (lf 131948912214070) (lf 4899528773) (lf 4899528773)) (node (lf 66527500754985) (lf 127558583386172) (lf 66527500754985) (lf 66527500754985)) (node (lf 3260709) (lf 8117504223624242528278) (lf 3260709) (lf 3260709)))) (node (node (node (lf 565253) (lf 3391845) (lf 7969786163542802956324) (lf 565253)) (node (lf 1400875) (lf 9371783753541599313964) (lf 1400875) (lf 1400875)) (node (lf 48933972254741) (lf 1135043453861691470) (lf 48933972254741) (lf 48933972254741)) (node (lf 8523735119) (lf 8117540246923703418892) (lf 8523735119) (lf 8523735119))) (node (node (lf 9597698182) (lf 1080958476085460997) (lf 936849882932019256) (lf 9597698182)) (node (lf 31339638464533) (lf 138550948364346) (lf 31339638464533) (lf 31339638464533)) (node (lf 122610379350219) (lf 9298276037806919712880) (lf 122610379350219) (lf 122610379350219)) (node (lf 7852433461) (lf 7969849201842958352398) (lf 7852433461) (lf 7852433461))) (node (node (lf 5973155865) (lf 138547391594550) (lf 127557308317776) (lf 5973155865)) (node (lf 1423205656064114740) (lf 981883680853704756) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 1585318752055590944) (lf 1022418281220735008) (lf 1585318752055590944) (lf 1585318752055590944)) (node (lf 139105000128748) (lf 122055723565076) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 1335331) (lf 1117018059967332357) (lf 1335331) (lf 1335331)) (node (lf 15638012101) (lf 1117024657037197366) (lf 15638012101) (lf 15638012101)) (node (lf 136904835915977) (lf 16845946950) (lf 136904835915977) (lf 136904835915977)) (node (lf 3522869) (lf 8191075029336124031002) (lf 3522869) (lf 3522869)))) (node (node (node (lf 335877) (lf 3408241) (lf 7674728330355460833316) (lf 335877)) (node (lf 33538393350181) (lf 9150548925446248644652) (lf 33538393350181) (lf 33538393350181)) (node (lf 119311441748119) (lf 1117018059967332436) (lf 119311441748119) (lf 119311441748119)) (node (lf 132507191877809) (lf 7231799294908138962958) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10805715085) (lf 12483354682) (lf 882809985133166652) (lf 10805715085)) (node (lf 1098977826827436180) (lf 16643981396) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 8389369947) (lf 1022399588314824718) (lf 8389369947) (lf 8389369947)) (node (lf 7986798679) (lf 8191345238716696985614) (lf 7986798679) (lf 7986798679))) (node (node (lf 12550627475) (lf 1144016568860000314) (lf 12550627475) (lf 12550627475)) (node (lf 12752191648) (lf 8855419039062914973748) (lf 12752191648) (lf 12752191648)) (node (lf 107598678076771388835266596) (lf 1022421580024102948) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 9408965512754617893054) (lf 7010483406417541988374) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 88255274414891845003001860) (lf 1144046255808168048) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7315628101) (lf 1026922976333430842) (lf 7315628101) (lf 7315628101)) (node (lf 893003) (lf 15235530846) (lf 893003) (lf 893003)) (node (lf 3277117) (lf 8191291202118238208026) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1384593) (lf 3473785) (lf 101166210285606) (lf 1384593)) (node (lf 8707655931444491223180) (lf 9372080991117006307372) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 9076798002144061571222) (lf 9298140915524447191126) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 974931) (lf 8559982882616152113166) (lf 974931) (lf 974931))) (node (node (lf 10403111059) (lf 16107233392) (lf 118760007204926) (lf 10403111059)) (node (lf 66524279136281) (lf 136354743648356) (lf 66524279136281) (lf 66524279136281)) (node (lf 778319) (lf 1022435872601735188) (lf 778319) (lf 778319)) (node (lf 113643491687329514818043960) (lf 7231862348601457147924) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 14832377997) (lf 117653516222471) (lf 14832377997) (lf 14832377997)) (node (lf 1026930679425286276) (lf 9372080995515052818484) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 108203214782563847118798886) (lf 1022424879364341808) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3260685) (lf 96767089967126) (lf 3260685) (lf 3260685))) (node (node (lf 10846928731713944436742) (lf 125355869110316) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 663631) (lf 9150611983537613340730) (lf 663631) (lf 663631)) (node (lf 2056431) (lf 7674512144379207122956) (lf 2056431) (lf 2056431)) (node (lf 3408207) (lf 7969822190140798730272) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1335431) (lf 3440987) (lf 118757993938976) (lf 1335431)) (node (lf 7046897705) (lf 981879282806997036) (lf 7046897705) (lf 7046897705)) (node (lf 6107586579) (lf 1026940568519524430) (lf 6107586579) (lf 6107586579)) (node (lf 16980517101) (lf 8117396131735627300876) (lf 16980517101) (lf 16980517101))) (node (node (lf 7453250302387237781643) (lf 11543830572) (lf 11811651632) (lf 7453250302387237781643)) (node (lf 12550840499) (lf 16107044918) (lf 12550840499) (lf 12550840499)) (node (lf 136354006220952) (lf 9372063002007264231514) (lf 136354006220952) (lf 136354006220952)) (node (lf 1728691) (lf 91268994875406) (lf 1728691) (lf 1728691))) (node (node (lf 963853893275631750) (lf 1144013270325116980) (lf 118760544075846) (lf 963853893275631750)) (node (lf 105015911276715) (lf 1080962874132054068) (lf 105015911276715) (lf 105015911276715)) (node (lf 6376104017) (lf 1022405086678351898) (lf 6376104017) (lf 6376104017)) (node (lf 2072827) (lf 8191237155624174780436) (lf 2072827) (lf 2072827))) (node (node (lf 4228079631) (lf 1026940570868416602) (lf 4228079631) (lf 4228079631)) (node (lf 5436416069) (lf 1135024762163740726) (lf 5436416069) (lf 5436416069)) (node (lf 66528037642313) (lf 1022435875420307518) (lf 66528037642313) (lf 66528037642313)) (node (lf 3260711) (lf 118757322850326) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1613957) (lf 3539301) (lf 7010591500505180471332) (lf 1613957)) (node (lf 3959775267) (lf 1135001672419491884) (lf 3959775267) (lf 3959775267)) (node (lf 102762974726246480931749908) (lf 1026938369496236116) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 139654084813030) (lf 122055186694156) (lf 139654084813030) (lf 139654084813030))) (node (node (lf 3288473615) (lf 1135001673158066220) (lf 107764488110136) (lf 3288473615)) (node (lf 93091568007182266614972436) (lf 14630469710) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 122610245001371) (lf 1022395190134030348) (lf 122610245001371) (lf 122610245001371)) (node (lf 16980549861) (lf 104463134605326) (lf 16980549861) (lf 16980549861))) (node (node (lf 14563877015) (lf 139647037456438) (lf 122060286967896) (lf 14563877015)) (node (lf 4228341815) (lf 981883680853753908) (lf 4228341815) (lf 4228341815)) (node (lf 827491) (lf 1022431475360464928) (lf 827491) (lf 827491)) (node (lf 14093884496544902529118) (lf 693636810013884438) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 87650737709102135901454371) (lf 1135032459483644004) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 647243) (lf 1144050653250650166) (lf 647243) (lf 647243)) (node (lf 136904835899593) (lf 1022439175163199568) (lf 136904835899593) (lf 136904835899593)) (node (lf 3178809) (lf 91269800181786) (lf 3178809) (lf 3178809)))) (node (node (node (lf 598057) (lf 3506545) (lf 114360215797796) (lf 598057)) (node (lf 59927477723173) (lf 9150566939844758159404) (lf 59927477723173) (lf 59927477723173)) (node (lf 135804250415303) (lf 1117019159478976596) (lf 135804250415303) (lf 135804250415303)) (node (lf 132506789224625) (lf 8117243010447808053262) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14027071633) (lf 1106004) (lf 13153894460) (lf 14027071633)) (node (lf 34638441930775) (lf 125358687682646) (lf 34638441930775) (lf 34638441930775)) (node (lf 8389369941) (lf 936826794463068174) (lf 8389369941) (lf 8389369941)) (node (lf 16712130791) (lf 127552879132686) (lf 16712130791) (lf 16712130791))) (node (node (lf 14698373275) (lf 119855827861582) (lf 14698373275) (lf 14698373275)) (node (lf 4765294659) (lf 8486529193584326639668) (lf 4765294659) (lf 4765294659)) (node (lf 134705812644005) (lf 15235055652) (lf 134705812644005) (lf 134705812644005)) (node (lf 3416479) (lf 8117288050842128351254) (lf 3416479) (lf 3416479))) (node (node (lf 125906229436579) (lf 1135043454599921784) (lf 125906229436579) (lf 125906229436579)) (node (lf 12249124497688330010636) (lf 1144016568389894202) (lf 12249124497688330010636) (lf 12249124497688330010636)) (node (lf 909387) (lf 5534662810227242549260) (lf 909387) (lf 909387)) (node (lf 3178821) (lf 120956614574106) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1646761) (lf 3375485) (lf 104464745218086) (lf 1646761)) (node (lf 1450033) (lf 12080283700) (lf 1450033) (lf 1450033)) (node (lf 1777753) (lf 9150611998930776129622) (lf 1777753) (lf 1777753)) (node (lf 679987) (lf 720654009731645454) (lf 679987) (lf 679987))) (node (node (lf 14161240211) (lf 16912539772) (lf 127556100358206) (lf 14161240211)) (node (lf 12416622761) (lf 136354877866086) (lf 12416622761) (lf 12416622761)) (node (lf 6376087639) (lf 1022401787874983958) (lf 6376087639) (lf 6376087639)) (node (lf 136905775325369) (lf 90169885884436) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 120957017735308) (lf 125353386082388) (lf 120957017735308) (lf 120957017735308)) (node (lf 47834058006599) (lf 1116994970222805046) (lf 47834058006599) (lf 47834058006599)) (node (lf 131407143297191) (lf 1044959919931719728) (lf 131407143297191) (lf 131407143297191)) (node (lf 3227925) (lf 999881586957058070) (lf 3227925) (lf 3227925))) (node (node (lf 10847144912192639614982) (lf 138550008840236) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 7583965257) (lf 9372026955618059157562) (lf 7583965257) (lf 7583965257)) (node (lf 1859755) (lf 6051207673089068548108) (lf 1859755) (lf 1859755)) (node (lf 3375445) (lf 990879885126238240) (lf 3375445) (lf 3375445)))))) (node (node (node (node (node (lf 155659) (lf 3408215) (lf 8191210140623480274976) (lf 155659)) (node (lf 126455045701766) (lf 810742496564248620) (lf 126455045701766) (lf 126455045701766)) (node (lf 131955422724240) (lf 125351037141070) (lf 131955422724240) (lf 131955422724240)) (node (lf 7584194661) (lf 7674566187574735667212) (lf 7584194661) (lf 7584194661))) (node (node (lf 2885787659) (lf 3506557) (lf 114360350015526) (lf 2885787659)) (node (lf 132503030833321) (lf 131953475846196) (lf 132503030833321) (lf 132503030833321)) (node (lf 5973385289) (lf 9298239994716249522262) (lf 5973385289) (lf 5973385289)) (node (lf 2007251) (lf 8117288046444081840142) (lf 2007251) (lf 2007251))) (node (node (lf 10182981059645284720644) (lf 98965106638900) (lf 8560226106682844512324) (lf 10182981059645284720644)) (node (lf 16711622825) (lf 139654083887216) (lf 16711622825) (lf 16711622825)) (node (lf 6376054863) (lf 1022418280549646358) (lf 6376054863) (lf 6376054863)) (node (lf 1121531563521933528) (lf 7674674278363839266836) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 4228128795) (lf 138547525812308) (lf 4228128795) (lf 4228128795)) (node (lf 127008023060679) (lf 119852807864374) (lf 127008023060679) (lf 127008023060679)) (node (lf 9076843046387410583718) (lf 1044959920468590648) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3211543) (lf 8191210135125922136086) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1335443) (lf 3375457) (lf 127554087092256) (lf 1335443)) (node (lf 11879653541) (lf 837764094328520748) (lf 11879653541) (lf 11879653541)) (node (lf 14698569875) (lf 1080989262411497550) (lf 14698569875) (lf 14698569875)) (node (lf 1135039063399366828) (lf 9395732492) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 11610988683) (lf 94567060324396) (lf 8191291214212866113584) (lf 11610988683)) (node (lf 837768498751226002) (lf 12482936890) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 52233044189211) (lf 9298240002412830916708) (lf 52233044189211) (lf 52233044189211)) (node (lf 8121131093) (lf 7674674275065304383502) (lf 8121131093) (lf 8121131093))) (node (node (lf 3825410071) (lf 117656804573238) (lf 8117540284307098763344) (lf 3825410071)) (node (lf 1126002723126591642) (lf 7896044232040197341236) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6241853521) (lf 1022438072027676698) (lf 6241853521) (lf 6241853521)) (node (lf 14020088513050675347548) (lf 8560226080294565445652) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 6375858199) (lf 1117012562409111559) (lf 6375858199) (lf 6375858199)) (node (lf 7047159881) (lf 1144034160575987766) (lf 7047159881) (lf 7047159881)) (node (lf 108807751488355205353373736) (lf 15235317828) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3211569) (lf 127553416003606) (lf 3211569) (lf 3211569)))) (node (node (node (lf 581639) (lf 3309929) (lf 855774093315112996) (lf 581639)) (node (lf 12550758563) (lf 1080958476085788716) (lf 12550758563) (lf 12550758563)) (node (lf 48934106488855) (lf 1035947767908483156) (lf 48934106488855) (lf 48934106488855)) (node (lf 13577312605488510992432) (lf 81373390077966) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 3288604689) (lf 12080701492) (lf 114361557975096) (lf 3288604689)) (node (lf 101716973625493) (lf 16912449614) (lf 101716973625493) (lf 101716973625493)) (node (lf 9224371956382669815962) (lf 1022421578413490188) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8523817079) (lf 108861181181966) (lf 8523817079) (lf 8523817079))) (node (node (lf 14563942553) (lf 981886982408585274) (lf 14563942553) (lf 14563942553)) (node (lf 17047216314) (lf 1144013269855010868) (lf 17047216314) (lf 17047216314)) (node (lf 1859779) (lf 15235022880) (lf 1859779) (lf 1859779)) (node (lf 140204310388927) (lf 8117261029244364079126) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 12013854883) (lf 1135033558861054054) (lf 12013854883) (lf 12013854883)) (node (lf 14698504331) (lf 1026922976333381690) (lf 14698504331) (lf 14698504331)) (node (lf 9150666052579048063144) (lf 1022439175700070488) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3359035) (lf 855768595756974106) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1384583) (lf 3506547) (lf 127554355527716) (lf 1384583)) (node (lf 95119232770189) (lf 9371972904725949218860) (lf 95119232770189) (lf 95119232770189)) (node (lf 118211661586583) (lf 1144046255204073556) (lf 118211661586583) (lf 118211661586583)) (node (lf 1085498367650955440) (lf 6493947546356924235790) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1812111379) (lf 15301927012) (lf 14496235580) (lf 1812111379)) (node (lf 93696104730989123407855638) (lf 126458467762266) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6376087631) (lf 1022405086275698708) (lf 6376087631) (lf 6376087631)) (node (lf 2039929) (lf 82473304375316) (lf 2039929) (lf 2039929))) (node (node (lf 10805797005) (lf 136347495546887) (lf 10805797005) (lf 10805797005)) (node (lf 14161600707) (lf 8855473082258443518004) (lf 14161600707) (lf 14161600707)) (node (lf 8707908163813707907236) (lf 1022425978204897318) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3227913) (lf 738672806287671318) (lf 3227913) (lf 3227913))) (node (node (lf 6641602578041397330052) (lf 1144052852273938439) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 44535523106831) (lf 9298122885732774887482) (lf 44535523106831) (lf 44535523106831)) (node (lf 109412288176133264657432618) (lf 7010402336126691033100) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3227975) (lf 90170691190816) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178841) (lf 108862389141536) (lf 77978150488493595035746308)) (node (lf 3825541159) (lf 8855247897879028072492) (lf 3825541159) (lf 3825541159)) (node (lf 1728595) (lf 139646433132622) (lf 1728595) (lf 1728595)) (node (lf 8389501029) (lf 7969732107153134878732) (lf 8389501029) (lf 8389501029))) (node (node (lf 11476770955) (lf 3408255) (lf 127554489745446) (lf 11476770955)) (node (lf 16174686377) (lf 12482723894) (lf 16174686377) (lf 16174686377)) (node (lf 8120901705) (lf 8855464095949909688410) (lf 8120901705) (lf 8120901705)) (node (lf 2023635) (lf 6493992582353198022670) (lf 2023635) (lf 2023635))) (node (node (lf 1237015) (lf 1026919677798285317) (lf 118760409858116) (lf 1237015)) (node (lf 34638710399003) (lf 837768490630168628) (lf 34638710399003) (lf 34638710399003)) (node (lf 139652943790294) (lf 1022431474689376278) (lf 139652943790294) (lf 139652943790294)) (node (lf 1121531562716496056) (lf 101165002326036) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 6375612439) (lf 1026938371845161046) (lf 6375612439) (lf 6375612439)) (node (lf 8486466154191170060422) (lf 138546787237942) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66527500755045) (lf 124807857881148) (lf 66527500755045) (lf 66527500755045)) (node (lf 3424547) (lf 8191237156723686408214) (lf 3424547) (lf 3424547)))) (node (node (node (lf 106501) (lf 3490145) (lf 7674593222366639472676) (lf 106501)) (node (lf 15637815465) (lf 8855274919476792344620) (lf 15637815465) (lf 15637815465)) (node (lf 51132995625029) (lf 1117019159478976590) (lf 51132995625029) (lf 51132995625029)) (node (lf 7584211023) (lf 108861046964236) (lf 7584211023) (lf 7584211023))) (node (node (lf 79174434898054) (lf 1026915279751708677) (lf 120958090969136) (lf 79174434898054)) (node (lf 29140480991253) (lf 126456320278586) (lf 29140480991253) (lf 29140480991253)) (node (lf 104576584816600607743361050) (lf 9372026979807314968678) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 8389566517) (lf 999877188910546958) (lf 8389566517) (lf 8389566517))) (node (node (lf 5972893717) (lf 131950455947318) (lf 8191345275000580702288) (lf 5972893717)) (node (lf 68723570860077) (lf 9150422829054728552500) (lf 68723570860077) (lf 68723570860077)) (node (lf 1585318752055656528) (lf 1022407286104293408) (lf 1585318752055656528) (lf 1585318752055656528)) (node (lf 114852565098911132447113276) (lf 8191345242015231868948) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 270353) (lf 1144034161180262490) (lf 270353) (lf 270353)) (node (lf 15638012103) (lf 1117019159478976566) (lf 15638012103) (lf 15638012103)) (node (lf 136905372803303) (lf 1022439174492110918) (lf 136905372803303) (lf 136905372803303)) (node (lf 3375413) (lf 7231844337501482516506) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1630343) (lf 3506539) (lf 999889283538452516) (lf 1630343)) (node (lf 26941055131661) (lf 8043744281021662281772) (lf 26941055131661) (lf 26941055131661)) (node (lf 103367511432038389123694614) (lf 1144034160575987796) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 13577312604388730732592) (lf 6493929531958414721038) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10805715087) (lf 1105974) (lf 120958627840056) (lf 10805715087)) (node (lf 1098979476296319140) (lf 15301640276) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 8389369947) (lf 1022438071088152588) (lf 8389369947) (lf 8389369947)) (node (lf 8523800679) (lf 114358739402766) (lf 8523800679) (lf 8523800679))) (node (node (lf 3959644179) (lf 1080966174210916410) (lf 3959644179) (lf 3959644179)) (node (lf 12416589985) (lf 9371909858729212428340) (lf 12416589985) (lf 12416589985)) (node (lf 57731139018789) (lf 1022418281489170468) (lf 57731139018789) (lf 57731139018789)) (node (lf 1148555360443678910) (lf 6493974572352735019030) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 55528894341157) (lf 1144046255204073477) (lf 55528894341157) (lf 55528894341157)) (node (lf 6241787973) (lf 1144016568389845050) (lf 6241787973) (lf 6241787973)) (node (lf 9150666052578913616040) (lf 16846094424) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3506491) (lf 8191210137324945391642) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1384581) (lf 3408249) (lf 96768163708966) (lf 1384581)) (node (lf 130303739076749) (lf 9372026947921477763116) (lf 130303739076749) (lf 130303739076749)) (node (lf 135804116066455) (lf 8412697199984778100822) (lf 135804116066455) (lf 135804116066455)) (node (lf 958547) (lf 7969687072256372719630) (lf 958547) (lf 958547))) (node (node (lf 10403094675) (lf 16107044869) (lf 15570108476) (lf 10403094675)) (node (lf 31339772813337) (lf 139652607492186) (lf 31339772813337) (lf 31339772813337)) (node (lf 8523604055) (lf 124804502355988) (lf 8523604055) (lf 8523604055)) (node (lf 13872496543863466164312) (lf 7969714097152671875092) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14832328845) (lf 138547525812302) (lf 14832328845) (lf 14832328845)) (node (lf 97926681115941660810297348) (lf 9372026952319524274228) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 57731273252903) (lf 16845684774) (lf 57731273252903) (lf 57731273252903)) (node (lf 3178765) (lf 7010555464011580047382) (lf 3178765) (lf 3178765))) (node (node (lf 8412526040113757855876) (lf 102266124582956) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 100949364644900102929465358) (lf 9298140900131284402234) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1941707) (lf 6051198665889813790732) (lf 1941707) (lf 1941707)) (node (lf 3440973) (lf 8191147090228696973344) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 1597573) (lf 3342681) (lf 114359947362336) (lf 1597573)) (node (lf 7046766629) (lf 837764092583657516) (lf 7046766629) (lf 7046766629)) (node (lf 5704933395) (lf 1117010363385823310) (lf 5704933395) (lf 5704933395)) (node (lf 8389500973) (lf 7969786150348663422988) (lf 8389500973) (lf 8389500973))) (node (node (lf 13624270987) (lf 3539327) (lf 855780690384879664) (lf 13624270987)) (node (lf 3691421747) (lf 14630469686) (lf 3691421747) (lf 3691421747)) (node (lf 136903762043033) (lf 9371981937213971415130) (lf 136903762043033) (lf 136903762043033)) (node (lf 2056371) (lf 7305658328797149446158) (lf 2056371) (lf 2056371))) (node (node (lf 118207768879251) (lf 1035926879402246196) (lf 127556503011396) (lf 118207768879251)) (node (lf 94905178124558541550600218) (lf 981883680853508148) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 17047478486) (lf 1044959918186889238) (lf 17047478486) (lf 17047478486)) (node (lf 1040507) (lf 9932603412) (lf 1040507) (lf 1040507))) (node (node (lf 1812127759) (lf 1144031961552699399) (lf 1812127759) (lf 1812127759)) (node (lf 5436416071) (lf 138546787287094) (lf 5436416071) (lf 5436416071)) (node (lf 66528037642341) (lf 1859644) (lf 66528037642341) (lf 66528037642341)) (node (lf 3309861) (lf 8191291199919214952470) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1155205) (lf 3424613) (lf 8191147092427720228900) (lf 1155205)) (node (lf 3020251171) (lf 94563637772332) (lf 3020251171) (lf 3020251171)) (node (lf 51132995510293) (lf 1144050653250650190) (lf 51132995510293) (lf 51132995510293)) (node (lf 16175194343) (lf 118756651761676) (lf 16175194343) (lf 16175194343))) (node (node (lf 1187857) (lf 1080958476085460999) (lf 990893079265771576) (lf 1187857)) (node (lf 33538661720085) (lf 139650460008506) (lf 33538661720085) (lf 33538661720085)) (node (lf 122610379350171) (lf 9372063014101892137072) (lf 122610379350171) (lf 122610379350171)) (node (lf 16980582645) (lf 8117423154432903200782) (lf 16980582645) (lf 16980582645))) (node (node (lf 10268893333) (lf 138546787041287) (lf 8191345279398627213400) (lf 10268893333)) (node (lf 1423205656064114732) (lf 1080962874132250676) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 1585318751787155488) (lf 124805307662368) (lf 1585318751787155488) (lf 1585318751787155488)) (node (lf 139105000128732) (lf 127553281785876) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 2617548835) (lf 1117018059967332359) (lf 2617548835) (lf 2617548835)) (node (lf 14564335817) (lf 1135039055815114806) (lf 14564335817) (lf 14564335817)) (node (lf 136905372803301) (lf 972891875365814352) (lf 136905372803301) (lf 136905372803301)) (node (lf 3408183) (lf 8560009910810986151962) (lf 3408183) (lf 3408183)))) (node (node (node (lf 335889) (lf 3441009) (lf 8560172045895129923620) (lf 335889)) (node (lf 26941055082509) (lf 9298122878036193493036) (lf 26941055082509) (lf 26941055082509)) (node (lf 122610110881991) (lf 1135032458745249876) (lf 122610110881991) (lf 122610110881991)) (node (lf 132507057856721) (lf 7305586271203111387150) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 11879456909) (lf 1089614) (lf 1044939574134423612) (lf 11879456909)) (node (lf 1098979476296204436) (lf 16912449620) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 761941) (lf 1022401787338113038) (lf 761941) (lf 761941)) (node (lf 7986798647) (lf 120955809267726) (lf 7986798647) (lf 7986798647))) (node (node (lf 14698111123) (lf 1144016568994218042) (lf 14698111123) (lf 14698111123)) (node (lf 12752126112) (lf 9150566944242804670516) (lf 12752126112) (lf 12752126112)) (node (lf 134706081112293) (lf 1130511269615927332) (lf 134706081112293) (lf 134706081112293)) (node (lf 3162371) (lf 7231844335302459260950) (lf 3162371) (lf 3162371))) (node (node (lf 88255274414894044026257412) (lf 1135043453861691397) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 6241689613) (lf 1080966172667183162) (lf 6241689613) (lf 6241689613)) (node (lf 892971) (lf 16846143582) (lf 892971) (lf 892971)) (node (lf 3309885) (lf 114359544709146) (lf 3309885) (lf 3309885)))) (node (node (node (lf 1646737) (lf 3506553) (lf 972868784883204134) (lf 1646737)) (node (lf 1062946280693907596) (lf 12080037940) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 9076770979996205891734) (lf 9371927891819419615318) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 974899) (lf 84671925010446) (lf 974899) (lf 974899))) (node (node (lf 12013723795) (lf 16644087928) (lf 120959030493246) (lf 12013723795)) (node (lf 11511025036863824265240) (lf 138553766936676) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1040479) (lf 1044959918052671508) (lf 1040479) (lf 1040479)) (node (lf 13872496542763149099064) (lf 7674584206371291693076) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 14832279693) (lf 117656804573268) (lf 14832279693) (lf 14832279693)) (node (lf 125357547602052) (lf 102259816349750) (lf 125357547602052) (lf 125357547602052)) (node (lf 131407277777095) (lf 1022425978875985968) (lf 131407277777095) (lf 131407277777095)) (node (lf 3293453) (lf 101165136543766) (lf 3293453) (lf 3293453))) (node (node (lf 10847144904496058220550) (lf 126455380754476) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 7583965263) (lf 9298185936127558189114) (lf 7583965263) (lf 7583965263)) (node (lf 1958091) (lf 8191020978444014092300) (lf 1958091) (lf 1958091)) (node (lf 3440975) (lf 8191183119025716002848) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 1597575) (lf 3473755) (lf 8191345248612301635616) (lf 1597575)) (node (lf 11342766245) (lf 1080958476085542956) (lf 11342766245) (lf 11342766245)) (node (lf 14698602707) (lf 1080983764853276750) (lf 14698602707) (lf 14698602707)) (node (lf 16175177901) (lf 101164465455116) (lf 16175177901) (lf 16175177901))) (node (node (lf 1155085) (lf 810742499852582956) (lf 104465416306736) (lf 1155085)) (node (lf 12148170915) (lf 16643981366) (lf 12148170915) (lf 12148170915)) (node (lf 1117012018962432152) (lf 9372081016405773746266) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 9224480056518695862450) (lf 792711603769704462) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 117657945956486) (lf 1144013270459334708) (lf 8191345269503022563398) (lf 117657945956486)) (node (lf 105015911211163) (lf 1135006070465806388) (lf 105015911211163) (lf 105015911211163)) (node (lf 6376103969) (lf 1022408385213284378) (lf 6376103969) (lf 6376103969)) (node (lf 2089211) (lf 107762072190996) (lf 2089211) (lf 2089211))) (node (node (lf 6375563279) (lf 1080983764853276677) (lf 6375563279) (lf 6375563279)) (node (lf 5973286981) (lf 1026940568519524406) (lf 5973286981) (lf 5973286981)) (node (lf 66528037642281) (lf 990896378270679102) (lf 66528037642281) (lf 66528037642281)) (node (lf 3309863) (lf 8191345243114743496726) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1105927) (lf 3408231) (lf 7674674287159932289060) (lf 1105927)) (node (lf 3959775243) (lf 1144008871808450604) (lf 3959775243) (lf 3959775243)) (node (lf 102762974726248130400518164) (lf 1080981565829988436) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1974385) (lf 127552744914956) (lf 1974385) (lf 1974385))) (node (node (lf 5435957263) (lf 1144008872278605868) (lf 108863999754296) (lf 5435957263)) (node (lf 93091568025196665124454420) (lf 15301640270) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9224371956933029675210) (lf 1022405085738827788) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980549813) (lf 7674728318260832927758) (lf 16980549813) (lf 16980549813))) (node (node (lf 10805780629) (lf 102263641718842) (lf 127557845188696) (lf 10805780629)) (node (lf 69823216705591) (lf 1026919677798547508) (lf 69823216705591) (lf 69823216705591)) (node (lf 843875) (lf 1022435873407041568) (lf 843875) (lf 843875)) (node (lf 14093884496544902529086) (lf 7010456384819777716246) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 11208532131) (lf 1144039658604183652) (lf 11208532131) (lf 11208532131)) (node (lf 745547) (lf 1144052852273938486) (lf 745547) (lf 745547)) (node (lf 136904835899561) (lf 13959454800) (lf 136904835899561) (lf 136904835899561)) (node (lf 3211577) (lf 7010555466210603302938) (lf 3211577) (lf 3211577)))) (node (node (node (lf 79791760605869320014184452) (lf 3359091) (lf 8117540260117842952228) (lf 79791760605869320014184452)) (node (lf 90673421238059478307651620) (lf 9298140892434703007788) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 119311441649815) (lf 1135033558256894036) (lf 119311441649815) (lf 119311441649815)) (node (lf 1085498367919587536) (lf 8191029986742780477454) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 14027202705) (lf 14362402902) (lf 990900775847247932) (lf 14027202705)) (node (lf 31339772698647) (lf 131955757547606) (lf 31339772698647) (lf 31339772698647)) (node (lf 16980353243) (lf 1022438071222370318) (lf 16980353243) (lf 16980353243)) (node (lf 16712130775) (lf 5903633724897170210836) (lf 16712130775) (lf 16712130775))) (node (node (lf 120409073868947) (lf 125353386082382) (lf 120409073868947) (lf 120409073868947)) (node (lf 13356277955) (lf 8855464075059188760628) (lf 13356277955) (lf 13356277955)) (node (lf 128108474179749) (lf 16845668388) (lf 128108474179749) (lf 128108474179749)) (node (lf 3514795) (lf 8191075027137100775446) (lf 3514795) (lf 3514795))) (node (node (lf 99517413531813) (lf 1144050653720461432) (lf 99517413531813) (lf 99517413531813)) (node (lf 12249124504285802479628) (lf 8043744288718243676218) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 909355) (lf 5903597691702104670220) (lf 909355) (lf 909355)) (node (lf 3195205) (lf 8560289133987883630618) (lf 3195205) (lf 3195205)))) (node (node (node (lf 7379454317793767374980) (lf 3391869) (lf 108862791794726) (lf 7379454317793767374980)) (node (lf 1369121227708629008) (lf 117659824472116) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 5973401685) (lf 9298185951520720978006) (lf 5973401685) (lf 5973401685)) (node (lf 111830139851395718072385586) (lf 7010483402019495477262) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 7748434236364146507923) (lf 17046683653) (lf 108864805060676) (lf 7748434236364146507923)) (node (lf 12416622745) (lf 138553901154406) (lf 12416622745) (lf 12416622745)) (node (lf 69825364451407) (lf 1022405086409916438) (lf 69825364451407) (lf 69825364451407)) (node (lf 136905641238745) (lf 8117315071340380995604) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 120956615032972) (lf 126452763508820) (lf 120956615032972) (lf 120956615032972)) (node (lf 56630687948871) (lf 1135009369000722486) (lf 56630687948871) (lf 56630687948871)) (node (lf 135805189808295) (lf 15235153968) (lf 135805189808295) (lf 135805189808295)) (node (lf 3277077) (lf 10066821142) (lf 3277077) (lf 3277077))) (node (node (lf 92370185240710) (lf 139649520484396) (lf 92370185240710) (lf 92370185240710)) (node (lf 925777) (lf 9298276008120105762874) (lf 925777) (lf 925777)) (node (lf 2056363) (lf 8117243009348296425484) (lf 2056363) (lf 2056363)) (node (lf 3391829) (lf 999887084515196960) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 286731) (lf 3424599) (lf 104464342564896) (lf 286731)) (node (lf 1384489) (lf 7896017206044386557996) (lf 1384489) (lf 1384489)) (node (lf 16107839632) (lf 131948912214094) (lf 16107839632) (lf 16107839632)) (node (lf 8389533805) (lf 8191075021639542636556) (lf 8389533805) (lf 8389533805))) (node (node (lf 1812062219) (lf 3539325) (lf 118758396592166) (lf 1812062219)) (node (lf 11879686289) (lf 136351522422836) (lf 11879686289) (lf 11879686289)) (node (lf 8120901717) (lf 9372026971011221946454) (lf 8120901717) (lf 8120901717)) (node (lf 2007219) (lf 8191075022739054264334) (lf 2007219) (lf 2007219))) (node (node (lf 12147925139) (lf 837768495663366196) (lf 114362363281476) (lf 12147925139)) (node (lf 16711622809) (lf 138555109113976) (lf 16711622809) (lf 16711622809)) (node (lf 8523604055) (lf 124804636573718) (lf 8523604055) (lf 8523604055)) (node (lf 1121531563521933496) (lf 7969822183543728963604) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 6375612443) (lf 139646903238740) (lf 6375612443) (lf 6375612443)) (node (lf 127008023044291) (lf 125351037091894) (lf 127008023044291) (lf 127008023044291)) (node (lf 9076870067985174806694) (lf 15235219512) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3227927) (lf 8560145016600784257046) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1597587) (lf 3408225) (lf 6789149506826970382372) (lf 1597587)) (node (lf 12416524453) (lf 7896044227642150830124) (lf 12416524453) (lf 12416524453)) (node (lf 981902380672499858) (lf 1117018059967332430) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1957999) (lf 104463000387596) (lf 1957999) (lf 1957999))) (node (node (lf 11611021453) (lf 94566926155820) (lf 114361021104176) (lf 11611021453)) (node (lf 1482805) (lf 117660227125306) (lf 1482805) (lf 1482805)) (node (lf 104576584825608357357961290) (lf 9372026978707803340900) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8121131061) (lf 8117396132835138928654) (lf 8121131061) (lf 8121131061))) (node (node (lf 5972893719) (lf 119855827861558) (lf 8191327260602071187536) (lf 5972893719)) (node (lf 9224227823600260169882) (lf 8043618184630142189620) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6241853473) (lf 1044959918455324698) (lf 6241853473) (lf 6241853473)) (node (lf 14020088513050675347516) (lf 114359142055956) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 6375858191) (lf 1135026961791287386) (lf 6375858191) (lf 6375858191)) (node (lf 13490512069) (lf 1117018059967332406) (lf 13490512069) (lf 13490512069)) (node (lf 132506789404901) (lf 16845930564) (lf 132506789404901) (lf 132506789404901)) (node (lf 3244337) (lf 6493974574551758274586) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1171591) (lf 3359083) (lf 936838887815741476) (lf 1171591)) (node (lf 12550758539) (lf 1116987273641623596) (lf 12550758539) (lf 12550758539)) (node (lf 52232641372183) (lf 1080983764853276756) (lf 52232641372183) (lf 52232641372183)) (node (lf 111225344864161882050265136) (lf 5682272792713718054926) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 5436088337) (lf 442373) (lf 8191327247407931654200) (lf 5436088337)) (node (lf 134702591025317) (lf 17046683726) (lf 134702591025317) (lf 134702591025317)) (node (lf 1810525) (lf 1130511268005314572) (lf 1810525) (lf 1810525)) (node (lf 8121147495) (lf 7969930266636251168782) (lf 8121147495) (lf 8121147495))) (node (node (lf 14564139161) (lf 1026922978548154426) (lf 14564139161) (lf 14564139161)) (node (lf 12819308721) (lf 8412679166894570913844) (lf 12819308721) (lf 12819308721)) (node (lf 1859747) (lf 16845635616) (lf 1859747) (lf 1859747)) (node (lf 140204310257855) (lf 8191048005539336503318) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 8338730055520019054755) (lf 1135033558995271782) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 119860392116362) (lf 1080966172667134010) (lf 119860392116362) (lf 119860392116362)) (node (lf 8855486620552901755048) (lf 1044959922616074328) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3391803) (lf 10335256602) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1646727) (lf 3539315) (lf 6789194543922755797030) (lf 1646727)) (node (lf 97318390243469) (lf 8855473077860397006892) (lf 97318390243469) (lf 97318390243469)) (node (lf 135804653068487) (lf 1135043453861691476) (lf 135804653068487) (lf 135804653068487)) (node (lf 1085497268139327664) (lf 7010456380421731205134) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 5570207763) (lf 15435874309) (lf 999920069864292412) (lf 5570207763)) (node (lf 93696104730988573316399126) (lf 131956025983066) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8523604059) (lf 1022407285298987028) (lf 8523604059) (lf 8523604059)) (node (lf 66528440295513) (lf 84672327663636) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 14832378011) (lf 136348502523982) (lf 14832378011) (lf 14832378011)) (node (lf 8338874188302428700867) (lf 9150620987438333214772) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9003056068993060733092) (lf 1022435873809694758) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3260681) (lf 90170020102166) (lf 3260681) (lf 3260681))) (node (node (lf 8412490009117514285188) (lf 1144052852877934716) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 52232238784527) (lf 8412697184591615311930) (lf 52232238784527) (lf 52232238784527)) (node (lf 1958125) (lf 7674485122781442850828) (lf 1958125) (lf 1958125)) (node (lf 3342663) (lf 7674593220167616217120) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1138821) (lf 3211609) (lf 7969930276531855818784) (lf 1138821)) (node (lf 7046766631) (lf 9150395803058917769260) (lf 7046766631) (lf 7046766631)) (node (lf 5839167571) (lf 981902372551442510) (lf 5839167571) (lf 5839167571)) (node (lf 893029) (lf 8191093036038052151308) (lf 893029) (lf 893029))) (node (node (lf 13624254603) (lf 3441023) (lf 8191183127821809025072) (lf 13624254603)) (node (lf 16174686353) (lf 639030) (lf 16174686353) (lf 16174686353)) (node (lf 8120901657) (lf 9150612001129799385178) (lf 8120901657) (lf 8120901657)) (node (lf 2023603) (lf 6789140487533087719438) (lf 2023603) (lf 2023603))) (node (node (lf 3691192343) (lf 1026919680013271092) (lf 8191345268403510935620) (lf 3691192343)) (node (lf 33539064422427) (lf 98961281433652) (lf 33539064422427) (lf 33539064422427)) (node (lf 14967062742) (lf 1022435872735952918) (lf 14967062742) (lf 14967062742)) (node (lf 1121530463204868280) (lf 936830091722719252) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 4228128783) (lf 1035945571099918422) (lf 4228128783) (lf 4228128783)) (node (lf 1035945575462789254) (lf 139646433083446) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 57731273498665) (lf 124808529051708) (lf 57731273498665) (lf 57731273498665)) (node (lf 3195173) (lf 107762206408726) (lf 3195173) (lf 3195173)))) (node (node (node (lf 172037) (lf 3514795) (lf 8560036937906308562980) (lf 172037)) (node (lf 15637881001) (lf 9150422824656682041388) (lf 15637881001) (lf 15637881001)) (node (lf 46734814781461) (lf 1117024657037197390) (lf 46734814781461) (lf 46734814781461)) (node (lf 8523735143) (lf 8191291194421656813580) (lf 8523735143) (lf 8523735143))) (node (node (lf 79174434898054) (lf 1026915282100977708) (lf 122057602613296) (lf 79174434898054)) (node (lf 33538930286629) (lf 131953878499386) (lf 33538930286629) (lf 33538930286629)) (node (lf 104576584825607806998102042) (lf 9372063008604333998182) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 7852564565) (lf 9529950222) (lf 7852564565) (lf 7852564565))) (node (node (lf 3825475609) (lf 136348368306230) (lf 120960238452816) (lf 3825475609)) (node (lf 68723570810925) (lf 9297996781644673400884) (lf 68723570810925) (lf 68723570810925)) (node (lf 12986931216839938277408) (lf 1022408385615937568) (lf 12986931216839938277408) (lf 12986931216839938277408)) (node (lf 14020088509751603462204) (lf 120956211920916) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 1319065) (lf 1035953267681312868) (lf 1319065) (lf 1319065)) (node (lf 14027399365) (lf 1135033558256894006) (lf 14027399365) (lf 14027399365)) (node (lf 132506789404873) (lf 1044959921408114758) (lf 132506789404873) (lf 132506789404873)) (node (lf 3424565) (lf 7674566195271317061658) (lf 3424565) (lf 3424565)))) (node (node (node (lf 139271) (lf 3285391) (lf 11006345252) (lf 139271)) (node (lf 33538124898341) (lf 8486466138791496826924) (lf 33538124898341) (lf 33538124898341)) (node (lf 122610110882003) (lf 1035953265466703956) (lf 122610110882003) (lf 122610110882003)) (node (lf 132507192074449) (lf 675618013457858574) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 11879456911) (lf 12482723845) (lf 122058139484216) (lf 11879456911)) (node (lf 1098979476296319124) (lf 15435874388) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 6241869909) (lf 15234859020) (lf 6241869909) (lf 6241869909)) (node (lf 8523800663) (lf 8191327224318187470862) (lf 8523800663) (lf 8523800663))) (node (node (lf 3959644171) (lf 1135009369605242938) (lf 3959644171) (lf 3959644171)) (node (lf 104465954111648) (lf 8412697181293080428596) (lf 104465954111648) (lf 104465954111648)) (node (lf 107598678076773038304280644) (lf 124805576097828) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 1148555360443547838) (lf 6789122477532624715798) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 88253503491431971867082756) (lf 1144046255673950320) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5436383245) (lf 963872580610719802) (lf 5436383245) (lf 5436383245)) (node (lf 909421) (lf 15235514460) (lf 909421) (lf 909421)) (node (lf 3522875) (lf 8560145018799807512602) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1646725) (lf 3424633) (lf 8117396146029278461990) (lf 1646725)) (node (lf 792728653582860428) (lf 9298276000423524368428) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 9076798002144061571270) (lf 8855419057754612645974) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 958515) (lf 8117261024846317568014) (lf 958515) (lf 958515))) (node (node (lf 12013707411) (lf 16107217008) (lf 108864402407486) (lf 12013707411)) (node (lf 66524279136309) (lf 126459138850916) (lf 66524279136309) (lf 66524279136309)) (node (lf 778327) (lf 1022421578950361108) (lf 778327) (lf 778327)) (node (lf 13872496543863466164280) (lf 8191075026037589147668) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10805747853) (lf 139646903238734) (lf 10805747853) (lf 10805747853)) (node (lf 125907571876035) (lf 9298276004821570879540) (lf 125907571876035) (lf 125907571876035)) (node (lf 65427854647335) (lf 124806381404208) (lf 65427854647335) (lf 65427854647335)) (node (lf 3195149) (lf 7674638250666331865110) (lf 3195149) (lf 3195149))) (node (node (lf 1368103) (lf 11543412780) (lf 1368103) (lf 1368103)) (node (lf 100949364644899552838074382) (lf 9371927876426256826426) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1941675) (lf 666609714691473420) (lf 1941675) (lf 1941675)) (node (lf 3457357) (lf 96767761055776) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1138823) (lf 3359067) (lf 8117540257918819696672) (lf 1138823)) (node (lf 3825606697) (lf 94563234922540) (lf 3825606697) (lf 3825606697)) (node (lf 6107619411) (lf 1135024762163740750) (lf 6107619411) (lf 6107619411)) (node (lf 892973) (lf 8191147079233580695564) (lf 892973) (lf 892973))) (node (node (lf 11476885643) (lf 9060139013) (lf 972874282441343024) (lf 11476885643)) (node (lf 3959857203) (lf 15301640246) (lf 3959857203) (lf 3959857203)) (node (lf 136354006221000) (lf 9372026973210245202010) (lf 136354006221000) (lf 136354006221000)) (node (lf 1859795) (lf 7674593210272011567118) (lf 1859795) (lf 1859795))) (node (node (lf 83573018345606) (lf 1116991671687872519) (lf 8191291226307494019142) (lf 83573018345606)) (node (lf 94905178115550791936065562) (lf 1026919677798301748) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 139652943790294) (lf 15234940950) (lf 139652943790294) (lf 139652943790294)) (node (lf 1007707) (lf 104463537258516) (lf 1007707) (lf 1007707))) (node (node (lf 4228079639) (lf 1144031962157006934) (lf 4228079639) (lf 4228079639)) (node (lf 5973286983) (lf 139646433132598) (lf 5973286983) (lf 5973286983)) (node (lf 66527500738633) (lf 2056252) (lf 66527500738633) (lf 66527500738633)) (node (lf 3162407) (lf 114359276273686) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1220741) (lf 3457381) (lf 96768029491236) (lf 1220741)) (node (lf 3959791659) (lf 963864884029276204) (lf 3959791659) (lf 3959791659)) (node (lf 102762974726248130400632900) (lf 1144052852273938510) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17114734831) (lf 8191345237617185357836) (lf 17114734831) (lf 17114734831))) (node (node (lf 1140973581) (lf 1116987274648551468) (lf 12348522552) (lf 1140973581)) (node (lf 93091568025198314593337380) (lf 688206) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 122610245066955) (lf 9372081028500401651824) (lf 122610245066955) (lf 122610245066955)) (node (lf 16712114405) (lf 8191210130727875624974) (lf 16712114405) (lf 16712114405))) (node (node (lf 10805780631) (lf 138547525812278) (lf 8560280160873489334360) (lf 10805780631)) (node (lf 1423205656064065580) (lf 1135006070466002996) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 1585317652275527712) (lf 1022424878290599968) (lf 1585317652275527712) (lf 1585317652275527712)) (node (lf 139105000063196) (lf 5903651740395191353366) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 2885984291) (lf 1117018060974129252) (lf 2885984291) (lf 2885984291)) (node (lf 15638077641) (lf 1144046255204073526) (lf 15638077641) (lf 15638077641)) (node (lf 132506789388489) (lf 1022435876628267088) (lf 132506789388489) (lf 132506789388489)) (node (lf 3424567) (lf 87971265249306) (lf 3424567) (lf 3424567)))) (node (node (node (lf 598033) (lf 3457393) (lf 107763145932836) (lf 598033)) (node (lf 33538393350157) (lf 9371909854331165917228) (lf 33538393350157) (lf 33538393350157)) (node (lf 135804653084887) (lf 1144039658134208596) (lf 135804653084887) (lf 135804653084887)) (node (lf 132507057856689) (lf 7674521152677973508110) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14026940557) (lf 1105998) (lf 12751192124) (lf 14026940557)) (node (lf 34638441930803) (lf 17046683732) (lf 34638441930803) (lf 34638441930803)) (node (lf 8389369941) (lf 1022405085873045518) (lf 8389369941) (lf 8389369941)) (node (lf 7986667575) (lf 8560289127390813863950) (lf 7986667575) (lf 7986667575))) (node (node (lf 12550627467) (lf 9060384846) (lf 12550627467) (lf 12550627467)) (node (lf 104465954111648) (lf 9298140896832749518900) (lf 104465954111648) (lf 104465954111648)) (node (lf 130307766132933) (lf 1022425978070679588) (lf 130307766132933) (lf 130307766132933)) (node (lf 3227907) (lf 7674566193072293806102) (lf 3227907) (lf 3227907))) (node (node (lf 88255274414894044227608580) (lf 1135043454465704056) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 12249124504285802479684) (lf 1116994970223018042) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 909411) (lf 15571116136) (lf 909411) (lf 909411)) (node (lf 3350935) (lf 118757591285786) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1384601) (lf 3187075) (lf 990883183661121574) (lf 1384601)) (node (lf 1062944631225090188) (lf 102266661453876) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 9076798002144061472918) (lf 8486529212276024311894) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 811091) (lf 6125039686479826386958) (lf 811091) (lf 811091))) (node (node (lf 14161207443) (lf 16644104312) (lf 8560289153779092930622) (lf 14161207443)) (node (lf 11511308765289750265880) (lf 139653278580836) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 52232909938767) (lf 15234924564) (lf 52232909938767) (lf 52232909938767)) (node (lf 136905775456473) (lf 8117306064141126238228) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 87971266199692) (lf 119855693643860) (lf 87971266199692) (lf 87971266199692)) (node (lf 125357748953220) (lf 102260219002934) (lf 125357748953220) (lf 125357748953220)) (node (lf 131407277777063) (lf 1022435874480783408) (lf 131407277777063) (lf 131407277777063)) (node (lf 3178773) (lf 855766396733718550) (lf 3178773) (lf 3178773))) (node (node (lf 88859811120682653817520134) (lf 131952938975276) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5436465169) (lf 9371972912422530613306) (lf 5436465169) (lf 5436465169)) (node (lf 1958059) (lf 81373255860236) (lf 1958059) (lf 1958059)) (node (lf 3457359) (lf 101165807632416) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1204363) (lf 3490139) (lf 120957017227296) (lf 1204363)) (node (lf 11879653543) (lf 1135001672419295276) (lf 11879653543) (lf 11879653543)) (node (lf 14430134467) (lf 1117012562409111630) (lf 14430134467) (lf 14430134467)) (node (lf 16980484325) (lf 855760899175579660) (lf 16980484325) (lf 16980484325))) (node (node (lf 3020038157) (lf 810742499986800684) (lf 7674728336952530599984) (lf 3020038157)) (node (lf 12148170899) (lf 16912449590) (lf 12148170899) (lf 12148170899)) (node (lf 1117012018962432152) (lf 8855473108646722584676) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 2007157) (lf 7010555459613533536270) (lf 2007157) (lf 2007157))) (node (node (lf 117657878806662) (lf 9060335670) (lf 120959567364166) (lf 117657878806662)) (node (lf 1126004372998078634) (lf 1144013269854765108) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6376071249) (lf 1022418280818081818) (lf 6376071249) (lf 6376071249)) (node (lf 2056411) (lf 108861583835156) (lf 2056411) (lf 2056411))) (node (node (lf 6375858203) (lf 1080983764853276679) (lf 6375858203) (lf 6375858203)) (node (lf 7047028805) (lf 1080983764853276726) (lf 7047028805) (lf 7047028805)) (node (lf 108807456308923179341512744) (lf 15235268670) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3326247) (lf 120956346138646) (lf 3326247) (lf 3326247)))) (node (node (node (lf 122887) (lf 3424615) (lf 8117396144929766834212) (lf 122887)) (node (lf 11611234467) (lf 963864884029325356) (lf 11611234467) (lf 11611234467)) (node (lf 1761367) (lf 1135024762163740756) (lf 1761367) (lf 1761367)) (node (lf 62129856913489) (lf 5534689832924518449166) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 2214731789) (lf 1144008872412823596) (lf 7969930289725995352120) (lf 2214731789)) (node (lf 101716973740197) (lf 15435874382) (lf 101716973740197) (lf 101716973740197)) (node (lf 9224371956933029675162) (lf 1022407284762116108) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16443547829) (lf 8191237152325639897102) (lf 16443547829) (lf 16443547829))) (node (node (lf 12416393365) (lf 102263507550266) (lf 122060555403356) (lf 12416393365)) (node (lf 8523341883) (lf 1080962874132299828) (lf 8523341883) (lf 8523341883)) (node (lf 811043) (lf 1022438072430329888) (lf 811043) (lf 811043)) (node (lf 14093884496544902398014) (lf 7231817313704694988822) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 11476967587) (lf 1144039658134208519) (lf 11476967587) (lf 11476967587)) (node (lf 614411) (lf 102260219166778) (lf 614411) (lf 614411)) (node (lf 136905372803273) (lf 15235416144) (lf 136905372803273) (lf 136905372803273)) (node (lf 3227961) (lf 8191147086930162090010) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1106053) (lf 3391859) (lf 118758262374436) (lf 1106053)) (node (lf 90673421238057828838834188) (lf 9371927868729675431980) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 135804250415255) (lf 1144040757645852756) (lf 135804250415255) (lf 135804250415255)) (node (lf 1085498367919587504) (lf 8559964868217642598414) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 7674638256168252850316) (lf 14630469639) (lf 13288128572) (lf 7674638256168252850316)) (node (lf 65424767508519) (lf 136353804124246) (lf 65424767508519) (lf 65424767508519)) (node (lf 16913244378) (lf 15234875406) (lf 16913244378) (lf 16913244378)) (node (lf 17114783975) (lf 6789077440436839301140) (lf 17114783975) (lf 17114783975))) (node (node (lf 120409073868939) (lf 126452897726542) (lf 120409073868939) (lf 120409073868939)) (node (lf 13624713411) (lf 9150611980239078457396) (lf 13624713411) (lf 13624713411)) (node (lf 134705543946405) (lf 1022418281623388198) (lf 134705543946405) (lf 134705543946405)) (node (lf 3383707) (lf 8560009908611962896406) (lf 3383707) (lf 3383707))) (node (node (lf 125905692598437) (lf 1144050653250650119) (lf 125905692598437) (lf 125905692598437)) (node (lf 12249124504285399777292) (lf 8412679170193105797178) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 811083) (lf 6051171644292049518604) (lf 811083) (lf 811083)) (node (lf 3260741) (lf 122056126218266) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1138699) (lf 3416479) (lf 7969930279830390702118) (lf 1138699)) (node (lf 1369155862660448272) (lf 119858847760436) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 66526426882133) (lf 9371972927815693402198) (lf 66526426882133) (lf 66526426882133)) (node (lf 2023669) (lf 7231844330904412749838) (lf 2023669) (lf 2023669))) (node (node (lf 1220629) (lf 17046741118) (lf 7969930296323065118788) (lf 1220629)) (node (lf 16711622837) (lf 139653412798566) (lf 16711622837) (lf 16711622837)) (node (lf 6376087631) (lf 1022407285433204758) (lf 6376087631) (lf 6376087631)) (node (lf 136905641238713) (lf 91269397528596) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 120957017686156) (lf 131950455947348) (lf 120957017686156) (lf 120957017686156)) (node (lf 98530627489893313900199942) (lf 1144016568389681206) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870068535266394310) (lf 124806918275128) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3293461) (lf 7674701301061115166742) (lf 3293461) (lf 3293461))) (node (node (lf 1035920284480454790) (lf 810742494550982700) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 7583965201) (lf 9372080998813587701818) (lf 7583965201) (lf 7583965201)) (node (lf 1663147) (lf 8191029985643268849676) (lf 1663147) (lf 1663147)) (node (lf 3424597) (lf 10737909792) (lf 3424597) (lf 3424597)))))))
set_option maxRecDepth 524288 in
private def p34814 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x36246cb927d115e0ca419582b114c64a2c67c527d8be61c844a4894724fa4a3403e48af8d2a17f42f9868114160b3c01b88af137601f4938928d8cc6036c1ac48af865a00dc94588af00fa49c40d88358a51717f4144835902de09d2505c91316c2243c196807d24e2282c0538274a5131a5434487210d024a1c2da8d97060e1c246c4814502820b3c67c82b116c22ca41ac832d0512282a943c6890d021c14942c1470e0d28ae1978a2aa50734ac0c08d18a5030da421b499b8a1a37524ccc99b133201f293fc7fb087149f64a4894724e149ee3c787628ecf1d9c081884f0ef949e6145807c8f2321a43c8527781a201f293ac14700f949ce27e8c16a4e30a3c146807ca4df454c35585d30e4949b638b829902a245cc25487cf8f9e1f6441052038e3a1b7c31c874ca3131c6419e92349093462440b431f863e1d32403c871100d101e2038848908f17943219203108d1fe641787f8a4d7051c115926981ba01f2933c7d90f9d210642c8840a3db1c6419e91eca4cb1c6414c833b0621498e4138530a4c3463c43d515585321c642f685eb0bce4554188814b067213143468752a4bf105c27184a6a4bb1c640a884e90955496e12b86488fd71fac92cc87f104d495e0ad915aa4ab1b34317873aa4a717e434b84c2a4a30df42b8524f819e02ba399c61b0e6548ae1d9807c90932064424922aa49b0fc42c4865c864b1c848a4832522960a84151921ea3ab475402e51498e4217fc122824722911efe43487be9027204c3e1c8230f85492e20b844aa49318ac3af431f8d1e0c7a923c62b0e75491642585e4a48718dc3a552418dc21d2a90ec7210d360a84151921d0989484639084bf0d360c9a3adc75b10f947fe38b83bd0c2647fa3afc717105a1d7c9085231a462201a3afc8170e761d7c334887b0e4948fe4458816a4231c5c25584a90bb648423a0c7150e8148f6390824702be0c9291dc6330e8148e631b8750a46f1aac5a052358da21cfa416c713111222343af875b10f6206491a475d8eba20b28ebc05d23ae0be291ac4ab0952174c3368724a46703cc08f449b8c564672191c7210645125e23e844a88ef125c03c849a88e311dc3468470a46321c4447522f8e2a1c948ef873d8e2a1b34317873c8e5f184c355872ea45b088c10e856283ff150c2a381fea457129c33b85e4a3cf0f748f387e90cee48a63af88470bc9489e39685e510f6222c423481f8eba207a912c7210649488e27e871524461c9443d875f102e22248bc522389fa0f0431987150cd219b439d9217094d488643f8818a43f0f1490ec3c30055486e1fa83dca4331cec90bc407103148563118270a42747dc44752118ce61cea907c5450a8e00aa906c6cf0a061cea905c8830fdf21643f752098c8a481e43e887f10a548168a68850a407222c42852018822133c25351ff911a1d6c40c88890ebe21ec26987250cda129a8fec62b23f71c5439e51f98a8218848e151dfa3be22228fbc871107d47d62fb85e704e147ce2fb85f3063d455e8ab85e4a3e3210442c8808a3df179440e8859109547b614c8310a3d704ec08b51e9881e112239dc7150e75479e25383dd23c7478c40b51e59112478e44587e8a3c3205c8efc88b10f5046605980b1003e01c408c51dd81d6042a8edc04b03f9476617b805d23af1f048eac84f0ecd474e1ae838a8aef012c2bb81fe85ab00e410e81bd03d10b2e165868705a94746025821f03f903c620e84be81df03c4077869c80a7015402980830141473e14d831ea39b1a3c34d846ea397113c22b869ca39300dc09f807c88cf15e41d68466a38f06f40f351c5809a0d8c1c451c38e42090430044678096119a8e0c04b044201f28dfc21705e9000600380010426073a8dec4bb0c0146ee43c87a488cf0804014838c88c3119c230869ca3730ea420451b7809a0eb403e51b5a04a190480a51b3868e3fba8d8c5430e3a1b7c34e51af82c60b4a8d6c16f05a546ae1a4834d21391e3e43c878ea353087402581bd0401469e025821f04051f8e43b87e2a34b1c4c8d184ab0626205c337875f10f61cb28d1c7130f8a1f343af875d10f6207c25484ab0cda174c39651a18e36187c35d8732a33f0c14183807ca33b1c5436883410e85466e1db807ca3334664396887b0ebe1f1442e83110bc219f28ccc5d10baa19f4188919790c221c43e4519580e212628c9c7f10bca1d7442651918dba124c237518f91161f128c6c71505321b4418c91690e79462e8b8852ca313222c41244078eb62232200c40100ea101a8c3c3f307760f728a3d1470989456e390915aa30b188c13a51638a761ac43089162a3070a6c16951818a761354307836b087a0acc2a9517f902e10441b5875f0ff610da8bec47d0a5945ee2a08560a2f31c5431983c10e7619cc253517785fe0b3a39ac6b50e36137439a517587621c128b9c151063145c68a68824a2df1ad48b6c71b0e6945ae3568615065e1c9a8b4c88d22cf21fc3e351658e361cca8b1c1cd0aa545861f9852ca2bf1c8418f515d8e2a205c40c875f0eb621ec44687250b9e1cea8adc241064545662f2888d22af21fc424515585320c5a8a9c71708221344253515186ba0e9c35b8372a29f1c5c0a88314a29b222c444514b89861a6c19251498986451e21184250055451627583bb06fa0faa2e2c23713f1170e2e1807b0b89) (ReplayFast.packedGroup 6 0xe48284889807200d46d388c911123d9644c832f1181222601d868111c601b4009805f007200d46d381fd1a320d0c47f88991182073447482950da20ce431788888f5b14ec41887ad0aa20adc2c482e90e0d222638988d91bb2222c44484f50e853766354860d0a761c4c41887ad10f6154c15e84350e5936ce354860d0e4f1c4c3934d198a8634626d3c289048209ca6b8c6d9109535a681c8f6505ba40a23d0c8590f4135568278f15056642da6a8c03700721ae48c147298e261ca268cc5ad0db620fa678c1cd209d33462d68cc78c6a197a648cc9121a91fde42c87f6992315348694c4b896a0582607c4510d3928c61448278938b00dc01c89a6937300dc01c9182934f0bfc165499b8bee198a430c871081a21824bed1970cf925de0e68d4e92d315346eb48b1841235a2457c99b00b922761b59056909718dc3a6483f8c6a160240bc817111620942964711a3c60f5a340c5410d011a5641f88710fe91a0635b85b50ac1101e2038035007222c445785fd113a196c13985ad0a761c7c38e87110e42183c34089a713c6253c4e288b9077a08dc31785e51096216440e8969130613f490046818c1e162429d871f0e3a1c4439086a90d021a5249fc859106d22762038035007626e234ac93f114e261c4be8977065a08dc31783bd09a6489a340c6a90c1a00dc01a8039007614ec38886950d020dac26d854f198e33c46aa883510e222043968259056a0b4c44e49b99b82369c1e78cd0922b18bc2b8476590d21d9402e47c780ba49ec0e74689906a21c4440450d827201f2203c8af1162101c3e389150be6198c4dc871f0e3a1a24340828f24e2467c28687088f0721dc3c149158c1a011c02689150e0628c46258c0e90bf21fc42f867c989737046d983e519c1303e3498049009a1a2423a89591b9a11146d94a318092346248ac0490e3e1c7448a8d1914620b746c44a31809635b248ac927123e24ec26692228f8f22bc45889b9122a1a2434087c70e1228c48cf47678ece0172518cdcd0d261a24024804d1a3236cc23a844511b91de643c8778922b26e445780d712291dbe3b791bb050128ae509832b146524562a4891519a1287e02e80a1133726a43b149158e3e0ddc26f8da707aa37423e3c5490e3e1f1c06b837709be37446d383d519a11f1e38185c10f8e012c0248d891a3235b445dc2dd11991f1e38f871d00fa143624a850d1baa1c743e3881989c613942738c188f8f1c7c38e84f989f231d42758c2289f313b42788c0e880f22c42d685c1137217cc48a8663080e13e23dcc4cb09aa312a27cc6890d021c24388871d0e3e13e45858aeb15fa139c31786cd0e86223443f881915aa132420884a707822b1227cc33909f21ee403e814506ad1ee619c80db06ad101e203871d0e422a7c559833d161513e638e872113ce254419e8936880f22c438189150b5a17042c488af0a9226e42fe82ff080e13e48cf801b03d209c227cc5f30cc617f406b8274880f15240f684070e42254445d87c71231101e2a481ed0a761c7438886930d1213e41c7899b080e043450f87b916e628ac5b44a1f94d228ac539499b8e3e1c744cd87b914ba29cc27e8a3a8f731f1c3dc499b8e3e1c745b98b5709fa2cda27cc6930d12266c086840709c211bc27c440785d21c743888721143e18443dc87c716e62da436684068f8f0ca40e68d508f731c8459781cd1ab9101e51882370e3a1c4420382e50f6a1ee443f87d90f8e2254188832916e618bc3a144078e3e1c743888ba3177a18bc3a184cb077a101a518c29705322c7250fca3114d2287c53986d1053218bc3a182e5111e1ede43887b693371c7c38e86930d12266a5fac4df02fd298e35889c990e22186430867c933711d44cd84f98e3e1c7427c8c9d186e13dc645491593721a2434089150e120c1c4e44a2b8d9a18bc23a847309c20de43a192130ae1272647d9270922b22c42e0891513721c744f389c90e3e0a3c03e84950a19282e369844923e215c24e4c71d0e3e32746ea84e5186d26a643c876e89f326a427c9272935331cc2818c20922b1c7c48a89a9139213c46104915916216b439084e70e2224544e4c9b91baa1c7c38e850d092a49c24a5c14501b201f248ac4e712a2271c31786cd126e25b419e83c10e86223443f881924022612458c8af13721a4434485f30d02197c32e8707250e08ac06e88b1122a01f48e0804d0b02282c4e348b19162245601c803b1bb235742a68da6921f0cb4195889c9163037434086890e0e08ac943871d0d2217cc390807d2382006c026858105fe0a241a3890f1416252c4e48915125622c40e6832b067a4112505cdd91ada15b46d948af93721a4434485f30d024a2445785b50cbe19742b087070ac608ac06e803b00fa006c487c22b05fe0a240f248af937217cc457890f0456170432f49b98d1217cc34085bf0cba251e1da8704921f22bc944894724fa1c846cb828f121d251e45792890bfa17cc39086630cbe16b44dc8d97121e035c13a82ff128e28ac59449478656282a487c2ff14c6467c4a3832b121d298e4a4832b122526e61f8871f0e3a1c442fe8721195632445fa89b91376328403e82ff0c5e035c5b082751852298c0f684e70782132c30b8237065235448f382551ae14a2e06d807c915f4a2434486810e0e17042df88aea4fb26e44dd9270915f)) (q (ReplayFast.packedGroup 6 0x4b1635d861f25794b0e14b8318a583153c95fc437100620e295ec4dd0e614aee44692b98eb64ade35092b589b24ace309872490d30fcc43452a58d42184c26992a523c21c92958c0d101614abe240913aa55b121c264852ca557060c29952a988aa127a953c75d0a5945f626b917ca54b105c26992a3877a129a950ce8b0316398294fc21723b14a7611281eca5371ad43835299845a171a94bc411252b0f042535293850e0a0c03e526f886e1ffc40d526d804e045a92fc0f3022d494635284870dd949161de84aaa46b1d8c3d58280a40311c42378421022d46ee20e84bca3671adc2e3519986d6153a8c6c22d0b951fd63fa88070891460606780b0a2f3421c2b6911aa2e7433c375913aa29f0d741c6514b903e129a8a3c47f0dd921361de884c8f5b1ac43d651458e264662814c6b12301369e11b914e812b011c04a4a318a8240a2505c53d1415245619d926c91171c4c937487f8e3e451a2b0c5410ac121f63699250863f1c7418f48798e42452a43bc4fd22f121c638c917290df0cf48c648698c624512432c53d2375045608a887c83fb1a340fe48638a7a245242ec61d1461216630e8da690af1c5c92f411980920462427c7152469213638b920090670ed4201482f869246ca18ac7190629153e29d854e820300bc08045718a7a15c20eac03103a9074601881d083a700c40e941cf8062073a1b6c03306d9028601680a08227010408941f5808607d20fbc04303ed07ce02181f283f7010c0fd4105805e04120ebc03103ad07e602181f8820700bc0814381808a0e021bfc04506fd1cfe38a873e8ae714f42b941bb90fe06ea3fec87f0ff91f9643f88328ed7222c3b547df909e1f7a3cdc84f0f351e4e42787928ee7213c3b947a9909e1ea23abc8690ead1e6643487988f0f21a43c3477b90d21dea3ecc8690fc91ece3ec87b28f471f643d1480b905e202a401c82f10051fc641787f0908b2164922483590b2215a3b4c8710ed1208e438886e8f5f21c43d747ff90e21ffa3f0c87110691f5e3eb87e0902b1f5c40a47e78fae1f9a3eec82310891f5641187d48f57208c3d5479d90461e723cac8230f291e5e43c87dc815b21dc056478d90ee1e5a33ec8650cf91e2e431867c8ed7217433e45e5909a17920ddc78b03751da63c681ba80bb1dac02e47638ed201723b0c76300b91d663b0805c801b1d6400647578eae0032948c36b0c1e1abc1ef809d04ee07242a9523b8e2a48ea188c71906210c6638c831886271c6418943178e320c5a392c7130e491cb6389872c8e571c4c39547438e2a1d0a255c717095512be38b84ae894f1c5c25344a98e2e12a2256c7170959154629d85508aa714ec2a95197809a465a483c545120d47ae02491ea9ae31c746b8484b8e3a212a927c047249d20fe2a1883e880f1c6c20352398e3a48e2399c71b0e65490e38e9242a4831c749204577843e15da947c21d23b548b62a0922ca3bb00dc8ee51d3809a474a90ac241242948ce0249232a41b18cc90640f18e3e03c28e7c721239d471e10e91c688cf088c233420180960802102c04b04090e36026838c871701341c54389809a0e221c7c04d071d1d3e38e874e8e9b1c743a647518e3a1d423a5c71d0e951d4e38e87528407012c10141e78072079a260c71f098112fe38f84be864f1c8419344c58e3e131225ec71f0979130e38f84c2838f151c0e343678a8a0d9a059c0470165161e2a185868237012408d411f8092047a08ec049023902c602380b0815f011c05740a9806a02a2085c0370215045e02481168ac715042b145678a82159a2c2c5430b09160e2a185828b03150c2c0457f8a8615fa0f2c03903c907b601c81ec83d300e40f441eb807207aa1b8c03b06e10dd601d837486e700ec1b9437780760dda190c721064145ae389916a8acb15042b245698a8215a239bc71b0e6d1cc638d873090cf00e443346818c321a02929c71f24a507fe02581fea2a300ec8a8514f865a05448d1914e8eab095c1298e10815b1d540064095815a024c04a8600a51b3eec7f481831d354a26846864121094a1e85890a90dd6424a93ec69d01fa489a93dc5fb048e091434e9273883e108401552599ffe438429590e4a44f17ec2fc809b241d47c6013801f078d479e0bf8179011602a286ed0dd0ada41da8ddc62f0ae5465e1b1838aa1ab1a0c3458704a1a71adc2da8704a07318440e6825c9bb337640268470a053151c2fd81e904e53ec61dd83f307d9158635b91750ac13eb636e84730d0a1c227b2c62f15f9376636e847108e60d941c5470f89e2139c610470d8e1a19fc3874d518dfe1bf40a4487d884221f2483c3ab07620d9a444c13b02721c2243ec49508e9219e032801b03d11f1673f8f55032a3eb2216cfb11eb60654742405f806e00e44d388c100761a04471840711f2017c3e2842d039a35c446888ff067e40a241bd25910f91f16460803b0d02238c47c840700be20dc464842d052a0ce438981cd11a208dc18887c51116376446c4837806a00e4518890f120e0cbc45147b182564762216c035007228c444c41fd8d0a114c384405f9aa200e401a8da700761a044448d7111923d9444c88ff1182238c30a81cd052a1ab4368805f00da004c0fe8039205210b415b82d9206110b629d87130f621ecc42c87d9106e221c43385530e5a19f421688d8a053) (q (ReplayFast.packedGroup 6 0xd3aa2cc62328af1af43985455842600c4020812523a9514e11783b90e061732a28c12d01c6111408954318aae0dca065c0cb2861513e2ae837281f303e434e544d8aba1732a25c05900ae016c0e787950efe1dd4a24c101000a0282a23c45d023551163818308a8871dc4050544181ca040aa1fc469071150f63bc8102a8771e543bf54398112032c05746718ce219e4a1bd1fb22d20c42a1ac22503d148269048724905b1334273882ca45700ec91554338aba0ddaa18c089015150be20e847296831abc35886a3168150b6378942b8ed621aaa14c67506213fae05d80b91fd539e606380bd1cf13bce017803300623bca6b3cda91ace15b46e354278c2a1aac39354258d4a1a9c5a25423a5d61ca2a10d27308e55056366873d2426218aa06c68f0d3611ca8a7c3a7229d4eae411888ea74b06d40e7537984ce079a966c6d1278145e63a091710a65118623094151536508426e93a5111a1d6c58193ab25691186a068515282a12d414d9225048a17eca108a9b09ba12c439093a5111a1d6ca0f84610d3e4b34581446195364e94446875b111e208c368869d239611843718af9040a2c048bc8c6326f24ad28bcc6a5090e45e4376541f8dba507aa10d40d1609507e390829b0d7248942fd869ca83b09049f4941b8d0e4892a0cc1370239505e06680b08f0b04043bc8784a82b50342895413832a39f2a08c6bd05364594a07c5ef244950369ec84df096a5022a05c6a10e5150261a1940786420c8c34785f70e99501630793cca8071dcc3be5401877a0f7a9fed1d527f94ffe362873ea7fb20442484c83a7fa30f42438c82a7fb120423e8c60a7f703cc08d53f98ce6176c25353f7852a0b929fac7410e7e173c3348724a7e7044417253f187e62f1a9f7c5f7064d4fb623d9326a7d71b149e053db9042207c933889327b54fa63119164a7c71acc9f18b3ea7cf07242a853e5839a1ac42a853e38d5e2d729f0c341109d4f7e14a89c8a7bb178c18c53db867e1d0439f85dd0cea0c629ecc34326c34d7c9b09164a7af1af48b253d58baa1cb29e9c151062d4f460e682b6a79f104425453cd86d6154a9e5c1e305a54f261f98b34a78f0a6c93d91ce8f4f1e9c3df82f8a78b1aac9e1c61327831c948ef873ea77f0cac9b453bd807200dc16553bba4f648929dcc6bf22f54ede2ef84a6a71f1ab430a938ea76b0d0c3a787510d1e47ca9d9c6d90e9d4ec6044802aa75f1854392539986864e643a853ad8db6161a9d5c6ad0d562cfa9d4c6db27354e9e36e939aa74b2b049d1c63323394e8636c939aa73f04449cec47f08954dce14c9372a7371ae417f8708a73317dc8e75397826a045a9cac29b24494e4e0f18562a7231b8c2c0538f865e1cb29c6c29b064120b6416873ea7170444240844aa713091c191538786760a640a883190bc649729c2c237065a49929c1c2ef2703208c378537f8ba21c929bec7d10ef604029bdc11f246603d419053798d421aac63053778ed621ea9bac07b00ee1282988d3110895125e08886d7081e125a9b9c295165545de35c9176a6e317fc13a5365a6ca301a9b7c417082230f29b6c1110dae11f4925536b85320c4a9b4d1a306254d9e09d811ca6cb0f0492e53638442080a9b0c5e70bde0c7a9afc67f0d0e47cc3a6535d848a457a9adc75d10e94d66038840aa6af0a6c1674f999f3206247675355826e045a9a1c4f50c6648ec1f993431f614d4e3bc8760a6a3078c9a7c6210ad14d3603884a0a6970d0c99a53498c461cc29a3c40f086d4d16120915ea687063c299534185361a7299fc7ff1046272421c82a90de14cf640f88930e7d4cee446875b0e494ce630686a90e494cde04980b2a66b09048e7533383b209c28aec41122b90d861b08370a6631b7c31c874aa6531acc4e4515d8d561344445915d094e2234994532f85fe1c1a918d23108954cb641388250eb6453439285cf0e754cae8a684a72653176c39d444986f21122993c5890e094c9601082a4a64716241bc857ea643207c254531984820fde0ad9224815702ac1dd83f707d948b62bf85850bce48b498c531fa3be1c9a98ec15b06494c6e4018884a633476c0de8562a62f0d741c452a789b24ad41f992a711094c56307847d0d5e103c26a931386d610dc1eb87ef10014c46405867ca61f1a8c20b847f25ad4c3631c86df07560ee42bf530b8c721b7c2c3857f04461732984c3890052476a983c1811f114c1680a900d07ca3a2a981c3c70c014c0611191daa5ff221439252fd88663cca97dc61f0d761cc297cc6ab25ef136c95952f5911a1d6c95a52f385fe1c32978d01b201a11147b052ef8eb620122b0c5bb0ac14b3e30f92cea5af0dac96b52ed8d6a4a6c1dc8708a5d71d6c43652e981e64b9e09c8116a5cb08bc2e352e38d461634377526384824892421c22f0b9520f644592628ff31a842668487111621b437843ef8782105c41e884324421fe440584af07de065422652e18892201c40d47ab8f561d8a96fd2d309554b7604880b2a5b7409480d86eb1fed09fe3b187ab04fd4b662c691998c1e466296bc4cf24de213296ac88d244221328b9d17322854b4e8f0872c911748843ad888aa5a3044c3c18758a59f1aec8bd51b38dba01dc24a870d23661c22966c4c72565493e048924ea597024405752c98db21d2a963c4cb077a215a951c4cb2545) (ReplayFast.packedGroup 6 0x4ac08055518a82150caa2cb5b16be16445ae48b1aa8a22c46ac40098012073aaa7c2b5274933ce098812919e555368ea86eb0f820be2aa5c0bf2a93020c05054358a82151ca1a4b6b828212825b3cb6b16cd551e15a8b3c99cf551c67682af19cd551e15882b31a9d551610a820f1a911f1e0da87c69b8b37143b05543817e031c664552d8eca1d843b894498ef251226e2c779020936ee1628d129b6f0eaca964d419b6e34f46a0851f1a7536de6e28db70a4236ea6e2c52b0a463712aa0c14707561282a4bc605292d366667784331b3154fe629858b18b52dae2c58b6aaa7b02dc8ea4d138a82151c6894d378a9a34daa9dc68b0d2e150c2a2838b08e954e66eb8dcb0dd6361aa9bc5e3095954d62a08547045207a2960c60f06d64b02a99cda50866372aa98c4e3082e12a2518c06900e6035c06e8a30aa5f1f743b1552d8a86151422a838caa57372c6df852b1a8954a61d78372aa3f0a14117865ea8fb0b7467e54478a82150c03380650b8d1eae3d5827ca727035c20149478d161a0c1db8946a2a30eac3824dad8f1a1d62689c22703d10ade358854d056d277e6d68dc5088a344a4c5c5410a86260603c80770b8d25e61db865b28dd25960ac81550055245e31586c523f5244635f939288cb01042328e6090270bdc409849090230714152455f8276511a232c55f008a3b14232845d1da211a476c85210a3e3a2c766857d81b6100a2bdc35d06e5157e0228ec508ca117476884691db20ea428f8ecc88cf1f7c408446588ca01e408e44658afa3b440228ec500863a6c2338edb08ca046c09a81391c8a3aa438686eb130210cc98b8ec088cb11940228ec5004e0094075838d1c8a15ec2af86bf06e63b04219898112f21bac2a68ea9058e3a4a2afc46500863a6ca3e8ea90dd6260448b843305663b04749855f06e515ee0228ec500863a6c2bd867f0d72454435b951f1d823a4c219854d12f115f60228ec500863a6c2338edb08ca04ec1d5811b093a03ac35c91510e021adc7228ec11d520b5474982b30a9a2442232c0431d3601147628ce119be119409d845d0756046c01394850afa0e32236d485022d11960218e9b008a3b146708cdf13161194236869d290a07144b2820100ee045a4b2c0451d8a11a476c8cdf19c211b4a428ed100863a6c2bc952526623b6c4b286eb25ce3aa24b2c9df0a1225924c5c0431d360114762898b0afa337c670914fa90a047a4c5ced100863a6c0228ec5229e3b04a9491a908ce3a4c2b38edb0a9a25e44c5847f136954a6233952902721c32a94c11b08ce0094386952784420802a92c5790afa1c128eec13523b9548e0de81e4aa43087c1168584aa3f07a416a82290b014d76150935caa3b161c980857eaa3715a4114917a82bf057c9c454a58d465292a78c6d929e1413606d80dd06a9388e711904d04aa4262a8cc0cd2595545e32c86530c0154563ee877ea43b1a6c90e55138bfe0914123887eaa234e04447550f868648e2a86d19f00fa170438654bd86d652f2a85c2890cbd542636891faa937526c4355507844e07b2a82c02503d1540e31a85ad0cb954062668487107953fe30d93d6a9fb21ac37854f5882e53d2333d2710ccb199c2f3866490fb14f443e54fb8d6a1ccaa7cc2ef219153de34d84b10972452419354f5899a53ce39291e1252953c61a1874ca9df212495654ed8e4a4bac37652ab87f20f043168607099a1c94441887b110a1fdc91f875d07da4aac25552ff903e181c97f54eb8a161d4aa74d4c90c85539e09c811ca9cb220c41a8642a9c70d0c9d9521d898a0f1490e54e1883a11baa6fc4b9064953763108274a9b70eec1f552fd8b2a1bb2889d11325fa44eaa6cd267112a47eaa6bd4a30aa15356060827d014226a43d254d3a9461bb2a68c29f01de0b4aa67d1fb0bba0c42a66c7af1046272415c842b0de1532e37794c990462152a63c3d707e21972a62c5a70c6a1972a61c63724815306375843686c30d841b8835d08dd52fe49f881ca97b153c1eb94bb8fe220e28bac377076645d2a5cc2a90ed552de11481eca96b0ecc1bb54b387660dcaa58c36907ad52be33786690cda1a7c3db880705ca112c174847b0e11282e1be8a0aa95b18ac30483fd0c8552ae11b8310a92f18ac3628595292e47eaa54c68f05995276a4e88908fcb1f9442954a78b2a1544a5186eea94b16542a754a38fca21b29f3c93f27cd528614f8107059d527e0849292848709e413a81d9048600aaa4ec8350c89526e8a6873aa9331ab41958726a40b481439d53938c424e4a9e3c721278d525e9028642a92b135ca49c6ab0e495236a4691eaa923524452084cd1491524626484d714b9523e2e0805f00f9523607a80f729171bf437b869ca9130acc0e754878236521607b80f50d394eb62e393ad0b99520e15082452449520608082f528ff1f0c3bf547d82720884184479f8fce1e7aa3dc0bf005a010407187668c9f19543278600a8f30b140855431876650c2a3bc6190b9151d631c8752a8e714ac89d54718b9601dc24f4ab989e62ae2a37c0dd081551b6038849ea8d7035c2044ab989de2ae2a34c3ad071d294e5298487090228fa529ca4708fa294aa33c7d70f015196a3284e309d62aeaa32cad909ca2ae2a31c641228548263039208a8c30e643b2545f822250647cd545d8bda17fc138545b85f6)))) (q (q (ReplayFast.packedGroup 6 0x9ba73fce7f03463d52741cf5903463a0a73dce7b1ea2068c7fe4ead9d0a3d6c0d1901c9c9f3ab47278f7a9d5b06340c48eac9c833b7477781a31c8137e67038ddd034637e2b2dc41109fe0f042575513aa2648749125659906a1922b28c6af06d65944b2ac4112ca9595e49f87ef2521529e30294a6acab0ef4256454f899e153a322c7e50c89594e3b58830aca352fc2a9564fa5ce045c08482ce86bf0d7c1ba564d87620dca2a7c6af0c0a1654208836b077a153ca5f84aca3cf1b6c2c04ffb82fe03548f34eab9d563fec0c48f78a96352c48bd564b86be0dc2b24d58f0acd591e0bf96458282042ab21c04d070e00aa651c5911945590620884aca42348442ff84c0ac7f47348f58478aa37546c2e5917aac7b008c213563b8e2e104442f5639aa26487419356378ad2546c0f253e78b2a1a8c302949d122e09ec44893e704e158d61d685ccac670a24b18c61d0cc558be82882591c4d52a633f94a8a66708fc999562d927e20d42a882530c8958ae96e80b30127024c912562983063abab13d4e7023a04d4167521f8c1a1aa42a8429f8d360a7c90f84c4884b588c4b284bf09821094b12c3c50055588e21183c309795886015804d2c05587e01483652c05587614d9262ac370b2ca2e826f02d2130ab0cc72724cb49849325617a906498c0f356158c36212c33f9164a93b18ac30289170b2a5272b09c61b0c462912b08c6d90e99583e35885952c114b7e1de84d325bd583639b916d0bce19fc3a654cba996191298fd31f23f552ae14b83292955582e1448ad0989f1654627560985de1b2c37748138266204aa47c5bf291d4eee39093baa2b31c548ac533b8c0e4cea407c12d101d07de10781f6858304fc160483d899220f2a40c12b29010fbe27f83eea73f1b5c9cf527b8e4249eaa6cc6d129b1119e1cb8466a68f1aac9a3547b824651eaa38c3b928e14aae27992aaa9bf12c4a6f46718bae19c296bc6af25ad46ce03c91b2ac0b0a64b0256038c72580aa84c62b2a1157a611695e8abc704acaf155df875e577a945c049251556e611595b8aae304acab8554f8412553ab03c0cf2ac1547e30e951ea913084ca44446189c21182971c4f527c1222e268888a8a7f1b1c97141bb8a7e06ea3b4c53f0ed1560e0a29582aafb089cabe5585826a5612a26c229289951161179444a74b08249d24a318bd228c2a52c6052949556e2f4955aa8f304fca3c487d8c6221f2a62c0f523d551d630c94c4a87f0ea4a1f5379844a4de27f5c0bd1fd539e60648e78a74714249d148658d9a219208ac6dd0229218e366886288cb00fc232457b874e15ea9a8c6df28e917ae35f9350880f17ac203528f837a4a3a8e9c3a723a5471e01c91c6a9b30cf4a6c91ecac0b08dc19e8310ac071b7ca8e51598a7a456439e533ba6765422ae8c29f2ba1580636c9242abff1aec39955fd84820c7e1a1831eabf71f3c18b54378b9e1754a1b55f98772128293ac22b24e957de11281e4abeb0edc32d95f3845a1732233c12706b611141b68467092157c61d4838eabdf01ec03a826726f2008405455ed8082049c3b253b983ca4ee40f341d1836a0742af5c6b70ac557a632b82690521579e06892caa8670ecca1955e582661d92af1c2b30209578631e8404abbf00ec06b807d003a0dcaaeec14501b648aaaedc6dd08f1576606b80a8a33708b48cd55d78132025c3004e4f8322393aaeac0dd045a196c14855d381b6102aae8c29d0055573e06b817eab9b00a40f355cb81a2100aae4c15d00554a2e09b928aab8f1b8442553418e424d02ae2c15702a6483aae1c0cf01294d1e26d9346ab830eec1eb55bf890e135c3788673086d56f6903864888df1a14346870883fb11c436e81fd08dd56ee1d4838aab73089c137546d80ea51b2adbc639157d56d68b686b50d7a2a1aad9c8950e8156c626084c3083a1452ad7c29b22ed56b62d6870cab5715142a0837281ef03dc9fd84c2ab53107428584bcab4f18d42bf55a588d2046a07cc0fb01f109961328600ab470eac03e55a18df61c04077559f81e605daacec63d0801565601395948cab0edc31086550b99566e15982f8ab330ecc1b855978efe1f0c17c5575828a128213cc3b92ae909be13785ef04f1565622e8388aaeb0514aba543d804a476a407c491287a203aa22c1472889564e0a3870307721272ac8c3ad0711563e1ae83a706e156361d88498ab1708bc03e5589819a02baac3c5b50c32197aac2c0eb0235560e1da849ea8c30114a3042c7801e005c03e42bf858e0afc34e544993525122a3fd47f020956061da857caaff0d7c1b9557d857e07a2164c22f0b910b0608582c105921a72047c12928810236046808f0c0155ee22c9576a89f0ecca275523843a548aabcc07702391d9e0178766aaef04ec9fd5575806a034c03e47b989b21ee2ab9c0d7011e02a2ab8c0e505660402ab7c07100f2100aab6c07700f215e42e5544d87665132ab5c13b08b2046a3cec7630f860bd20fbc043073215b43b1879d03ed55a603b807b06e6009c0855567805207a207bc46301ee046aab2c0f323d5465603a9194aac708240da81d2a62f0e9c98b519b81ba466aab0c2012abf0084057555d888a3452aadc5fb2ab535366738d4d1afe0ad4675555b84ee50d413a555999ca04b469e55578c4655563419164989f164462755538562) (ReplayFast.packedGroup 6 0x463c8f657858dc65cdabc1c6350dc6169c2bf576b85320c62b83c4dd2e0d58d600c976aaa6f0a6438b81512cd658d4a9b578181ea047abbfc61d0cbd5df61db9392aef749841885779865a4e14930d2610e595cd631a9734acb759acb2d542d85de50b2b5ec1e32d795296352836b29495dde26e97758c461cdab4cc4dd2e2d586e1948670908724440f195990bd60ecc014842306ba580c421918d2c335af4b0d487f8e261a94177832b2932586444085e12d310d8620e89112b3217ac1d98015003a00a41e1836110fd5a8630387130d4a1c94bb18883110224fc41196a08fcb16543f2562d8b2a58b2bb9d6430b0d5dc626e931caedf181c392576d875e1022bb5c06302155da60ad850eaecf08ac8e4576580e20a421b0d58f2e920d82bb1c53b26ee4ce20aec2a302ba0c82bb0c4a108e95d7e0ad970506455ae623f86a52d715cde8bd958f2459583626e960ca99f5cdc48b467185de0cf414c86c50e32533c3389698a2d30cf414c84bd098613840a591690e7d5cfeb9f8916aebb1374b9d575b8c364f5c144835506a2050c184951f844e47d4a8f5759846e0ca4a6c45738b221b2c8fb88230ae60b6437753238776190c99183eaaeaf19fc39953b7910221ec4e4923f276d5d5629e9754a7ab459c3ad93d506215d562c89146ae6b1864b9a575383625d461db8402ae9f18ac99d574d82ce43d2a9bd537063121c611b8870ad431a942ca96a0a9a708dc196942724c20c42a52c59529a65292ba5c719046e3d661dd8f58a5b31a9496c5169a2d20c62ba4d56508f125f62f185df12fa21c2b35c33b05320544b3557478d8a491ab7ac7170e76223cb7a888ca28f1a942079146ae8b150c2e18dd69b37208c3ff86a5087a366c37656b98ed61fec43596b8ae870cfca55527f8d4a103c23f876b24fd5d064e4881b094d5cfe2ca853b0d8a1c543528891111e24fc41196a113915cf630793cd233207242c491f50cbd5cee30d8736ae73463c4185737911a459ca5557358b4e197ab99c50f0e9d5cc62fb8274ae5f18648bd5625ac46589425e572d82b20f14262572b8c66142439d57298c3a09d2b41c53d2d055c9e2c693e4a84f0cb4a135725852e4ddca4c5723a3c25ab2b90c60510895c7e0729480ae3b463c9e9571b82f205fc0458160ac0f087cb035719a87205dab8bd5a90bea5b62b8ad0e521da1bac85b57138c1e5c02a2cc4dd28b15c4635d8562ae1f17d4b84570d8a16530ab85c6e10d395c1e8b686850d0e5c1ab84c41d0a161312b83c15b09ba4894b82c5ff09855c0e01c803705a553ae37094eaae030ba41b586a50fc21ffc9e6919903921bac16580ff08795bfe3478752adfb22149595219a4322132b7dc1510a024f6c25454c78c1e0dac1de86370c36490c270884d103a24fc3f794c723315be6a5a8377075e1972a63c589298d5bde40f884cadeb272491093b6ade7453448b56f1a0363e6c0c08fd6a99f1f2444794ce8ce3178433856ef9d5e06447ff56eda1ca436c2198f14a2bb14048ae56eb87621282b74c3ad08e15b9e3428478adcb11cc238841f07155b8e0ad938cadc31b84285874eadbf406cb6eced103123e6ab6dc4e126615b662859240adaf1f3c9e750039d6a3e0c0c49002adab0ebc1bb56d3813a09bab68c1512ccd5476b21951c94cf29842c68a66a9df0fe427294ef2d9f1324b4d56cd8c7215fa8a3c6c92856451ab65c3b106ed464e8c995c0ad8b1354b6256c984f61932b63c4d5090e1a94b3e85952d8224fc33988730dd95b161f9881789ca205c42656c3807600e42b456c18d4a0dac95f967cad7f09ec0e492149093212442654b1819a0252940c58929611bd635287ff10461bd437885890ce64a048bd56bd84de05d416552d788224b5a9cec40f27395aee09f810aa98346641b594c0ad73451cb5bcd9b086d5ad614f96b38bf21a72b58c6dd0d720a6c93d9394853f0a7414f56afaba21a723b6c0ad0ed95ab626893ceac831344b2056ab87461d92312c5590c494fce36b93f29b3716241b4917a9b3336646cd56a98db615fab53c6870d1e1c2ab52c3bb10895a8e0ca8ed2ad431bb421494a4ad3f012c0268586ad2b5a54471569d89a25a6a394d69911021ca2b4dc4ff252d5a66365829529995a5e0ad961c8ae718a42c886c70ae55a563108564ad2729fc4888ae2ad230394080568f805e00cc21d565b82a2596ab46c3f52b8118fe1b586af0a760ef42678609127e1fbc42291990c7e0f5ab45c0ff08715a26420887c8cfb10dc401867cad0f14f43188844ad0b107434e56838c6248a2a00c4cf2801451e3529146ad03178c18a567f8c5a59dab3ec36b2949451e3649146acf701e403b85ccacf318142ca8642acef0fd432147e5a94a1f943215675813a03fc0be5673abf6599ab1ac7c9095a177c4e447958b0258d42c3400d8f2a0032b38c589122159be31c86df0b0159b6076810aacd71c6440d88211392499c2f08318a99b1a94a66566987620dc2b33c4cf2ca90fbe1be83ef10f93ff626783bd1ff93a268108e8903463d7ab1ed63d02c1599601c803504dd0f261e48648a73b1b249ce55998bd656644885663804e0582b30c0f902c14f2e35f93caaca3133cb2853df8d964f7ab2fc6e3107d597606a80a89ffb47bcb2a4f7b82d209da7a6cfed1f4e06647a64f598c2e21127aac169058a)) (q (ReplayFast.packedGroup 6 0x7d6006848703ea318c61c91a121ca324c1b596cb21b5318e0fa861b090e1a9400686cb187246849eb8c9316b20bbc19486f114be21cc144893f2e7930e6aff8c38988f1dac43687fb18775adc9284c398992104430d84870d4a003436582990e324f5c60382ef0de221b4910963b2d9e14ec6154c078cfa2d8a0fac00d15da121c352800d0d960a6438c84c9180e1aec30f8c390b1249440fa886c98731324208917b06d210dc40087fb0fde20d43b5853d0bae5e143ab8af8980f1324208848718063016b628c2a98071a9433e4a618a7650ac97e4a0dae961e2a4cec4112cb5218631683f92cf120fea5197ac8f33120461c46f5a2ce488437a4583890230fa215c40121e1003641f800d0d9610ac2c187990c2208dc4ce45838f3208dc41f800d11221c64bcb8a0d14c213c43fb886107e60eec29e83eb06f22bf431a8af50c32169c2bf8583251e19fc2b14a61907e00345624a0d880228345624a4387f21922506c86107e636f24cfc3fd0c1219223ccc799107e00344fd499d867a22348b38719111e14ec36588910f3220fc00688610d465ec44598c0a921b18ac32148b5875e0dc2438c4d518c521863198f588f332184352883f0f312186365800d107e10ac44788b510e2267457a8ad509aa183c43048718d96003441f842b111e208c3db833d05320bbcb0482e30de216240f7848105de2bd4570960f0a7e21c245ac83f001a1b2c4478823121a26744888589116a1bb24cec83f001a2a22486c88f104620fc00686cb05de1bc445ac48715a922ce26a8860915b0fcca6d48719606597c57e47fd8c261ff2437c2fd2f6521864118860907f1a8419e86cb107d21ae27384cd278120fe30984d90ffb13d49e04799801a2b5237ad3dd095d19c630996a488570cf4bcb91fa877f18cc6034337853221c215dc3bd0996497211ed4cf167907d69109167270d07c648881e30bd616241d986ef05d20b2ca4f96bc801b00342739189111a459c91084cb270d06ee35e916c801b00340dd81f125f6131c30f86bb067a245c4469167111e208c3db87af112220d43f7862b0e461b2c14c87190c120ff432186490b125c448bd81c906d20f5c1f085e30bbe030418c91ed04ae55243b887750ef61f5419b82ef0d4e0aec9ef86f105ca10ac090944083e30cf448b88930eba0ff4a4b8c43090e135411e852c8377003419e86cb053219c435d861f25f61ccc263899d133e311c0fa86a5090e223c44687ff10461bd46cd86ed05d20bcc17780ff0b122d4cb88917b12220b3c0e483692b1e29643478437245a08dc30b8413082a2be4080862f22b21ddc1df80ad03e206ea338c79910de19c4351800d067a1b2c14c8c472c261ccc9eb867f16760bbc3fe888f0f6e208c17196090a7e07bc2c4883f18891ff619e91fb0c66300a338c60f001a1b2c24384d50ce222b4435888f03e919c61b5860f0d461b2c17786710de221cc436893f0ffa4f3415a843c90df003443784c709aa5cec623486f801a2b2c3cc886f0c660034b0d8c1d115b186c9eb8a7e90df184411b853b001a0cf4365871923f65d64448888f1eb221ac30d93d7166521ae41186a3188e2d4c430c4872e021bc23ccc00d0d963234621861b0d4a121c9eb8b4f05de1bc4435914d2f491d5e30483bd07fa4a0432142e78d4e582211ec4f1183507d619e9788801b4b1426e833d0532003431589171122223c40381f5029608f417385ed0c06188c26184c11486103420e84e12c0a58b4365938b18750b9e0a58917111e208c3db88910fee18ac26e86cb28ae5ee4bdb80f105de583c60284e12f520b9211ec33d122e224c3ae848709ea5ed20fac33d122e22348b38299063208cc11b81f51486188c9f38acc83eb0a6419e8917111a459c18c8237047608f42f0936b111e208c3db87230d961c6435284872e7e272437686f1082a104c2ce859105de0cdc3e8879903ea0b9c0208757115a5164486400daeba2b44bae92c509ba00340a588610bda130c342916c90c3121c35284dd067a1b2ca2b87310d0a12fc2709189111e208c37882ef09aa50da006c4870d4a137419e86cb05321c6450685ed0c4621842ee823723f622d453088b3111e4e0c0064861867a0a6438c831910de45a43e485d710c1283624386a509ba0cf436594572f4e08cc2ee85e3046e47ec448888f127e1fbc41186f105de2d7450684d525215e9e19e82992f4e0c62bdcc917111e208c36594570e625edc34f82ef2c1e1bc42408c3aa5fb1a8c97e57b7af3e2cf2bdac4d52f695e76278923aa86f50dc59a979d11255816bd39604af6b0ff42964a43af3e290ab16c6a32c595ece03e8309014e078c13752d5a5aa1d0abd8ca3b29562cdabd7c11118e55eb6351860f0aa15eae31193d6af5306547d857a7a4ce2254bd2c4f523115e8e1d28764af43139c951579f87fa525abcec75d2f0f13c48b05437922e47ec3198b34a63f0a6419e94370e4e5e1c98f579b8bda17d432f579980e601c418441b784c209a4300400d8a761a94448888f111a24fc4e491672332501420a8413063216640db81cf047a0032bcbc63315895e561a28354af270d141a85791a3a20d62bc7c0ed2c895e3631a8582af1716bc3718635070a15fabc4d1fb0c66307233ec53b06d619f2a6ec24129b94fde17793f6ae1f5c3cb6c531fa86e4c7abc3c87b0bba) (q (ReplayFast.packedGroup 6 0x1bc44368dc910bd078624386e503ea11dc1b781f10d960a6438c8dc90826078464244138d4a1b2c14c8719132507863528a6118fa1afc42f876b0eae21b43fd85e70de21bb421c82e90b12164407f82cb190207840ed86df23b616021b7c1f103ea1a9436582990e3237248d0885f0ed6201443687fb0de21bb421c82ef0b1203fc1b784130bc2167c36f93312d9a138422445e18b2216345ae459f96b629845b24413969229845a3436f85d2468435e97ab059652848e3908705ba047c7cd41f1801a07d42cf840f132226543f58413082a10340f886a50d961b9414c975d1916121c4ce8b4d25ee184c441888110f61e84411918f0de21bb417997010b1231fc30c836f0d7e295c2b18d9b046e0cb4a6981c902020c5c16c825f0eee020c3b480ac8b3f07c431e86a50d960a6438c86712ec6121c4ce89970bc214f42e88725110221ec3ff8823231e10e421b86f10dda0e7c178859f0fba0bcc3bf810101ca21d24cbc6cb0ce21a94414c71905322724414467183ea1b944cb847f08ee27dc6e481f1001a1a94365871908fe0a6433e8cab0c32217cb5c886d0d7e19c24fbc6e503ea11dc0f8899708fe1a9400686cb05321c6430d93d723423724a168c06932f1a9400686cb05321c6464591a118fe121c33e499390be201429bc4ef273d07c600681f50a6e103c4cb8993190e1fac24386e508ee1a9436594a518fe4b14645899d256644e45a68881104643940f8832d14ad27d635f8757890e1a9442f8c468a6f1b940fa84770d4a1b2c14c87190eae272429b882991024aca3abc4871b91187e41292ac8a6f1c6414c86cb001a07d43ab84870dca11dc35289c910be451c93f882910da162407f86f105d20bbc60191390c3e32dc5b98cab2eaa0ff435f82cb059e32c429b96b903b61a3c0d485e72f22160230fc6a51392206c26e89f50d76187cb5c49f5a58e324a3abc4870dca11dc3528c870eae322c3038dc926ee52523abc6a5090e298463f92c518761aec30f8c750fda215463185d70ead21d619d83188fd710442078c7486c318b461b41f583ea1fac2858361098e56a42fa924086c307d43f5970d06c110a686e933886c31fac0fa850b26621a942148487133a1fac0fa86cb053221d430396a1292a220441192510b22142c20e972d0676142c370829929a627d4541836115dd21d619d84290d4a121c4ce8a85053210a4a6981f50fd61b2c3728af913ee4b644218af090df187cb61442983ea1fac28594c303ea1facb4c850b0d964cc458183fd0c1210a457e47eb89aa21d43f581f5083a1a94372886f260545861b592ce90eb1a949b58487001a21d44ce92eb167121d600686cb16e60bbc37888750eba30dc279916090df21bc1b7916927071854bbc51698fd6186435f86a5001a1b2c97b8613110622043f7882324a216248bd8369259e28f21b7d599003a0dba437c7eb0c321afc9b581f5083a003436586e50e32279c1b78a73046e185c61b848709e60fcc1dd852d10522094411968324a245a4658436f8c321afcb6182892b3217ac48881e306de16e44379618a607121c9b586a5001a1b2c9c192f70c2622044599302a70732ac3079382a70b220c3f792cea7071a941b588b30fda220496792b5186d4b662c692d9294649429b5c7eb2eba07d286ec58d21b94d3603a934ca3270eec8c952cf87e657023f5c33b0fd64b3c185840107fa0d14878530398564bae27992a6a59f121c352800d0d960a6465b84d7133a0cec5b694d314da4acc3098881104622cc9289671194d4a46302859525fa5324b3f47eb8fd607d426e840109aa4a061fe912e8fd707d49628487001a30c465384f307e613541b5860f0a5a1facae044298c521644214524d904e14b28c4c61f27ad45a62c497849eb308dcafd41f58d4a07d443f8f59090e45a4a6184e1231147b62438881110a208c3ae9251249a14b28c4d2a7157545a643f8aeb03ea3d64a6186e1090e18dc43f861b23421cccb7c868322d22b948c48455221a0dac57151898e3a580c2c380290042070c981516995c61a94365858d24a221cc49f91989eb3135443f86a50d960a642438f59133a45a430396a10e4a220441192510b125a4cbbc89f0a2d321fc57350dda5d649427acc87f15ce2bac43f86cb23422b8c6cec487294911b638e86e10d3a11e48e6813b08d930ee30f86bb090e1a943ff8823187532561b48589259d30e62688c3898c7121c20886a52c76311a214d4e924a107d600681f510fe327426b8487001a07d4214887f193a1a94365899d16b2327435284df0c264bdc44088231166494464985890c321afc48897850ac645ec52f8c952352563c19690dc933b1b2c177832b28461bc243fc4cf08221a943658c388ce31bc41778b72885300340fa899d193a136c006899d085214ec64981f5193a325c30389ad13561a943658725110221ec411918f0ce24e1443f8a5f03e22d62338c30b06760d146ce4429801a26740fa8c9d09b61c6414c86a50d9600340fa899d193a325c30387251102272441188830fde5a84649867108525a346114671801a1b2c38c86f10dda0bbc2c48b591222297c61182370c5a19c24cec1f5133930e619d9536933b1a9400686cb187213444ce4c3988221a9436582990e3230e4959888110f6272491f85df02a2590261cc6a5001a1b2c4cec99d186d) (ReplayFast.packedGroup 6 0x44436b844b10121fbc8b0457b8d722b4c2bd9437157a18340ae869f0cfe490c270931087bf0dac30784d507bd488e1a1884a9767103c5d94cb388220dac267843a992318748fa866298c33244822478581c604843c24bb388fa10da1efc3f3232508561de84cf0822183c1b587150a76421c42692d7103a206c49f87ef108a1ffc4ce83df07ae18bc21d82150746030c096914682bb1ae4569815d0af71ae4561415d8af614240ae492f8b86450a0aec6b90d7a05742bd8bb3157a13546308c32911711f4644415da5f215ec5d9862b0d7221ec8a6873b0da21b3c5cc857b176618ac43d914d0e761b443a0888b0672495435c86870cfe0cfc659923d02ba457c9ae8bad125e17dca8e4cb38d722dea445c57b176618ac55e860511161ae435e8c99292a21ec8a6888b0af61ae439d86d117411afe30284db06d61afc97c4c618c5618141b5968d0fd24534617c73b0da22ee25d9c6b9185e318443d914d1765318635c86bd25f232ca5d9c57b0d724e8c5d9488b8af62af435c94370c1a222c63084d1244630ba445c57b09ce222c2bd86b9286e2af430684cd24463022445c57b0d7250dc315888b111a1d0419c8abd0c1a13443af814b0d3e4c44208868728ae0c845e454978c0a13241b583bd109a0ff43885457adf615eaa1bc6b90d7a2c1aa16c62b0e814db6274936c996b103c23e8cb4a623104426894f2a4170fe4a4a883722f932d638c829902221b5c98843ef8da60fba2bdc6b90d7a2c1c2bd86b915a51afe905968c8af750b465a8abd0d7e1ae426b933911061fbc49f860d08020dac1fe899d22c2441c2c4858b0af61d5c616542d957a183435c84db2606220c3f79161185d4c0e26d9339157932d655e86b9196a181435e8cb918d2136c1b592f911061fbc981542bae465252981d68d18694bdeb44881c957b2af435f86b915e52af655e86bf159948b610d848709ae14b41d1936a957b4bdc43d914d26061b1491686bf157a0ce4a158aab2dc645745714abd8d8a47ec3198abca8570cfc9815423875a08a42e6540582a24f929f3c88125f14c0e35f93028f2b181ca4a41dda51e07743ca53e5acce47868f092f8a7bf195c30053dd82c60d3a9e6c02f006610f29cfc16306b14e2e362915ca6ef07845f3536b8a6214b409780c70f394cfe1a191cf0bee1d4a981caf70d7e2a5c0f0926b15554bde97c922ca5b3116423b527f8d8e181c2c894ec89fb18cc27e873aa4d70d0c9af522d8d7e1af457a51ed83c22ef28ccc33f06822dea8b4cbab03c22fda8aac7930fa531666288c610b1a3162627cc4f2a7d158635b8560a2a70fcc1dd93148ac318dc36c8560a28f54bc2d150ddae8e0ff48c55087909a52fc4fa507587560e326e4c6dd0e15366e144972899171ab495545618c3216d4ac390d30ac219749358706990f20dc2994c85abae5982640c3e51f2d31f67ff818318eb50e47574c6d876e562a631ced903123e8a623c4dd0e6d30ee27686cf248d30e61fc86070a5a20dc3924c118d8a1cea603c2950d66217a601c4e70e82222c4464b5b8cda1c920e1c21f0386476a3e3c2090f8d2d3608e81170dba52125a4c6b50e612d1e8548f030866428256dc2a3064d29f624092a694c318b49044a57903e5bf2528c41709ee4a52527d21f0d124ce2526c0e30ecd28de308972693ef1504ba249f58d5e50124cec6af2331265e30893e4932b0704abe49938d4e4cfa338c2fb0ce1264630483fd0fde20d443f82570c9922ce03985cc90ff0ef426583dc907f163441f853e90871634653482995c22bf41be8ac48fd7183c8b0477f882213449db872d0ba2174c4e4881b22a51da62088c388eaf1b7cb664729846e284a338c2290595078626a81e08a6f0a24a8f4413865229ca0fac5892cfd07c6148835883c30784207872903ea29f429b81e1081e07c40fa86a50d961b94209863708ee121c872832d2566220441186f10ce213848f6861d254e28da338c2e92662490c33f868f2c4e3e6c16e94a92352421a209c7570a6e078420781f103ea1b2c3728477090e4394209832d09c219c4200912b10860ff4528475783c2103c20881f515b11ca629b81e10cee1a9438c82ef06561ca2338c4870d4a4bdc30992a7110222cc60844138ce2121c29b81e1081e07c40fa86a50d961d5c35f92f7110221ec411918f24a21bc42c48911082629442c88a4f0c721b7c2c0922d251e5922209c299046e0cb4a69915505b2104c2b191a920e91d5e29b81e1081e07d435286cb25ee184c44088b315b519c629b81e1081e10440fa86a50d960a6463786072d421c946368881104649442c489112ef2293229bc1e1081e07d457086e503ea11dc243913903c207c4365840f082213748d08c6d0a6e0dac31b861b2df244322cfc1c3040914de207841118da529463744498c6e58ca209c6df2d9a4c5c8bd436f844a0d620f0c48703c207d437284771b91078635281e10d9620a20f0c1f50d4a1b2c37282990e32121c1b781e108ee37244c9844883c30dbc0f0848703ea1a9436586e505321c6423b8dc910be201420985370d4a19f463e44138c3227d21b7c1e103e2121c31b81f50d4a1b2c37282990e32186cbae93d7234211dcb7c8dc9221a217c436887f0de20dac1778b4e83c307d435286e5090e11dc1b781e10892372420944498d960a6438c8b4b05de))))) (q (q (q (ReplayFast.packedGroup 6 0x255443b8943129a251449e840907f21394898485780c6019c24c885709aa250242bc52f08f630444a284e71f16215c49e4f8baf0e24f2608c52f00c601340248067083a11e44b1c6dd0941250e2978061009a019cb248877155a253449e840907f225444a184eb06fa445a4a8c6e1083a258a43bc06300ce58042504857878201340248827104a48848a6929510ae21dc206894312aa1b8423c47eb89ca0fcc26687eb249914be297893c8fd748843ad92a30cda4e22297c52f12a21fac35589408a5f4684297494980c6019c250452f80ce0184201852e905718cc60847eb89c211ec953452f9292138400e80470092019c23d894106e613541f987eb06d63af43f78f8b031220ac29756498c721b7cb4f55958b5a5aa22afc3ab2b2a157ab1dc22123b5584eb24963b2c25258e024804d08f125864b189610055584e27a84e113a6273cb09563f8d1e58fab24d63b17f614245e3563bac920d0cb1d965b2c0b056cb02565b89e613bc609563bac765b845f0564989e62f1ab1dc505178d4e5e0759396ab470134ad1562d822e5d82b0dc3411539586627484f51935584e0ad9512ac1313543f5467d8d5e135433e5605ae1217d4a7555ff8d7645928d2d6812349076e0ec81daa2b318bc11b861722b157ee1158290ab7f188c120941b0e614e2626992b2a42702bc965938890cb060c75b4357a8320d5a39ec73d242621921c6c3a9071956a614b86ad2ef5562e0ae871f0bf20f14b57557d8e3e5acc262553f82ba1c7c20e850b0dc25ad4b84551f865256d2a14c6cd0e854ca62089328a84713fc25543e18a765c821ecc3e10ba60f629e6c5430a8217229d5c0a704dd4d9697c868913e94cf63378316a63714ec30783bb0bc94ae62c3858106c65642935c22903cd44361508245064d30867be81891d5d0c7e31b831e957b4cf425548df8e3e5a12168c15d007200dc16841db83b6471c20ac587284616020aecabd02ba237c20a847f263649aa53ec4e309d630821efc53b07bd1af61b5910c88533aa47ba81891fed105646f841502ba19fc53e884b08522a4c0f08343154d10a620a867f248618dc46f815d157a1af4b6c926b285210a443d86cb247e4ae454a4429890e18dcb6c84e1285210a426b8881110a208c3ae92510a5a137c2c483f12272199422a91810eae447c76a83e5157d29f69b28add11be10540ae8abd24d62b0453e842915ce4f3457c538783c22aa25cdd38717352ed65da81e117f14d969b2926b91be10540ae86bd153e07849358ab2a70f07845f25365957a05749d588dea5735a745474a7d91be2af434f84ff29b51f1e02187c691bf29f495c88df2a3e2af49c38bd5099a4ce443d923f26c94e1e53e8abd11be547c20a867f24862a4427084cd267221ec91f918f270e0f04255815115494e1e9c38bbe94fb2adc95c8ad10d3e105446f815d159619fc31b874b2db2138453e8ac8a6d705449e9867b09514ae655e815d11be2adc306936b2572214aa9bc93f243d12be20b8151095d24be998892eaa5f056ca04551fa4d610529b5c62d26d5542e1448664a9db07841968a20a63f183c4ce84d5263d10a636384d7085153a616581bf0491536e3069310a99f05c4165545783c22e9220ad457082a2b5aa60c61d2a15515ea2b84db02ba2af4306949511021a7c411836b0ffe5c4cadf54a3976e07845fd549f81ba100a8f6d1ed17fd515e35e8415161550de2798c22a79b18e4b6c441589ea1052431c58d10c54d1e5c2800d17854c6e1b592f926364d1a9d5d67d0d124be29b5c5952ced097612f80c104b94cb6109921ea6572f2c0068b8ca42f48fc99544fdad9e485c27e522d868e19926d6c73b0c662a8a4b5c15b2e0a4e5235cc00d17290efe31583be882b1ae426c841511bd1ae620a86b911bf1af456a46b982ba1b1455e933910f64534b958ab6882b135420a86b911be1af454f48df82ba121c3628abd054e1a7c306942922ba4f04996888106721ffc41196e3279a494437888df245910f6362974727564bf220ac4d50d7a057434f84870d8a2af49f0888f104622343ad942924a2224c3ae852d0a62031c3ff86f105e616642cb8891127e0a9cbc393cd12d61d843bc836b298210f420a81008d73057455e86bd0d724f84006888d11261d6c3ae8dad090e50a45e584d52f0d36b60ae86b927c222343ad800d0d7a4adc5ec46b982ba1ae4446875b256e4dac35e8b9483f336b40fc536b8d72224c3ae888d0eb6223c55e942902ba2af441186c524a216642cb869f090e1bc43ff86bd054e13549e6893526d51ae60ae86c50e7e5cac19f8b748af70cfc2bd415d8d7205745695303911a1d6c8b0c4d926710576a1b8abd0c1a0574a4a887b229a1ae48b084f502b945869f08a9c82bb1ae40ae8abd286e1834634930311061fbc26b916118694c0e0ae86b9286e4c0c63454298c1a525298fd4bb22c148f6196931e96f7052cb3a457b8e821cfc2ee942882bb1ae456986b90af6057431b96d9247a2af45bd915317312dee0ae867f248613842bd86372db22dec55e853b0d721a7c65a8ade8af715ec35c8ae8a3270dac8c9523d8af61ae460f8b7b02ba18dc55e853b0d721a7c33f92432db22e2c2708c15196a30225bdc15d0cfe488c2bd815d0c6e2af4a1b860d0d7219fc5f58bd709ae490cb6c8b7b09c22f8c5e4847d081e) (ReplayFast.packedGroup 6 0x36126afc04500863592501ca031b552d9e6e3955d1b5d210e6af88431b010226044809102f92d962a1955116ce28ac2ca8b64a39308bc8e44b678a862d9caa847e58c0a1f926e1c68b0be20d2c3a64da58416095ca6a4da381c60b74a404d8d8ee60282526c1211499196e2a085430cb535fe1cb95e48cb7196c94c4d0badfa3692501cdc3088a34424efcb21166e0cb450149258c7a171a223cdd72d2636fa221c2dd124911064ef84470882110c68544479b52111c6874d73826e4fea6b0c68b0d2e01240268474977717a434187308f37011c9d842f7824a0b745dd82f70f361f021c6c5430a8a0e32697c0830182028268fc0810141347611787032ce93426021820f0ec1340600380a099f71a6434182cf2869339e12c93a49777083416e81f2976317c42f496cd2d3a197a515c58d0b162c024bbca2b0302060c669484385c23412168c2d117762ec4345868310861c1c38483b9127615045d585fb0d3217a42a1916506b22ef40a28cad12ee171a656c5f10bd2198c06d948e97632eec2a082d11756210c2f885fb0d3217a43419165177a2ec432f86632cea25de1148271059a28844bb8b1e97770b4449c893b10861a2c34c85410a8e1a0c5dd87070e1232ac11685bf05120a3c03e81e702820b346a68b1e97771a0c2f49165177a150442186990a8e36545d88289051a28840f3832f059a2c7a5d8c543176215045d59681177532ae34585410a861a0cb3c870698bf317c6994a2b99fa065466b4645846e5dea168d4ed05a2210c34c86831456341c3229397059d19163228a8a9457210c6bf85430a8e0b7451546458a86151c3228a2b840a3582322c8431afe0a9c2a0854705ba341c322811700ee04d40f48ce68c8b0a9c4218d7f0a82150c2a3854501d6339ca9a81e91b2601ec2b6838b1b190b461688a6b0bf61a645858a8b06562ad4ae29224882728ac5ff841316e50b46a7689030c8a210c34c82d12a1a2ad257fcd011a2a15b468546458d06210c34c82cd0c8a5c04167830b15fe0d149ee4aff90861a6434182cf272e210c3418699059a151c2a0864503ce01ec93581c915fe210c2a186830d320b348d48cab02a20b3c168868b0a8233ec0f08cad0e0e32a267dc5e90d0631ac95e8c4c995b210c65581510bd21a0c6569165193932b62a0854506e656acb918171194606041b58d0895ff15041968a6526ca292a322c68310861a6416681c90bf617a43228aff04e932ae68e8cfb05ba347a57fc69905a21a0cb414645aaae15042a1827b05122bdc5858b0515fe18346b9864498bf51f469746458c8a487a535c5e92aa928c68f68c6a908728c46eb8c5f14d6051c51885f10d3217a43418cab045632b417f97031086197414783b5120601f2656c22b14d6051c1848b050d0617a48b28a6b146217c432e828f00be0ed4481919e9957317c2f48a310be2197c5824c5f8c7a2bfe2a0854315fe2c142c58af694d728c434586830e0a32b42a38541146217a42f8865f051a0a240f386990bf60d1c8af86830e66197434587051ab6375c5358c5f1b2a09646678da319560bf4aef9712995b210c6eb4ca3ae4e34e2421cca30a82150c580884319595c9e697856d1a855c86b908dd6aa4f150c2a39526ae47150c2a2838a9b4745a46544d579b4615346ab4c5f8a82150c62f8c56ae4335ac2b68db0ae27375c6d2854d1ab55ad669b8d4299d333a46bb5685994e5a145b6550d8bf61a64b5a4b7f977a2c7c1958b7ea9db150c57f4a31ae261c0c2a185412a1a0bfc1839535146253b2a86d71305fe54d41a483070e06150c2a0952b1463356c1db92e515ee23fc51854edae260bfca9a87030bf61a642a085e90d0654ac1a6916522be09c46ca8cab1ab528c65458903039a543451889fc946729c451994ed14955c4e2a185410b8608bcb3a85c9077217c42f48663069a54aab88c9972e7252aab82c3b92e095c261179674ae0b08b49e64a6b8a82150c5358a64ae0315042a396889b1f34c41298d34995728ac6558b72945728ac197832d1661362e6618d8b079e363ab7ec5410a8a0dd2a99d53319ed571647f89032b895bee67d8cd50312346a0ffc21f03fd5b362a18547051a0802a11c3c128455b0e34586830e115af632d8358a4f315042a38039044a49e40f34d639a9215346b156b9896a144ab5bc6eb23b125de197897694d729c42c68a6a98bf317c2c68c68ad6b57149124d379a6e34b2b59c4cb193932ae65581cd14e55abe1599480ad531a6434182ceab57151c2a295aa9ae718a457f4ce999d210cc6b956a58bd21a0c0b98730ad43356c6be8255199d5a7611181fead3301d403985c69947150c65155ab92ca494a657c3b12b55328e65185950b1632ba651c5410a86328c65456938c8235f2b44c22503cd5a160e68a6cad075284052920ead0316344fb56798e120ee494c56778772171a825c2b10566412a204c3b5081159d61db93ccace317bc2fb865ea78f0574b8193c6acc30ed42505277876a49dab2fd01f225e148c89f565ba03e44e4295912ea9fb429c951d05b04aa38c288ec5290a4e44aa88bc6c509ce13243528487242e53f27c5c4870de1304627484aa92ab184c350859129ca4aca2e0c5bf0b8201f24a2d12d1da60f9488e49439d9a25061f4911890ef1a8493f4857a26244841f28ed88a5f14bc030806710ae)) (q (ReplayFast.packedGroup 6 0xe2c00789412261003e0078069015e3b323d6c037006a00e46f982b51c151af62c486468d131ab4bb745f9890e1d9a205d4ab039a463c3d6406b857223fc2c4858d2cde23a202fc06b1182004402f85e7006a00e442e82b9081617e44f188b929e20ca44a745f985721a2419788a329e222f2205c0350072217444c803b0d02238c01c8cf080d723d4460806d00d60c242fc806d00d60c2403784a1216e0bbc490848721c90a9615c88fe802300dc01c86bd134e2304035803900da0a9c00882a50816413c1598309216d102e00882a71e510a9600882a700d600dc0368ef91e290046153840b0db21ad48b285e70e961d34a7d886f00d6004c036806f23b600441a4929b0e124eb422a84988023102c9ec8011001e1b6435a91650bce1d2c8b685e90e36004c152869d0962058467145f9913a17e248dc6b127a1243e11b889888170ae4205891b12de277443789bd007200ec4c389cf121e22f40e6911520ad261e437806900da01bc31e85951a71102e15c896f13ba21bc4de806900da01bca7f85cd0816273c2ca8d3692df0ae44c382b912de1cd44d5496f857221bc4de896f22e358248f196cea2d7186c31b865ea22b0ae41b58986a0ab133ca635035878247bcb674f59a06e386412c909a9e5301ac0368ef9913a0c242fc489d806e00e415782b11df517e601b803920860ad478642b98572057401b803923062324468800d138a23d215cc2b911f217e447787330d6a1af646c88f510de238c035803b00de128424386bc8bf3236446082b911f221bc47186050c5618f43588037006a00e4036806f113a2264137827b1e2623d42e68ef90d8a1654a6582af0bf13c4e35a93e8913b0ae447c886f11c600e401d81cd11393be615c88f910de238c302863d0d6214ec38a8037007200ec036806f11ea17343628595294e154477c9055106210bca5c4eef8b12482215cc2b911b24be443d914d1dde3c1e27a942c9ddf0d044644d8389b24a0215cc2b911b1243e01a803910b9216631a95948573232415c88ee8d1300dc01c89a7121d0ae636887150d1223d400688d111ea1aac0358035007200ec0368859113226e418488c122d60cbc177888105724e0269fc15d23051a26036801323b61aac391803b0d02346447188e90c1a017c2f7861d1132136c1b58d3f245e1a244688339239e23024dcc15d1371298e14a8a629af347844264d778c560d0499d457b90f6463c8a684f50af535d67778f230a563ca26b3c891106a24326abc15d265d34fe368923c8d134e3c3449162842b1abc10a4a4d8082293215cc7af05de0a54a6682b90866360a69ec6190ac934ee02092d09a7317342058d37806a00ec71e9115079e44ca415d78722e220aa15bc2b722c534d633992469a670ff4a724d1589e220aa531c53b14c5343e12b90349a1b181c3954d05852e05447ac925c9a0749742f1936a99ff054411b8615065a13a48d1933d25bd33f60ce81951eb933a674381991c9133967d594131ea5328e3038ca299c700dc01a817699bf04bc7834cd98dc250ba669c4c91229328e275920a92a7441489484331e4924ce49981e1129d1b1e363859124a124e649c898713ba07844a946458c2a191263bc6af2581317e30781cd2ca12eb6243927e96cf0a5c35984db0c262d9a5ccc36b22c52d9e1959261062521be35d886e8a131404284895a95ff00b401f953c90875224a1d9570902719041d1827e8bf30acc78944418c1e52f204fccbb1a161a5c34c85410a8e1a0c04f85f919fa05cc0b781651a22338c07e8d07086a110466980bb1026340c68a937919fe46b42a69546902717e405e80bb1a1a196c681479b8dd6204a385c00d164517e604f85f9197605bc6a245f9813e32ec68585f902ca05b46728d3f086a1c2c69880bb2872335a385ccbb1a6a339404f8d0b06d21a642a085470d064de43858d2d05a61e6c66b45f9813e32ec34b869901fa110442186970d3203f404f85f902e65a942618aff0f7206546924aff8d2e17e40b984c32d4a11043dc8cdc908725dc68d479b856a02f459e8d3b0cb65ad2385c09f016a1a5c34c8441259603f2220c0350a8e15143cd409f9976342c1b485fb0bd2333c06093dd276236ac1c684411aea34c46818d77088a1c2c0b88ce904ea027c51f470b9a160f546bc4441a7624f746d5838d199e02dc65d80b51a160da42a085430cb611040ff834d19fa335c69e8d43194634e42228c771a6e4b2c6dd817688834ec432d93dd1b560e3466780b7197602d434585430d061c2c0ff884316ce11046878d151a0a2bfc62f4b678d161a0c3858cd91a6511060ff868b0cb61a0c3858dab071a1104a9c85410a862e9c5d68b991aae2d9a66cc5431a7a350c6518c5f8dd62eb2220ccfb03fe1a2c32d86830e1636ac1c685432a722eb45cc8d67088a110466f8cd8908707fc62f88431a2e0b746b5484383fe0d2c4214dab8d161a5c6d58474a7634ec466753dd999e030c6df958127b951f62f885e90b82197a9eeccbb1a894ec60618dbe9b570ea4a9d4d6387560e2a66fc047006e1a2c34b8171080656ac1da8daa9977337c05f80b919764ac4aa14cdf817250e466f4d579a160da46ab856d1ac54af62a185452b75196e1db865a86ff0d6c1bf51ed872a47526e3c39923a936ae23a850e9b03549c6af4d658432084410b8d591b76) (q (ReplayFast.packedGroup 6 0x1bca93fc3431ae149d60d881af0b8149c62da865ca46300b4019927087eb1b6438443db805a00cc1dd860907ea0f6a283c507022248c493a527d81aa0a4293dc0ef2c8949de3ff93e6a4eb141c8ce52738e060d62938c3fd07b149a6a5d9162a4cb1044b4748af8182082c4578d2ea4c3553c15a87930efa23a2928c20b05ba48f615894808feb1b4c1be863109ee0f0420b87f507d5003e007947ca46f003c93b522f801e5432913c00f2b55170600785c0a43b003ca9f520f801e562a905c00f2b4547be00796388ac3003c2b04667801e199a8f6c00f2a39478e0079772a3c3003ca8951c1801e5dc28dbc00f2c4946be00796b0a35b003cb214ffb801e3fea212c00f08490a7e007829ea33f003cb10519b801e4a2a8c1c00f2ba1455e0079274a29f003c98e4965801e25928a4c00f2335445600794f68487003c1215101801e487286cc00f29bd415600793baa0a7003ca10502d801e49ca7fec00f24f53ca6007927c9e33003c9134ef9801e4a4a4a5c00f12953b2600791489d87003c9384325801e0c9275ec00f241d382e00791c09be7003c8db402b801e00aa03ec00f00f9377e007861d048535fe12b82531bbd34e67128255209d34de04c83c699e31c74b854ce38a761ac414a885e8d271a5c34686930d0a453a66dc00f076a49a266cd2a10342063c7b04cc789c653d265ac4ef19691dfe389877e99671abc82a48e3808a238a636c71726512f8e05d827c93c701146bf42f7841a0bda4eec29b278d275e19595a8939f1a6cb1f47c780621f1a4e2c6af29b526f635593108ed31aac3b4493d8d5224f2421c09710850ae665782b8937317d495c49ad8d5e32ca1f7c63107dd26ae789975a934f183cb28498982ba46ba474c12111d1261e072955286ff0e4c1bf4983853601a24b7c50b19b125ae0ae935692b305749a0495182ba55a24a7c15d29410b4e0ae82d2859f057416746c182ba1b024a2c50b12a125060ae964e927b1c4cbb149398e2e4eda499c7171ff924860ae9626921f10fca2f4799890e1e6231fc7170c7d23fe35194a691f30574a6848f58c125a32477c00f077208b44a548e981c60402471c0c723d923463ad9167052e52642ea8310914b003c0ad94f72c7121e60ad8878913b3e7c76a8189203d1e7e7cf81951da915ee0c18e5a8a1305449ed925c87a71b8cb4f41b9837225c41e9889d13cd0f4e97d81b912e20fcc00e806713820dcc4c481fb89aa0dac88041b98a1213c4319857b0e2a0134025801d008e019c1f983bb06e622944688fb11d963b0c74b8cdb1d7a1fcc3fb851507a60d6c1c99157112210fc0dc93a324aa0e043cf81fa91a30fcc02488d11f2d236610587aa91a30fcc45284d509b213c43198189034248ec44888930fee1d74456853508f611144c288d11c620f5488348d180c2005c054804d00924d244ba88c18cfe1a1423a48a5808e2292284c57b0a12257427a88d911261d74460896d11a213544ab48d18032005c00d801d11a20ff4bae896091a3011c0248f931d92062429948c1a60623622bdc8c10af6234448486ad25ea236627a93e1123d2346460889d808e1364468457b9182184c26c889d008e15ec468c3f3114b2344764457b927a2364452832d0af61caa46cc01d2b3123561a0833f15192346026912f07ca447a44ec29b11821504284804909b2184c44e84f511a214544ac8f9d0222247a468c15d11be247c36186dd06824f043508966913b230426c850909e2227428a841d12d5232626a8984917b013402488bc91834bec47d48bd883a1b7423a48b9809a012420e95da914f063c0c58e5c9147149480945098a2614244d6897109ca132c44e45098a260134023850910ae44fc265895a913b0134023894491332134a5f899c90df1e548ef8c3a9087003c12295c88f5b06d4421472788b24d9a363c15d23b91a5609c8117023a11aca42464b8b62331a2b8c2571a5d1436007919e883f003c636436d86b60e4c1b64405844e0b14a829478859b0e6c01980c7025e1d8215cc1410762128424c86fb2b420b0420f8370854b01d403985ca840315c434a83ea80df18b41fc85910d8e5324325406d8d421ab491b406b8c5a20d43fb83f5264501a60ae82cc80bf121c23e8be280771ad42c4858b0e0a1b6c5564039801e03748cd92750e0d00de30c85b52bd500d600780490a19005635584d125a65902009c15d068e0b2c16782250382079a008cc6529fe2d12007c8c9002a00dc15c893900d20044007832d0025003e037806903c2017c453800f02ba5c0c3478035007259941a3874d0bce17dc13b4013807600446d9806f1102208c02f82e900da004c8ed86a90d9601ac377406f802a23d2034c03711a1017e9de800e807700dc468800f0076238c2f58899121e004419688c924ca0044a1388d8806f26e40074011801e057401b80392306004401b800f00720b2c17f89d71266260a00ac9c5001f2354034806f00be101401a803900da23bc1fa800f052253f444c400f80be23bc1fa862d002223e430983bb00d201bc20282a51182004c01c806d001e13843d6872711061fdc41a83eb0c860de42c480150eae0804474856d20591eb64608037007200ec8298f19056a4362393c6130d5a1c9c39283d50f59005601c803b0b121534b4a400f80be23bc1fa806900de101415280152662) (ReplayFast.packedGroup 6 0x13e445f9022856f0ca415b48bf88e213e4a7d84010b8f51cc89844518d6a46848b694fb1e261c2438686db02ce0d648e09298884f0bfc35a91650bde17b42f391a122da53ec4a7842700d252a4165829d27364bb494d816b021205c40ba849906b25e441169299275a478c6f980cf0135109e17f86b522da4684a7d8f1327760b3c084817106b2109c94d870d0dba470424c4427a3423c4c35a916d05fe4eec1678171117e00a41ac8225238e253c39a91650bd2179ca7d871b0b8e522c1dc842708a24eb22e3c2ff0d6a45b478991a127760b3c0b88359044a53ec9d491c10b8d4eee347829d24d64a6a9dbc259276315344f951c180ea01ec1484e9187fa4fc2710cfc11faa19047f04de384aa38826bfcd7f1d2209546f1518586721ad48b285e7234245b478991c1230a0bfc1a88353044a05c40f381c1059d2e965b1949716b128b65f88be927c628b45d28b2aa6d71b749b553818a461484895536badd21c128e0c71b0d6a3c4c8b691a122ca179c2f485ef23820ce49c0936b0646059c9278353060e2d3466c538f868229d29c0c2ff299e0d4a9b5c6b522ca179c19c96111e26468495f83392c224dac82751c1867258441a88355060e0bfc0b38b4d064647049b5d35b067629d44f581cd152d4d6e55a834115194afe907921586760d0455a520f94ea27ac1948a8ca2a31b6cb4f85870b020eb428645b38406382c36d85b322a215fa8e0cfb9032e3d9a8c2d61103da07ac182822526ba5e4a8b7c47b127e00ec4cb42b7852e5c44a5585890f961f24386893f0f5e0ba415b5087927e26744f7481989e613bc60c44f9903213e2820c023005209227c5c07b00ee1262626c33906a9299614e81e6934f31b440d491d816602c4010807323b520de1e1920e8e5714cc41b872a91ff059c7f7401180224f6455048bf83ce0bec1b7454fa6b614b2008c91d2822052c0dd91a114ca22fc9ec816b1a7e07240088c9b18d2269c6544011923a06eca08816b12d60ba469f81c927b2052c26391a1117e1b2c0088b71104621cc40d893f2caa27d464940118a9e4f6400888ff18ad2dc63528f8a923b4684532854f117e4f645ac8b7116c613a448e8b4494cb1b942a795b5234253ec45f93d914ca0a6ca08816b22ed29965ac8b4516c629945b6454fa342153a424c8492559308e1209184980b0ff453649e185de1b2c378464d8c120ff4326454f917e4f642a78aec8cfb19f48ed454fa7b22b5c4f0854f0d6a4594301916d098e3c4ca7d93d915ee1ac45d2c1cd13812bde5368a6589d2525a4f0d3d915ed19f611082230e0d153e9ec854f18ae4f6445f854f19262784654454f8a9e19f49ec88bf19360ef4311824118d2133cb2b881d2c32213233ec54f117e4f6433e8a650d960a54358853b0c4609045d28c9718ca1c5c1de84cb0822595c3c54ba58c1e1b2c17785952c1e23fc1fe8873039220d4b64921494cb2e945cb8bb70822121c26496c08cfb0904b9d8289283a05b48c2454f917e4f6433e854f192607349ec88bf192631344fa88390fe25824611454fa7b2153c6548c5713c3121c602454f8a9e131c358867d039a18444f089c188220ef41b589f5210e270441c851f14431fc41eb49e1a7b22b5a4e0c36b257e27d233ed3d914e24f6433e8a20923b121c96b467da7b229943658295117e4f6452f871714961044243867c8a9f4f6448e8a6513824f64538814b27b25cec53688bf14be153c525491da7b2247457b49c1a2da1cdc343940e92775b3c615491d927624740a581cd27b2269c56b493bae7622fc9ec8c97193616544cb893f10e6583c5d2491d854e520c0f593d916120734b9d88bf27b2247464b9061099e319248ed3d90b2a265c49f887305ce2a8245fd3d9123a0a9c0ad91c109ba45bc962975d2b7e019c0328063117e219c4e089d313c224ec2e68309039a16541779040923b4f640ad91c1282224729acc62b07fa180c24d8891106a1d5432450dd89aa43729abc07926b14d267cb83cf1c014d064488835267b4c9c4864b5f94120cb45934b4196822d7c3598c52867b2a2c19e8a76a677186c31b865ca65f0394b57532d80d20a748ed532981c6554a991c0b72a914c8601680c123a90f2630488350792211298ec6c509ce1cea415c4f11055234619588d0a62313749a445d78bb6175cba051ef82b647ba981c5410d6e1a7296fc62f09ce4c82969c62f09ce5bda968c4e70c5e1cfc3a0881f27f14b0644c93ed25ad4ae610d932c980f1884af548138432204a601c1412b192e2e1a88743844a01a22efc6d10c5e207c27387150992104425385db0bbe1d0c603888c8c5f139c449873f09ce224c31787408b531b6c2d486b70e0d18be31986d109ce224ca168b8b0c5e2e225c5c893110a139c26693f4909f0ea4ae5462f9126139c3a0862f1126139c319884f171918beb9d85cf8b9e2e2c31784e7112650b4a7d8c02a5432cac516899717e1300e5c986d1077e1d0a5c5c62f09ce224c9ff923b1811173e26384e7112622145c5923b0e7e1d0433485cf0e4a2e325c5c4e71126213a317c4e711264ffc4428b8b2476213ca16862e9717300c2e794948c5f2e345c494fb1715154e3179428855714ec15a82ab2ca6154a949c5e70e954a2e21c86f101fe0ba41675281811a02a27bdd61d04820a6c9e5862103c63dea379c6a329ae)))) (q (q (ReplayFast.packedGroup 6 0x215642a967e9887170c1d691d32a35282e3188a0a980b105c9708a5097bb0354afd450989d2132c1de850897a3182441a87ef07ae32543214bb38286036c20f4b178a8218843004af7846e0cb4a6c41d5808e48da02ac8e90efa1dcc3c981d703aa01546804ae3825a04c40998ee894b300bca964a418aba5734a274a3f81ae0ebc2014a2d837a15dc1d9855d238e55fc0db4a1d828a126249dc7132e4920e60c18cfc900701dcbb247cd86fa217c40291e88e6b04342168181031239ba394c8352959191e2958fd48b9f033c03e449b9fee432429590c488a31574a5b4427904a14c2205c58929590f2e14a86d12de90efe27481512dae4f4a111c04b044601f201dc7350075094686d96d521c100ee12891a115c60efc128849b0076109c8c286b522ca180c2f791a129f63c4c35881cd0796102ca41922503d61a3c8ba81cd20ae0dac56543cb839a0ca411b94ab08a21f2c36c86db127e1e848b189f504be0f2c56b91591889102e35a91650c0645b426391a1145a2f441b589f507fa20e43f087f1100621541eb83d91766176c5ee86dd22ea496c86d43bf9e2627c4128c40b0022140478994fb0816004412891850b9d0946323803b0d6a45942f7840b244a1a3c78984272342520c0f58011077a1c5c24d91850c0645b426394fb039a1ca496083bf15a218bc1fe942d0fe20f74827889104a20f82394c40b09ce0042323c40b002246148d092d31599102e8d0840b1556191c8c2849b29561f3440f840b0e521ad48b285e722da131c8d08a1d12762b5a50ec3bd259213840a884aa88171ca4323849b230a1ad48b286030a76287414b94ab08161f2436186d918da2b5a50ecaa50c8e126c0e686b10d6a4594301916d098e2702394c6470936109c8c286b522ca180c8b684c7234253ec7898729147e2874516c4c7145a2f5251fc6470e5246148d092d317a5287627383fd285a10348b788908e53461424d86b522ca180c8d094fb2956499c44a87cd103e0a5c96984e72f4250b49b78c510dba102a323d1850c8e139c78994fb0b9f46844f983bd0d6a4594301916d098e1ca436885cf109a129c5228a3f248e0ff436e8891081a20d423d933c8b9f207c2e74729943a286431592c10d864b52323cf13234227cc32394fb15ee292a323cf13234227cc35a91650bce1b6496484e125823c4c4f7449b884e3c4c4f4842714fe00ec21391850d6a45942f791a129f6126c00892250d1e2a143158a7b0d6a140496092d50da22c5a24dc427230a1ad48b286030bce45b426391a129f63c4c24d8b3f16ba4b4c60286d925921384960449b884e461435a91650bce468424d8b2916464b4ca4b8b3109c24b2224dc3bd0e2e109c8c291a1046e126c31592d309ce2cf4a1683e11121126e11b84270d6a45942f3916d098e46843238b63167a4b24208849b162d191e35a842722ca179c3234711a2e22ce2323ca8b14f64b2427094968937138448a42b783da52dc182870c81231abc8bf96668077126c0a591850d6a45b4263803b09ce18bc40f92448077024421394fb002200ec3238b6c807700ec21386b522ca17a42f3871b056d191e008849b012200ec21386b522ca17a42f391a11e261c6c0a582b716c62b5c5989667103a1ca431f449b8122109c53f440da31650b20e0c1c103d5024604884270d6a46848b68f1302ce13d420681ed060a0dba228c29708170ca4205440d881a43ac35a916d081a00ec0b591a12d963c4c0b694fb20c60abc15a8f0b1bea3c6ca2993b71e61103632380918076052c21386b522ca17a42f3871b0022024415bc6d9259203e42878161264a472a048c011230a468456b871101220ca411b94ab0f9624fc14b96731732324a048cbf718be2fba01dc09109c2114478986b522da05b48c291a1081a126c01d8a4118860adc5e884e1230a1ad48b2860322da53ec00893d90a22118436e83fd268250b201dc6b51e2645b40b6845101221384206849b234253ec01d8c1d14b232345d2d60906d649a201dc6b522da059ca7d840124b205b4228809109c2103424d91a10c8e3c4c008803b065227c201dcbc317ce00ec98f449ba342109c789830503da1ad48b285e729f6282458a8b4f16a62cec1fe836b09362e9436c9611080245d41a392a3213d126e1fe860309364d6431588911a725962499c2372ed51036048840d0c8f1ce4289440da9f61ad4200916d02ce024427091a1084e3c4c228830503da0c1c0b6814b230a459430185e7098e004468786d92c224b7438292e9068e143c2c480df1be616cc8a88475081a12a440e8821127e20d49338dd90c8e421c4f946478802383c3238e91046e52ac499831905322c42323d2a30c8d24ce11b83190cf224ca707ca9b26e64a8411b83189bb317746ec8a9b26e60c649504dd98c5a18a455f4d0f8a260242602cd0f194e5a144e047119e2646844f986b522ca180c8b684c729f62b5c6028a5f06d6599c1de8710947f105c2088a3e9a1f1abc3598b62917f388c45f825304b2385a45fcd0f1c1d024635a916d02ce53ec35a840122ca179c96491a1084e3c4c228830503da0c1c8c285ef0bd245b438d8b4d117e01348f184f92702401c36e936b1bb20d1c0b684730a1a549406f869b0122071c82951e3a9f610042e39022917f1ad48b285e725921ad48b285e90e3611441838b4d08e2) (q (ReplayFast.packedGroup 6 0x8fc0e386010d0e09ac383917b1cf214341c883fd236a429c46c9084a8a750eca1c942f1e8255ec66c543ba85e3d0428784b502fd50de8ba9014a85f3d040b2816720e341c4687542986921c1aa13cff71ec20b747f45421ab0a3392a0ec4770282591424c815d07721c1a3bfc6ab0efd25de4bb96faa5433e947b986411f2d49a632090fa9cf339e49504f7f85c20b7485c4e6b9f123dac16c8f749caf0bfc03447358e6a395c0c192689caf39ac0c08e569d4b395c75282dd1d2d3d068ca9367016218f4204941c9d633ac47a08e6b03423f22758cf7f1d62395a7bfc19b032a3dfaa0ec3fd260d504e7109307277619047d281951db5503e38380ef05814a161d8837709321adc94253f9943a00ec1dc8f5789be3d5a983cecd1faa06547cb479f8f3e3f6a97ed17b1c42060494d93810c823e92928d2511f6e3d840cb9006a5db02cc7404e3d9c3238f43208e30a4a349447e8818b1e9549460c29306a36b46d4781449f876a4d5c24f51b59e6a1904793514183063aea7abc7b91cd344bc856864122811f163e28e69030606047294e81a5da3a0473a81891e953a060c181811cc11cd67ab8e81032a3eba2bdd46b225d10b697e87350af610b2758c1971d6145ee8da8fee9eb7038c9284e859eb606847425001a0023d5c0cb8fae9cbf45ec72f53f5811602a267ed227097633f29f8c4b509bd46c62c39603038a46c2532c2cf14ca0b2a07ec6990d2e03f29b8d183059d3d7e7af902103323ed2984c06700c6126267ec159097233f434e4e558082395297ec7351e89352e79f8d4b1e71475eb118ed69f7f4c343ab93092cdd3ce679c818d03023efa859c1470611411e11685cea07b04bc8eb4f4f8bd217ec13b426384c609ac3004f0f8bd217ec13a4f058bda4dc276fc5e72e613b7676f8edc871f0eac1c7426d8c0a1a8ca6b92fc84cb09b41324ef594de0cac51748d982522362774cef51dd23c3c15990469deb3ba415882af1de9288e195832f14453ba681e8f05056a42ca74ac045008600fc74a4df1805e00cc0168df09cab011472a4edd9e9e3b740928ee8a14b42947a081851efd42960c581811f913f7628581609f433b5c1e34ded805e00c40168dec9daf008cb314e5f9dae063472f4f3f9e7e06040c38fa09e7f3d240c68fdc9af706647ab4d4b8c823cfa660cd0b04de33046b78d7b276e352a7b7d0a5031a3dba954c3ab25514f9e03d8308a7bb11542c3534facba414c9a74de19bc2092275ec18903223e5207ec0fd1d793ea60cb8fa89e7f4f740c081871f29392e0208e4a9cd339a40c48f3ea7bb3f4c0c68f409cf3031473c52a1a54239e279ccf39030e3dc29edc181031606347e64edf82523b7a9e8ce570c82397a970cf5725c23a02950c0c925414f2e0148388a78f575c01547a784260acc3d353c185621e9a58cc56d1631392e021803f1c954ef6025821f00f94e069c08fc09edb3db47de81a11e714eee7518fc1032a3dca7b6c19b032a3db29c0cfef03023dca66cccd91d76401c0c48f888b8f4e042e353b1825604b486453a9818602dc7664dc5805e37128a8c21b22a1337e5718cdea6df4054766818f21e13fae0108de1804a0582672cce519b23782312c2690c49031e0638fea9e9f04ac09481211e9d4d667188d1f1d994d061e780a101023b022e7c0470b9d4cf619d8aa0a247448c89983992231448e1d1839522454c960d884089c0b089411582ca9bcf429c1e890ac858f0b1c0544ddd9bce381406180bd1bb9381670280b71d01379e05f80c70172379a976cfb71d1606547b052e18346404a8bacecd03123e5a76fc12f02463b7a7f5c0b91d993a868ba8ef09cf33fac73c8ea0a2df0ebc8b752df8a52429a96acea31fde06247b9516f81ae45ba960c8510c8509f610b812b04f94a8e7ba8fc3032a3aa294dcfd525364052835c359028a41aa8cfc71d0c72575c8cf47a7825651fc17c427d8f4e09f2950c0bb1d014a6e0c08f96a4d306247a0525ba5d205da91bc25513e5395601f8e54a3d309549d851e3803e02a28e3c0e30225461612b8a58a2ff3e940c48edaa2f706440c48fa09dc706440c48ee29bff06246ff51759dca0624722516f858e57626e3c0451b8d45661c8879ca2a30e94aa642cd8ef20b3288bc469023d444609b909f929e045a848c6210d6e45ea843c13b093d263e222898ea0e30514ac6506b836201f25c5c2fb1715419e2749436a0af1c7438f851085870574161869ca0a7099cb2e4e77808600fc73b503ba076414c10c820b20e1414e81d9067041e424281dc20d0436085c8354f59a0e6082c8494f31837a474278fc2b1056a40ea78dc2b106613c2e30084bb19093a76a33836c88c7118c3494e8d8276482a716c21b2d5538ae109959a9c47099cafb4507881e1b3c2834e178822445a707c2a3139d37d620892de8de30ff458042f385e60b9409386f09bc33cf47d581891ccd3396672819b030a065c7244ce599ca060c0c08e50907333a441c8181030e3972674cde1107233a26f0ce631e6e068c7d94d7f9afe3a746f082591d19376609587669a7305c48b64d0f9a1e34e471c83cd1c5534e61e783d12221343e8838e3107aa44ba67ec36723050f9e42b83e707c63b1264acdeb07ca38b2646ce4507ca3c7a636c213042e40da62fcf590eab1d5469c43bf89920efa622c5d72de9) (ReplayFast.packedGroup 6 0x145418153eba3ca0cfc53b832f13d9479619f8ab2a24b1a849f5501d8d8a526c37746a38d461bba808cdcf1b96149c6a2451b8a364042807d1e52c1120ae26a848710551476807965a86071474a4c430186060c0280bc6850d1a1c12808d011294214842919124a023405c80e851f2021228e2e087048a37146c45154a1a25a14ac89a5499a03e44e4290913e897f145425f511da1e6149c803500fa23a406c29290149147529c45190188a3b5264a50451b8a32147428d900ea94f149c2949126a947035c94054a1a046149c89d54998a32147480d548f9d0e06847ae548ba9463192a44c00d03c23192a3fc5ed0bea198a438c4d910e151f61f98c30a8f30cfc5574cc99a160f541e68cc8989313542658c48988b139c2648411188951ce31b96309fb33e74b518fd8a8e33e447d2856d1ed551b689091430ada422a9e3cfeb1dae03cc9e34f8387720ed43304eb59f06062c0c48eb49f073e0c0c78e5aa8cf0504b755463876a572aa2fc3b9076a19926d7cd0b073e0e4c6d754538d8a1a9c97182ef2a2150ee35386a5168522e625a88b8a85f142cb00428ba4ce56ca142c285051601f2a0ed18119b1504e87c90070a4643c29fcc4e909e63072395c61309b20fcc39548178992205a180c30100f949be208926f2d9d4fbe8b889f2a69f0b6c7865269acbe49a480a851d226149a628d85292045492630392488e9f1b843a74ead9d5a49a47ce81891da54a4e30395bd1a19489e0ce8e7c9edb06940d38e609e973db47a58197033639827a5ce7503423d2a7b6cebb1f1206547e84e4d9eda393290ec35b07260e028f6c1511be92eee5dd8e7b9cf6373a8bfd2cb1f4f318c8bf4f419e2e3b9c0cb8ee49e233c448bd4c639e82318a788c18d254135ee87a8f9f032e3f6a6a5d0f51f3e068476a449f9a96127c79f8f111f4e19046bd4e7ba44e1ee2727ce4f1cf53c269b18f0899bf04a466f4df5899237d2715c12b1c55189632b8624903313d440c4091899e024219bc33b066d471e303967e97c7082c5f14e9f8242471a520c2291481074610481d08b7b251490e41df8b7a077a0eec1e303b900e61da8038840318c41004bad8d4a2eb2681c4e91a05204e064881292ab18a44aa4e658dc647b2726ce9f1c9a065c73252859fd23dac0c48e9aa4d306340c88e5aa21f49a487851038f72373a833c4cd1595408635b85bd0e0d3fb633f96e69c6f3ccc71b90ce9f6b16f4a5a4fafa0ce13c42738aba9c6f0acc8314e2fa262518c8574e299c5244b471b83cf221d38a67d78e29079a38ba7d7c3d107aa440a7d3d0211fda19048094f119f4e3ed43208fae9e134a3c102829d00d13bde1128e8e980f3c4478482af1ded077e0ef8c068f6300bc3d85205a40a1922305c6050c1627ca747ca6503d932be6578fb71ec206648114caf995e06040c38fa283e307c423b4ce9ab06343a39bd16d0e6e19fc949485782d220e20f8c1f110ae56146748e8f02d205bc9424e8f83e233a442b95851d1e460494cc17102d620e2747cce903e24ecc36c88571d1e0d1c0bd80ed28393a3e1a593b299d307c4964871d10ae17c4674816f02820d646db95a1021533f60b48e8099d307c496485f10db2215c38e8ce902e20d646db870124f533a642b814119d233f4076810b1b6f0bfc1ac4cfd82f633a642b816303e24b242fa84c11b6d250e67e8fd490af4d9c6748e8f128605b442b81f1250b460441c4e8f9d1e11da7a0c191031a3982747c1f12592179c5a485f5266233a4a1c93b31286215c31e8e8f01160d0c1a391d71e820ee437e92992cd24d3a7a0c1f12592179c5a485f50db21c1c34284bd0f722272747c42d09821ee2744c16d1d01250e74483b5128651b4af04e8983e233a44a18857266218f4a3894391d1d250e674863d1d1233a4a1c8f4110af07c442b834b276611da42bc1f12662215cac18ce9287218f40b294712825215e67481f1259218f474481650bea05cc26093f887cf0f9c4a188569d130ed4a354ce999d211da72fce5f1d1145fe7b0902303463a2a7afc3b528dd3cfe79f8f5e9eaf030406190a68ea31d443a74f4da1a2190486247518ea21a3c9f74f3984260834818426584ca41f2674c1f1276633a4abb8f39249e18f4200834b07fa50da79cc63d080233a496e8f392aee3d061ac87031d1d3ce679c83b914393ce60f89581007633a496485f527661b641a487070d0a059c25e8f5699d305dc0f892c90bea33a434284c527660d2c6dbd58127f133f6766819d226133a60bb81f127661b6450e83b9285120e66748839195f3d2c0c68fde893f3ce47a641f19e8207c40b48f4103e20504657863d093e12741d8816b1a1d32be0f88f4101da0504085815d0db205ac38e917f195e36dc287930919f945fe0f88f410e3a1b64076941d2ed239541604c2198423ffa0f8c1f108ed3efe8bf90249d1f45ec8bf92d50c8250da73cd2dd19b1262e0c48e8e91b302e405f8dea84cb0b747c841f1ab3a18f413283b90e063e2c8ca8a1d03e209947a0871d0c7a0ee424c898b143a39e438188d90e92143c1ac84bb04c539e67a08e79096a143a73cc265077228740bf4e55897258f246cc70306a50996a298749232a3e2c984943b28723d04045803b285e1b64abd871d27e24a149fa824b0a1e12e425d8155244e3efc1c78265040639541b38ef30056))) (q (ReplayFast.packedGroup 6 0x440a007d011001e35124a3cd0b0a82330c6a791e91b250e3603380610805003e2a0868b0d061c142a1952b128e4b9431e865b1976003c0b68cf31a1600cc2fd85e90a8e09d49358d7d060e549c6b58d4924be010c6d5838d1b5209fa007d52b02ee003c32d90d4801f035c2fd82ff1a260c1418385e904e20b1c033800f080132f665d8d31018232f2acdc4690239556668583690bd2151c11393b8931b0bfcb3649759a1615044ba836b131936e602389769b5336a46854cf399e65562666cd0b1b720f3c66655779a160da4a9995771b3d56663b0879706d9565611480689a9308441058d48ab1b121c552558b88ee5262ac1c3a52bd954a6b8996a113e53d462f885e91ea154962f885e92a4a197a9e6c06700ca4f32a92d7090cc54c9e31b94769d333e6c76881a121e50956713905104aa427274bd0f10a5643ca73bc6a1264d00fe021803f1cee3a5c2958e98a7bf19449ef4e6b9cd60b6c89454d1824a04bc7b054318c6e54920a4c1491d85500e30c94312a521992817c21b041a084c81753e7851e17dc2f78ec30b6e19741d7972e8d731ae45ec4f5188b23d428dec71f23793d66a018f58a10f53440c781851ce93fe606c82909f533b7c1378f0523f207a27c1ca9d09022a4a7bbc3a124693d467c1908683173ddc0c58fa91ea1191e3238fd69eff41ec7bf8f889f8b43a4872852521c13cee03c93e68317062c0c28f3a9eef3fe47bb81811f8955fe3938976a8ef1994a3b86629b530e4c1ce8da8aaef2b5c19f8aa4aadb18dc289556983c22cfaab3d20b08e5515ea2b8beea1ff43fc895555d84221eaaaabc20f1b8d5556109821b20c93c7601780331e3944a61709072a21727dc6a68b64a20b236488a8e08a1ff190489e50e789e2139c9a34205840a476a4cdc5ef133541567d790e68c9751fcba8979a840b192c102502788e6303c34d90549cab084410b820b204d303e33f868508e5116e22d8c0e96ab2c9c5aa4ae395c64414894839f21fd15e672a85790549337e8d6820495c70e848854a0f99be2b8caaa4a019402281450781e113fd55567f99551825604bc776510b87360e8c8855105873a0e94882554f892a124c03e554d9426139c504554787f2285aaa1c22903c954fe2ba863aaa7b2b5454f81e1156554ee5578ad12793078454d4aef8b22165457751f787fa4f2259dc1470931097e0e6861104bd21568fb85d310a9109e90b8426964f2cec59381e116294c9e2c8976f240e471a94bc6d9264d269e4d39296aa73100428e49e18d4e2782a9ac3b9212949c630c9270aa5b3b0c1a855258c32198aa8ec6a12edd5296aea870ca8af515c64d5193983e07845c2426d8b2a09b223fc47f2949322629d9192973732245cd8c3e8603057418046ed8d421bb2180c3010e11546e77c8db6aa2f04e4a434b6f963a00345b746b98d72319a995d32b1865544e0068b80aa231adc382521b8776182490d4d3786c634daa86c59105cd54163478708a9ef16544cb406b8c1201aa100c37d040124ee356893aa9e30504954467d838a19f2a76c5ed0bea1972a6cc15d059e51863478706a12b1a14346870698c3318484a510fa21e42727aecf5d28c2401279bd4d51f56069479b54a1ac765e426d2c0811b494d4e0179353130d500e106821720d948dea0190c4a22b236405b8e8a9bb3085c05d8dd89cab0eb4ab682229117445426145838b06121c44540fb81f63952852ce8f057e07b2800cf0f058609ba2c1c58318cd37be017802d1bdd3e0611381e49bc3135426c8c3f0902528204bc0971bc12f3e5eb8481179d346e852900099af346c0cd8cd69d6725ac76b93709cdb39b491b8f81032a3aca91bc19703363962822d23720893976a768eb7032e3972323c6471f6d500e71890a71e4e43847c28fd4a46f171ca6c50458b8e406a7e5d4f11fad387e1148e8e98c3318482292371c3d16de2dc85b700f906fe0df9688810f020c0438dea9e87500c7ef4e6d9cda3f2c0d08f42a9eb196432995c2a807500c85754f1a15243948648e351f0a3caaa76c19b1d6d500e71d8f3321d63e148674fcd84ae1dbc2b84f85930e500c2b84f5da8c23d7275bceb71f9a06547c248c989b22322a72cedf2b0e522aa6fc3b30445379606080bb1bc93b86093812d1dc12196a6f818510c9537e7e6818f1ce15186a3093db1e8e064c79e54db8dfe1be434e46618bde17dc33054d9a046147c80a54d7825a0402a6ac199033e3d4aa68cfb71d16066c80354cf968611f45a554cd8ca65332a30c18503023e12801c0d504c64a02721d5170801381e7718e429bff09046cd4de99c0e37fc6f44eb59d6e3e140c49004853f0a7c1674e859d6a3a1480151398e1a1c2435b94b486ef0ddc1ba807b2acd425e0db8ef6a093099c77b4e0d843651826f1ce0d2092378c84b511fa2723e7c222911e9ebb3ecc0cb8f5ca99b196414494a2a9170a2430e885d04ea56e411f81e8a6b701cc2015033a9162c026b3cd67285922ce03a88b29c2b1ab43558b44960b51e45824e0d9c1a385412c90329c1b095c1298e0ca67b4cf49ad54cba71e0cf619e8b1ea993136426a8c6aa2a304cc8a854c781ae4fd2a5fd4bf090e11f456f54bf95a6120456454bd8d561aa43568b3ca9774704a3754b9875e0ea41b354a7865a0cbc59154a189aa319a518ca311971526e1448358a933) (q (ReplayFast.packedGroup 6 0x196c67d8d4d2d524af46d781ff001e17c40b682d128722d94a6081852cb9023e07e82750cb626c434580fd0be20d1c3a68275031e196c95e8daf03fe023cb5c8176811f17c432d85410a8e4de40b682c929822ec406588b1011e351213ac0fd04ea05c4917834d1b860d2c67d8d4d0d320b3ca658d9e84eb03f4166827502ea05ac14094352e02253c14380b11e310a0607e82cd04ea05d4140896884eb0a0467d96a904e915c600f965c85a3364c6a18d851ab233d46938cbb131a084c9a942cd81fa0a041a38d9f1b7e1a2c2f8874d05a217a432e922f07fa51e2164cdd7001e342c1b486990a82150cb8982d310e25512140c00f2e0a54aa13ac00f0be217a41664273aab614e20c7c0dd076a455a07ec0fd02e203f40078d0b06d217ec2f4854702ea09d40c78b6b00f60ee49dc8272831f0d6407e817502d6063ca9592bd1b5232f42fd85e904ea342c01985411b7636041648cc11aca251c31884010c7a0a0491a87a5026226a469185711995111eb8496bc859317ec2f482711a160da42a08d4881fb111c007868b0be21a5c34c86910bd21a0c07e816702e60b247a88f2928c6198a2a2c12b26a50b262fd85e902e609d400785410a86170c139809f8d3215042a3809f03d503f61ac82c9088e003c2a295591e1e02940b692d901f915162f485fb04e214e40b694392afd0b26223800f0a82150c1dc82c906b1061600f89772ade045a047ccf31a1600cc1b48cbb0ec206143bc8cef1a42366404744478be217a422385e9001e17c42a085430b86198cb3a83b726b5063e00785430a82170ca9285f10bd25af4331418599ae06140c78cd4888f197c01cc00f1a160da4a99803913ed0b3632e910a8073003c2a08543189e00e204fd559059d00e600785410a863162007c039001e0184419809e801f111c2f48b49001e33242238ccc801f111c01c80470092003c0b292530f720b32223c00f007205c434c8541088e0b3c4338d4d118914be1968644888f003c0b98447013e34741a685e9007201942fd85410a8e09d40f38538888f17a43419165013e17ec34c800f02ce48942a280390a5e05cc0b88d0b06d224241678cfb2ab6353448c889f065a362a04fc0390bd2027c5a480a2859b3494688819519b9028e6b0804d009225d44648a02813f00e434586830e0a511c31e8709009a36a4024809f00ca003c68585f10bf61a642a085e90a8e059c0b8817322ca4894051865b04ea079c16983490e9a0b441668d911ade353c6768d07042210cc52642cd80ca151c2a081e70092027c02393eb1c9a354c6908cc504223f32051c00f0bd21a0c01c868b0e0a511c38485f1069a198a01cc00f059a1a2c3418447028a00e4051800f088e051416680db0d1617a434191650e0e32b420440a3801e0b3406d80a3076a1432166c2cd001e111c34586830a8a23bc3838909869a003a2a2c00f02e615142f885e90cc605c42a381730bf609d42a08699059e07ac6a6816723ee48da2a2c5fb0bd209d438195590a71111e34586830e12028e05182cd8bd22d2473d40a38d16003c2f88171245e0d243a69576801f028c2a08547088e1a64007806926f217ec6558d9b2e01003e166800f003259140519435088e0b346a6890901461a2c34184470e0e196c1f98dbe859b028c3458683088e1c1c00783b9195615141668bba8a8b1a641678069028249e2166c0a3286a1a2c34184470e0e196c2f49165001e150c2a38545141a12540a084df20ea25941664a0d81461a2c34184470e0e003c1dc8ec31955111e17f86830bd245942238a0d2c6a39ea506c447001e1c0c4d8cdbb02ea25a67a78538888f0bfc22348b9806a0d1c66c4447888e028c45c8ffa8a73342c2a08d951bae333c9db8d5a888f22e42f48683001e4594051822b028e111c1da80dd16760b1c29c44479172028c2f48683001e459438185f10cba2f7429c9309088d22e6051800f0e0617c4a608f5f001e17c40518703298250d46df91f710e3365467b82b51ab514e626f8447117205da051c00f0d1617c42f48683014634a432f87071b7614e41da946b04e514e629c85fb0bd2028c34586831a521c1c6dd827122ca21c49298dcf19d652446c78d2c90e336ec0b482728a73028c34586831a521c1c6dd817504e5028e694800f0d161a0c38380a3076a17a42f8865f0bf651ac29c463184a6095c65f44478a8e151426f896502ed028e2f4868322ca17c43318d29088e028c4388dce814734a434586830e0e17a42fd80a30a7309d4aac82728147003c34586831a521c1c0a384470be217a433191650d2e1a642a185470a8a14e424989b109be2594abe838b08b22be407e97210146382a29cc00f1a521a2c3418707261248bc29c82ff1a2514e622385f10bd2198c34191650bf61a6429c85410a8609c4169896918a2309463c8c9f194a2fc45ae89f327c6103c31886d30e260a5c5064d29a4e6003a675c5291b7d330e9b38fa69363342c2a0897f06d626c24c6c129025e33aa166c1ff1a1635146df8d5b19ee34a46c38213059a55c2139c5fb0bd209cc68583690a8254a24b4cd0b12d2356a0ffc1ff1abd003eb61800f027e26346988cc302f5352669696b51b1e27ca698c00f2a5605d409f868b0d061c146a48d31083e03ac06889769a9301246dc4d31883e034478c4cc3801e17a40ba92531692) (ReplayFast.packedGroup 6 0x1d2449491a1126213742b897ab0c462d940bb826304ce262c03c935723e2445c9858aad1d223ba459685e116422ca498f8b2296bf16442c58bf2931747c408b4571a72e200c92f8571022d24c6bba8ffa92530d0c559491fa72e0a24147891f1565249e91981789247047c2b8c57102ed247e31b871d0c362944bae8b6502ed24161fe8b2a91430d2c1a1834723022282459ce81051218e4998871d1fd6025ca50966f0b4e195c3608a5691432acc55891a11556228414494ff13da4a7453b81cd05de3f8c4c58f62914346845558ab1155e16542148fbf05de08b44598a772f560a4227bc34311a65924032834706962d7c69489290db200ec49b832b065a2414450815d2742526c383847b125a59dc0f885eb124625141b486ab123e13dc4934929ac9234a449580470092019403389311a5a24dc8d085c9125216347df4d2d926224ac023804900ce0cb4450949b125a46342c88fbe9a5334a447b81e111b534a601d88fb2c920cac19688eb118a226c36a93a1293623cc0f888db128a1da44704b5f80920d2c0238c208eff58042708a8d13da0a5436a832f0efe2a925a4d275285122264448b4894bb29745af832f065628a252ecbed14ba0ca45ab4d27a5ce5a9a692c977023d348e338822902de09ba690c1f127413476304967e9a2f0a24b1983592726522a689d1a127d227ca298c47d099214c2688c14b1be9342e43682e69a134e5c7404d03899a340a213c41109ce109a423c17b02f250e49cb842c877f08dc14b8329077d202e29d8595108d14c640f875d101654c429881812495341e24984952a59243e0888f9b121e48cc08c901b1fae060c7684cdd853a337267dd28f265933661a68cd895f718b49144aef95de28ac57c859515f52bbe5798aef15e133de0ae86dd05fe4e6c38384950b8133d60c18ed88bd3493c1ac4447831a38ba1becf5d0bd2111a051c37d014533ce120926302da5ca2678cba3193207845f64cefa83a0d524a4c61d129116de30c85b70cb933b60b58e8099d7529c512832b140933760ec806899af464c5e14cd5952a4e1c5744ccf89f613fc60b4ccdaa7a2c1a665d201075256ec93696e4999318b44844cc58d964fda00ac1510d560a5c195872d002a21ec2f1971c99831a543844cbfa94a0d6265ec81b0db252ba65dc11128e132b6b38922499575bcc42842018da60802652d2331f4d327e079925f25ce46ca642d5e71f4d31e68bf8cae98b30d1c8af400f801e46f2327c00f0c9d314600793de989f003ca58445b801e116a617c00f2a2d30960079002981f003c7214c05801e42925eec00f29b52eee00794f48587003c1614bb1801e5332131c00f04c52e4e00794a296d7003c84b4b65801e4f1a5a6c00f281d2d26007948694d7003c8cf4a57801e3c2a516c00f145929460079280941b003c93d4695801e1a520dbc00f036d280e0078cf091bf003c46f49f7801e2d324e0c00f190911b6007846c9363003caeb498f801e570a4acc00f12b10236007808c81f3003c07c42bf801e0afa160c00f0581263600795a092ef003ca4248f9801e23e24bac00f29190256007809481df003c0774969801e472a4a4c00f2385180600786008d3b003c34e49478c565d1c61749218c0e2432180c6dd0601246627f89bc92132a8c5618a8f03c22ada464d423279e302a458d1df285922be1ad8380913f1a843558c68911719a4bb748758bde17dc32e48718dbe18e48d8486580464bb23d2c5d7064d1cc697b8a508423082c108902a8d3348cc66c469786822a52140c50105011a4628092488d174bfca1146839c0e3902339cb9329122f5232dc65b1d0606440c68e588cb73e6480c464580da5dba318c2190f5517ee8c08e80888f3d742238f3727b63cf22f8d2072cfd17a60c98f368bb317642f4819f0326069c73145e98bb221947d9819b1d0d17662ec85e9244e3eaa2f4c1870322399a2ecc8652009175e34395048b670ce48434205a3a208122a3c4ed255d150e0a58e5c8a83222c9084539890e437227bc4c924dd03f626480fc892f5e044904447830e5352179c09d22290b4614c8874813f124c04f42cd89de125a164c1332aa10aae350943a837f09840df428189a647fc9238669077a19cc52b84a6844308842d9427d8d960bca13ac6b1055509ce01688ae830b0614b7a41ff856209f20c2c5d90bad03f635789c0813302647d040a389ee301204fcc0f26d500ce109932e801f003c04f806700c6128401985e90d061cc404f80330145027e0198bba811f03047e640398a9a26ba019c00f006625240198d61001e4f34026804b0092150c6e58d172e42263c6d8403394d61a643418697011e1a2c019816b013d00ce2f4868322ca00cc047868b0d2e1a643418167013d00ce07e808f007206140ff81851a1600cc6a28cf71bae333c65d8129073e25a4a1a9701054e092ca248d092a4e35aa0ffccfb12d103f601c808f03fe1a0c39980fc83ff06142a0854726f20b220c2c00f2e0a196c6a040fd8d321a0c34b808f0d1605b404fd57d09bd00e604785f10bd203f40c2865f0592027c78780d7081200e20c2c00f0a82150c22385c281fb374c6df85231a89023e07e8275011e05c40b9834d19f63d3c32d8538811f03f413a808f030a05d40b5865b12d250d44a792b11e31061604780fd19f65aa413a865b04e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x60c7e3426d85120a3c146954f197e09b22aad181068e08d400984f7069618f420c84950926559477c946f184250dc1969546847308d40098347069608e499885552c022a6c8c0841903e25c3c2accc9f1f4d155611c9331069646042aa8559208a156c370970d0ad34d5c665455b8696125c7d3455988ee460411c834b0ab115568c08239046a004c1a3834b0672155423b8559ae1e155eab28fa68aab0c0c82284c712f2567454d828914ea0a5c356832b0a5e5c544fc4239846a004c1a3834b0a1608e454d81f10832106c53a832b1f06439220dd1810a160d2c24b850b03e23a0425a953888334e84386897924b20b0e1958a7484db27ac1969258847308d400984f7068e09ec19c8289051e0a3411c8561015a184c4f58237065a29d4a5589d70f96135c3d09039172108e614491810a1608d4009834b13d63e0c19690e526ce308211ac23504725d7454f4239846a2a7c8d087330cfe2a5454b8cb3152108d611a803b153d08d61a3834b046a2a7c8d08a96846b2a742a48a9b0b2a231c465823515263e0c0f886c921ca44f480d90c904da57cc09781ad055e084c8ac42358b2a152454784f3125e142c54a94ef1521004e1a18013151902b62b086d904690236384870d0d3e3bba009c343069602b40098239011a47048c0946f13da0b0c1978a76858749648708fff0a4643ac3938c20811b023401d89288473004c056808d09ee0d1c1a1834b05060a1c01d86d90472553c384870d12f21a7c35b858905862fe45958bd517e2135c24d9259055e293a161c58912f209ec28e84c715662984551423980762abc5528aa7059a20143ad87951565004e056808d00761b6427b834706860d2c0ae93a10e0e0ee42c4822d00260a1ca8d954f028207c41658bf917c22f540e481e3059a2fc4a9b8808802702341a386d902ba1c1c9d083b9015a200c823822d052257542c4871d12ea1cdc1a1834b04f608e400985a9155a00ec5598aaf154a1aac31484d7241108e69d0803b232a33b411c427da66218e49ee4239ae2e3a443dc90c121020b747c940ad811a1b6427b834705120a3c1468561015a08d60ae93a114ca1c1c0a085c0815b0a2427b808d0ac24a741a1834b068e02b48d3828d051e00ec11c827d272e08d213ec28f011a13dc1a3870d0b821b64384834b1aa202341a38343069613dc0568aad051200ec13b942f14ee2acc3bf8aa884ef48cc49142398076553c9b3823594ee08d44f6832f156508d66b48aab039a27b2056c28d051e18dc2d691e710b256b4bc883ab2a9e4f2a046c34706860d2c2b8808d051202b45568239046a1b7c31b858726624604391970d08d222ca11cc6df2662460438e9791038600a4010802504725c347ee8e8108d2569c1e38c508473009499886df0c6e0a2408f850f0bf6003c25a86570cb214747fd94f12b4d08d636f86370e3a59bc2c389b90b5e0e248208c50815b0d0c55880ad0ae20d0c5518aa703b7120435092ea815b023414485710e260d0c1a5871d06725c34a61918109c2119455886a1119e27b45518aa90c2a0f0426689bd0e4a53cc441888110f619ec20d84192d0e1edc411923f047208d413e9423015a052c3bb8e8102064e5c2348c8d1e4e2ec40bb408d868602340ed8aac847f3fa4845818703223eec2f48e9a83b709ec5518ab1155e01bc552408d86960d0c1a39331230202343ab966f2f22009488b823f075251ba046c34b06860d1c2b881db0c724cc48c0808d2382200caea827705865e440e18025022e3a040078fea85871b7c31c93310b0e566c9548429250a509ca1b82dd0a563e6a13bd5f30dbe18e499887230aaa189413b85872b36155a13bc6df26621c74bc881c5004a1a7408b8e8109723faa046c22d06960d0c8c08287011a188432a967b1be6580c0128117047f3a44a1b408d86960d0c1a381db0dbe18e499891810e3a0b0c11f8579075a57cc13b855904c602348e283632db20f1a2acd3310aae4e5cacf91168aaf30842149285286e0b747b382af120909de1d6871d04c206dc2ad91c514ae11a47488734847f0d2c16186df0c724cc48c083430e3a580c2c38025047e4a3c30082770ab201e408b8e8919fa155a2acd28f047e09dc38e8601004a008401483430696592c2ac84b3078d15662ab939702d21f1439a83cd0859155eb8d84bb02f10b0e1db946e83b71b7c31c91810e3a057439b966f0b0e0eb4af981db059623e40349397053a155c31082c28aaf076c034829d05964e5c38e86df11f21cdcb3786390b0e0eb4af9822d02ba460493e95d50586155c214928505ba4d247c742c38ad20d7448f41db8e6e59bc36f86390b0e0eb4af9822d2302078c0ed855924fa1b7c31c93310e3a22840ae86df0e3a0b0c07793972c3e247e5358e80914305740bb89b129d2295a39bc21f19f515c61a185710cfe1cdc3998ab28e6f0d0c2b886df155a1d1c1a3834b0e6e2acc8d085c3114228ac5af8bf091433cfc2f48e5e8e6f15c4370867f0686047440193e9156515c61a1857123422aca2b8c3430ae24cc4556874b0bea179c1a584f71142247c13d8ab30e6e4f5c8b284c70d0a24c492f811d098a262c23d8ab10daa2cb455186d50a7a01bc2798b2b17d24dcc4d34b2d97a62f549488bbe9317332c8224931827617869ab90448ae30d2c1a1834709ee228448f93970e3a) (ReplayFast.packedGroup 6 0xb26106821b2aaa548c846427da7524d649d4934084ef0ac41068dc484db55942e342638a56431a11cc5230a4242fa11ac1a9286e14acb6e41498546054c931413986d21f92086c4db0e5d02b630994bd0e59026609c89f6812f01247404091877219c403e408d9d360b747304013812e024404691810076004c27b8347069602640569601021a106c7278a8916060ca40f889fb0926125477c410d8e1a25e482240ad81221b64046834706961c743a4850b015a4e5c444841b023e047435b870d004e009403c8077071252849d6828904ed02b60468091068e0d2c056870d12f2178428e40ad811a142c04c8097012200ec11a80130e3213dc0f88a8915c22b5458186d7059a103c2b0880519c62bd204cc08d2302024436c84f7068e0d2c38e815d2742155404c970f10721d2405684b7106d026638e80910db24e840ae8555068e02348c084f706963e9c3a4850b097602b204bc0910db202348c0834b0e3a025c0a4815d27421554131809102924e84046809701320d2c27b9181068e5c3c086874901590526048808d0696460411c814884c712d47d34239a85e5b64b87850b0c7215620a4c091012e0d2c04680990e3a05243a484b50bf64e5c13b826302ed05261a58091230208d40098347266258048d38401021a48cc727832b23ee3a9475e92e0821b20e434984c4813317d425992c8812f0d2c048808d2302025c04c84bb09b20d2c4234099869602440469181012e1d24b8b84f700260d1c38e8099021a106c2168eab015a15e40aa82632c8d02b68ca8f8b0db21c740ae8707077212640a082cb036e02b4401410d8e1a25e428e4099869602440469181068608d400983470c025c5c04c85fb0d26130a04cc0972e2e03ec91986d90e3a02640ae85790512195204cc70701f21a744bc9437013214a4a1340998e6e204204bd717259217d465284c0811b004c19c834709ee08d40488097013200ec36c829904f62bac3dc8acb15ce1aac3ca852f110227c4403828705060b3456c954f157618b40464099807609ec0a884e90f7202640868ad511922c0c4fd8411103a206c1438283122a20d440385d50bba4db4570954f158a1c341fc86bc821b00ec274809902a21b6414c9369065604343b486ab2d5a1b5c36a881f0ae2221439b93a10f2a2b7413e8af8821b29ec4f7841915a1025e01d8289051e0a34b0080ad09c2025c0a882990f7202644f493bf13f5026611b8da7122a104456a409785120a3c14680ad0ac200ec57587b913e252f49c140918686004c11c810d013208d404b847b01324684484814903c233540488af282932b2c5698acd0d964a4415d960b104227bc9338336813305443144097821a157c370823909ee0d1c1a1834b0292469c04b87490c6e15a48224097a342025c323897901322bbc7f0409981ba1c74399840317620ea40bb93971181025e48491a123021c7476b809906ea0e141368401181e0a2404b426da3421c7401f851d093605ac0b682c916d63bcc6ee933b15c640bc1368aef23aa0fe4792877d1dd2254c08243858b860a2404b8c508293468437093310c720f1c9c8858712f211a41c2851d0c8e57cc0b58148878f1c74bc881c3005200847f58647078e303a086c10d06863332225c81f05750b9617286e90895157e1a58347021a08e428791810abe2bac5838cc3199e41144bc91728abf11dc82284010aaf5d5c9214239869608e4285855708ee5d7426e95388aaf08d408682390a160d0c23b8b9b0b06243a20dd3672aca5c3a11cd18104720d2c200841b2e1e155c822441b9f4e4d9c8224239851e0d2c63c970d05120d2c9cb8276821b043411c855f2e2e16a424b834b230218f420d8fa68abf0d2c1a382390b524604086863d0abe125c7d385e1896a17ea2afc15d083a142c2368fa70abe1782300d6ef0c02142c87545a9821a08e4009823505320d1c1a1834b04f60ce42d484c70c8a343443d918f062217741fe92928c8b131c303863d04f60cac3228883106a47dc66486488b5318f42d4877f0cab0cac8c0840123ee50da2d4d7170caa17ec0a585e90b511956b8b811f023a007c03880af0c01043611c834b0e8a1dfc1a58343002608d411c86550e8a202419c84c7272e043414c806d0a5e4f543da87c5198a2c04144970d04ed2026195832d0f8b2804144956916011dfe9cb9717124d1d1632a8013069646043a28c210eaf0cac5424745851215e4610465586960d1c8c0815d0e3a19543a486370e8a3e9c2aa85e1929e178408b465586960d1c11c91810e6e08d400996d9092e195414484770c020cb45298f9b250a0b74214465596020784b6c8c83187a11dc4874239868608e4314ccd51595189600f811e8c033ffcb1485a99f8e48cc610457986560cb44f4426daa762c0211cc01302a20d0c274823904da1a84a9d92ab121115c654292ab14f109b6580860728562b4a11cc28900260ce427484cd1b4e27e41448013046a0ce427484cd1b4e07844f7423580260ce411a823904da15c41448a95099a13a46d389ea8ae32a6c54a8a9d0d424aac547455592ee47aa20cd3a1050e0a0caa781f084db1b6411c823500260d1c1a5826d08322a6c2879242883307c420c426d847208d400984f7068e0d2c8c0826d1536181c20c8555092a124c77c8571065a286c50b8919143115c67578fff0ab7)) (q (ReplayFast.packedGroup 6 0x7c20e9c29b1cad03a62c4847b1b91025eb1994c1076e5d440d88d1680ab3abc04b8e8b00aa05940748ea9009204a61a48f4a80ab025c7458deb00aa05c476a812907aa3b0202ace4502520124730804b1d3637ac0e980971d1603a47548055054e082c12b834d010501560248e6100963a6c0e98e9300aa219a105c04d1d8a3b041c980491cc204846f580e911d21ddc3be87810fc61dcc3ef881504fa5604768844508661244457883f06d9074e12c926080ab3b040248e610242038c04b8e8b01d23aa40268ec500360194033854900aa3a4c0f2812308663b44aba87032121048e74e8102812f012c74d801b00ca025c0918e9303ca219c0e98deb2c6a39140948ec10446083c1058edb01060f3c4bc8ecc844701347628ec10726012473080e91d52018c033947b08663b4419b9091094107b60b58ed483a7025c0918e9300ca006c0f2804b1d36012473082670106082c06281d303da39120e9c0491cc206a40268ec502523b041c98a4d1d0210d40b68ed4825300740338370824701247308123009a3b140258e9b00c60194018820902523b040e982c51c8a4984111824b0efa45bc4718ecc858b012473081ed82d2157a0e9c04b1d36025c0248e611bd6096493096351c8904a60258e9b041200c40248e61024601347628465072604a46f588d904b21d8493083d51352391476a954b02d639d2094c12903da3912094c04b1d360124730806300c2019403382c4812f012c74d80491cc2018c030806500ce025c722812911b2031404181d31d260b16930824b058d074e00b905282530a9c0248e61012e3914474877d0fbe1dcc3bc802f024606a40748ea9009a3b140258e9b003a1194aab8edb03a63a4c1628761289e3b040948549066e0db2094c04b1d36082c04180e91d520134762801b00ca079c9bc824b1bd609f409495f50e063b42162c04d1d8a00741c9944f1d81074e15380491cc2025c72288e90efa1e4c0178123009a3b140258e9b00c601942328209036a339c0e988e323aa37ac2a48ecd0726577c7604097854e0124730812301d23aa40268ec500963a6c00e8067058a3a4c04b81ed1bd609643e3839306e23b020f6c049035233f204bc1a911b205a404b40e980960124730808d0ab2149407481ed1c8903a60248e6101d205bc0b4855f1d1503a66f5802d0ab20134762801d01d20bcc2b4839907263b6c760944f29663a4c2a4841a8ad314940258049011a3a6c1068e61024a11943ce40e98a4a15640258049011a398409281631cea03a408987890f8646fc2b445258ae214947224571854e58d22b4c19701060d2c75d455f830239d22acc0491cc20134762806300ce10fc22284991da114961588eae8837012c74d820900923984092808d08363914b1a82a72ac61e3c3de82f488370acc0f6c7851d3d04a6103812904163aa404183b701ba22e2094c3971d1604a4179802d08ca08343b0878f03da10cc76094331d260accab18549296907b623282f31d1604a401687610f2e26a48ea877d2bc61d9c6e28e93000a0a9c11480a1049629040f68ec10a920db220cc20d05ba34ea19bc4331da2051c38195f884470ad4474405584b20ad402a40cd8d8e05da041c3371fde020c11193bb25620cdc7f780cd02de38640b88de6819b0cdc7f7808304464eec06694391c31033678183371fde020c1118f731f82065c84e8349212603a484d82b126521df420c81af019a520220cc3371fde020c11193bb1ee63f040cb909d0692424c0cc90af05ba41b4958928f214e3d5c81b841928a9033678183371fde020c11193bb1ee63f040cb909d0692424c84d93290efa1dcc0668047040e3d64636821b00a601f4858824b2ac216ac70f4223866e3fbc0b28e190ab242b411183d1214d088e19b8fef044656048544223866e3fbc0b28e1901063dcc0b18f030242156485682230836428c1cb84450862203c08185250eee1df485387832bce514475181a115fe46ac178909284470cdc1118fee8837106c2acc33711fd106e19b8fef083642b419b8fef07a2429c260c0db0752100a216c2b12b2e4ca21f4c57528d10b2609897a28447020c7b980e901c610b47e04083826e497c04190931f820d242604083a72e3c0c7e080e50106429c174822307220ed41db83af21522d1c943880f087e5062111cfc105921ddc3f18083214e036c09b804900fa156485082232af210fc22e8459214642bc1bf83e92b963a8a111c559214204dc0248083214e036c03e8fc105d24e5c78180e521522d1c1ce81172832007c21f880f250e08a4111903720da1eb412580a918bd156609b926d06e10b269cb8f03130e426a041c559272e3c0c0d4882f2126426c25d8fc1130e50642af8459215211a48518397025614948568045009204dc08b8027003e4dc43be8773036205cc70c80c3010602849a983cf04960b24850455f826e12ec7e08117003e42bc0ce95891d45156625d8fc1098304dc08b801f213a06c40cd80af1d4512ee09b925e896f086c6e3442d82c63c0a20dc1651c310cde19b81a925aa4b749c0441987420e541cd90a92146428422a9316878f03cc97385e8866f0cdc0d48389a5ce0d621c2cdc5090e40f21bac3af2b950cde0798fc103063a8c00f8337215202bc068852b214d0cde393813b215e061c92f8fc085930b2422894df1e71) (q (ReplayFast.packedGroup 6 0x5cca4546ef93361bbcb3847698bee17bc06880948e930a3c28645a981de5aea00bc0170b51024600b80908e8b005c5a4473d802e341a397c01719ed16de00b85b6853f005c14f418f802e063a180c01706011cb600b93e68ddf005c5d946ed802e553a374c017204d150600b85408d9b005c75946c7802e5d9a35ec01711451ace00b8b64850b005c14246a3802e4dc2338c01720d5199e00b92748cab005c8f74635802e210a2e0c017114915be00b8cda8ac3005c6ef4555802e23ba20fc017083d14fe00b91c88a1b005c2e044f7802e199a24ec0170ac1110e00b91e0884b005c8db4419802e46ba1f7c01708490f9600b95dc84f3005c13c43d3802e453a1c6c01712c90dce00b91488487005c1214325802e4402132c01721b1098e00b922a8473005c8164209802e3ff20fcc0171df106e600b894a80fb005c7644067802e3b0a032c017064900ae00b802a80c7005c03e4061802e143202ac01713b9013611c82632185012ea5f9465226901260d08f46808f063473e403d8c56481201cd18b0e75007630785548037004cae34019824a106200bc38d007a00e40258019002e011c02481b91e96118435e4019807200f40258339002e274c0dc8461129a006426e85091341006626389d309ea272c496897f0da24f1200bc04d0032005c00d801d008e0f9c4b0404b807a011c02481b900963e9cb5c8e80809700f40dc80470092059c98383f911ad00f646b803900c601340238055009607e4030803d069222ec36640638672082403188f70db21d342fb91cf118a23cc46b806511ba251447088db0d664aac01d88fa80cb0ce4104806311ee1b6447988d72c9223ac0238049087e07c403283ef11c2056c7a540658b12162c38286b711c9018e47988d72c9223ac03280670dca16442e580628413234c19d88cc80c70fe489940398072235a030c04700aa01340248060807300e402680470092015401e81a100c332047c8403da1e20f948774039809a011c01c84e107ce0154031804900ce255c01e89670942121c0d18f9a807b1384b0084f512e100e601e8265007218dc030896d0c360b1a030c03d04ca00e4b24806500ce082401e826500720184a39834b03f10b1e009866280c300f413280390c6e49c4031806100ce0194163801d06e6006c0f3804b007a099401c9649009a006468784c707a6446482d9107088636f44dd89af0c364f5c26e856f12f6042c48989991e4e0ab44d3444386d622ac00994fc87a7011c02a804d07ca32541e790fc8073279c4b894fb0071099601e890304ca18dc93886d907a6488c46943d38c6e018c030801d00ca019c27b96330cc6500c16388e5119a226c68786a9098e4e0a025c04700aa0134025907d07ca4212132c03d1206019403396490413004c99341f9808e01349828055009250dc0c483e51f2100f6338833903f200e44b3895727fe2234910973b09ba21344ad40398c364f5c8d0886700ce00741b9801900c6042c0238055009a012c01e8049007202f41f28c8d1f2241f487e90590242038c1cd82090ece10cc250911a8073099400e806706e6219c883803920b50996023805500c6013403280670c6a0f4c184849d0d9a110c8954039809a446402380550096019403385c922661ba401c41f98ce2011c02a83390096012446b923b1122223c41186550a7e1b1c0fc826507ca3e5c84282dd126d0996026804b0092099449b41f98d8a24fc0238055009a012c024806500ce1a8c37785890b921bb431a83d308860f941d0907d04ca083444b81f888870134025804922323e5c842844508851bbe026804b0092448cbc688e7135e4ae40fc8f97210a0b7449541f9808e0154026804b007a012405e83e51f2241f4132812503f11a8e420804700aa0194033856b0b921a8c47246e987ca15b484246a38b1a218c1f291328a7f0ce491d888d0eb6223c4118891127e18cc0238055009a012c366853f13b626dc6d986a313865e3431a85892c660d1c90f88b704a6020a351c06500ce15ac2e4922c8a7f1b1429f86a10dd2407229fc04d009626ec351853f0b125e344e3465591f651d447586710caa23da363c67111ed195619c923b111a1d6c36386548dd3162491646558d421ce444d8655275d1b1e19c923b111e208c36385892a151b3686283e521791b1e35086cd008e015402486ef282a1cf41f288bb1f2d19c619c804d0096011c42c867107ce448484586e912be15b4448946d127e16d44ae899d12ad19c639c86c729f619c44c246c7809a216419c86e911261d74446875b0e72195439c87230d8e4ce428a801d00ce22f41b8847b0d025e1c4ae46e9a4aa48ec4af46c789be06e235ec019002e312a338c9e709c2013442c89c724aa22443f7801d00ce0dc434089bb2c1225b232ac4c70371191619f979c8c53184c9c294948c0318b452145fb89ca4a522f0c17b2f1e05fa2e3d6ef21d516ae73f8191031a394a2bacaa70aea2aa202fc05f179d16a60ae91830d3915d627192a48ae336d44e4456989b24ad4441887b110a1fdc8a6875d2685157e277917c8ab327fc1968b1c8aab10441de9312894f139c40e88911a6a129a292d0091d7e06247c6441b82a20aec3e78932866f3fdc7e18187219d0bce46a933c858b3e1c0ca8eb884fb3a5c8034223a00e45047e8420f8aaa117c9b3420b8a16) (ReplayFast.packedGroup 6 0x4421c8339084d10e607f87330d0e1a148d0973b0c36081401d93d926ba0c848af91f302a6055c0b3816b0bfe5be4015835306ce144caa09112884f20ac24386c529fe4ffc448888f127e1ffc4118b710f8a40a460d4233840a03fc10a91a129fe025c01d8a8714b6323c5d28c1e842b1ccc34f868723425cec26380110076140415492d3109a0ce440d832122be2bcc3ff816706aa493c119926508ca0852154c6c5090e385c21382e903520d4c19c92d281ff0814008871500762c0427a86c50d4a121c3948411188a385c264921705260ba43fd843901fe0aa41678a848e53081401d8b0127b21eb2102c03b15a22b4c04b89ef00221ccc34391a129fe5cec56584e7012e4f64102833926ba0c840f5816d0a2638ec875825920c5081600886c50e661a1c8d094ff0c360ef426584e725a218bc55e8a7b159a224440f814b039a24fc9639483244a5eb451b8ac9040a17dc2c49391159d1aee00886970d751b8e123815706451aee48b8891127e59f45654551922e224449f91a1162a2e74353860529ee1654a4e8a1b2d7e1542145d743067e0a2a359c4e909e62f0a33fc41d2e5a005a31fcbeb17922f5c8b88bf28a6318fc3248aa7090219fc2988ab30d424a9c551453188fe15d2276cab50c7e192455386c90cfe36b42768aaf0c7e15d4a7f92bb156513b631f867f0c922a9c364924709da2a944498531155115d631f857515521acc559975d258a2a9435d8aae8d6718fc53b8649154e120435988811046278454645758c9218fc25186e30aea2aca371c649154e138c31f91a1154a4c3c55544ed8c922a9c276863f090230ec21e888d15561d6c96292b7156511fe31f8649154e1b24a7f9189155e2a9423f8aaa8cff192455385051545192633f8aaf0c922acc31f8aa523421aeeb638aaa8cff13f455a864915665c3430d8aa915462a948b286bb0cfd13f6551863f0d8a1b8c55484fd15491b8e37186492eba2aca371caa3155e18ac31f8d15112220d44308aab0dc62aa432492c515651b8e3248ab30c7e20d4430878115551ad62798c388c9318fc3248aaf256e13641fe888310f625548a68aad0dc62a8c68a8ab50c7213cc03546b3a5f22a92324c6490d662aa2324c6492e1a2ad2359c63f2b1a1fac55146498c7e4aec31f8d15154518fe5528ab100762acc31f8aaf093a2ad435584d71aee2a3231fcab1093a2ad446a849d068a00ec559849d156a2a8c27a923b111a1d6c87c85150dba13dc869916115551276551864915522a94b67881f110a127431f8aae893b19245548aa5093a19fe8b88aaa8c9319fc557849d15562a8c3248aa522a62a9a33fc649154e2a8c552803b19462aca324caa3285e2abc552850b08025c3c26a83f909e644b426e816b15663c8c35592a7086618a231fc79500762aca27bc73d092612543818061209a13da311c40f0a7a1b4c3e6435f8c7e20044d642438046007c052824285af1a5423a426da72e05da04bd7ab03f64f640fd9775012e09049f497070a2618f4343922508023ebcb158167204609b463141fb83f60b5c1af8ad70c461aec988803b28ad188e0fd82d70c4607ec16b8ad7012e1924b638bf68c93025c16b81fb15ae0784b638baa86bf0b5c0fd8ad706be0b5c0fd862380762c221afc61f012d0b5ebba8f1305ae2b4c04b8f1305ae2a9431191a1159a16541fe84dd159618f438d840102a244cc7ea85c302ce4b7431c90150d6645d216bc0970c460d7c16b461f87fa19221afc3fd2d8e13741af81e10c3e192627488488c3f46845ce435f86be57fc5f3435fa9de46845e242d789ba3c4c57482d71e260d7a2f2c53b06d628842f240ef81de03e40bb43df87fa2134a4b923f0c3e2fca1afcaf322e22b0a138d14b0c5d07ee01d81fb0e5209c45f58bd7012e1324273862b077a525c253878117e509c639481fb0a12025c1258acb067e3c1c448883509ea26944d1862b07fa1354a56899f081a1eac8bc41fb8c46025c39484dd262219fc34286b50d761f94315871509ea07ec5eb84d517920f7c8cc878283f713d41fe8605150e18ac31e833f0e82359c448888d0b12162c49f883522ce192413d81fb0986052c961823304e207244fa8ad283f717d4200835f28ba07ec16a858118b51f96315824b17e626cc4da8c53067e13d43a08891112620d43ae84d507fa52b44cf852d0a661eae1d28219091206b43d5472990224c4435d87290fca2022394c0970b2a1ca427a974690231f945658811012e1654315931d0e531ca444848118fca2b2c04b862b263a1f945658891102220264048bd29023025c3158780901300345c847e5812e1f7e27a8538806b08bc01a404d809a3fcc7f8851f1fe90616a6083b72c65025e0c280970e720a249f4973b13561a1c6798344812f06143ef97ab234218dc04b47df935600441a247c7890e13a496b47c590562cca3e1cc31090e5b123c1c2330bba178c3a09657112106160c2878300762c040c287c327b25ddc9e48be88f8700ec5808487030a2a6ca4487ad2e0e5164819945316551eb664b882b1839061601d8b0115a206149e4848709d24b5c5f882d78d764fa20c2cad10992104401d801116021b1470b84e715361a940c2829305ae3444931478981de042a3c2c4c707a51e0ebbb8aca8f03132c1de83fd17a11dfe50c800d148d1dde144835106aa)))) (q (q (ReplayFast.packedGroup 6 0x426c05a8d971f8a2ec4bb6404f9e2a013c02b8dd91d5e0224ac4436da1ca03141ea8e2502de03140b990e91e2a10c425b8fc71e2a03941ba90b702660db486f8045072e1d9c10b82130262426c82790db20921524091436d896e3f1c07280c501a60dd485b8133026e50e41b684650ece081c10d8df321d90f561ba90b721ca04cc062813707aa437c234836d2b4a561401380e11e2a50fc87083e5079e436c2a681310ecd0f9698b96ec87ab12dc7e3802d06ea42dc8728133008a0e5c1f289e323aa1d8c3b8877d0fba552412583d5272e3c54b7695712d22413c153943306ee548c24390ed0a9241e42b685a087ab0dd485b90e502660e5c016804507ca47543be84b71f8e031409b94411e2a56140b8843f07a90f961ba90b7018a04dc10b821b0262426c876849106e643821ead0e921ca0e5c022809d005a42dc09989e307aa4ff43b88fc521b65c54aa480db07ca098c1148c5e89a3081c10d8063076e43b21bac0c50692435c1ba8eaf096e066c7e344b789760312248c3cf21b50dd60629589003e4b9a062c0c524660314ac28fff1f8e060cb8c8eae826342dc1098130818b3ffc233843f08b211a486f9397092212dc0628e248263154482740c5a1ca0e5c0228fff026249642688fff21ca496485b8f150262020c062821726420dd4af3877d2dda51047e344d1a16e3c5401790e512f20374876971504361d8c9fe87dd2dda5b54bb685490c7a169225bc45921ca3ffc293943921d23abc0b6855a892312449748fc6892331f49cb925a88cf02fc05c8c751c490db61d084d101e750fc87040c59d5e3ffc85b8083030630842e38fc701e655ac872802d08ca085c7ff812f018a497c88b807900e2437c1cb827f2bc24962093c127088a436c8768399005a010425b909b09220db423387db0fae1f8c90e856b0ada164c83c85f100b9124602090ed21b6111409384b7213611ec1cc802d0b1a1f8c40684912e2a16643ac80bf069a3ffa2c6c4b721360e64016921d0ad615b42c6858f20f24ff42f8d607016e3aba25bc399005a030410c87610eb24ff43cb87e306da163490e43e5835e0dca0e8d0b70f26389401680db1b2e020c0608217096e47548768393072e436c872814507ca537c1149079209e317c0e893a50a920a9c6aa895128ce300c36e8a0c8aa342dc6cb820d042e086c83c909b145a43b22a6c045262e437a2a5d5cb1d5d0eae1d584551439140e0b38fc689a30e5c1ce90df06ba436a257c22528790dbe17d836f00d1126609e8062837308940dc4483876a2872220c219018a293221ec963093110ee06b8062886f0ed424c43ed977610021f5ceb707b70f6c0ce81991ca10f6e73381a31e790dee36e815d05fe1cf438443618c560d8201cc6090a061b3c01e920d112220d44908219077618b43fb83ed01760fac1bd80450fde0f6c446875b09b200e48b088f5090656621e5c8831122222c92342d78c1217c497c42ad883a0b5ca704275823a3a02003c04104260acc52c88e928961df40038d8c849b38046f581891c1108ce65492fb1971072e38b9034815b1c5c1e08afa810b2b5c21e823308220ef42678097010a0904056969b06d6207412687ef2cae23d430e8cb6815b08cc35884cf08220dac1e5843d010a072c21b843b0482025c30783bd0e2e11042ca86e704ea02b449f965713ea1874156893d196d110621e8097186e30d421e808504661044267824d2cce052c931868f0d0e1ac41b583cb03964fb421b40ad8d62152429d88830f1602b414a8bbc8397090404b84cf06d6183c1de84110b121ac429d871710021fec3ff893f0fde595c91f888113ea50042f3861d2cce072404e814b04de498ca4182930d1e1dac8e885810396162c36a8bb683974be46584085887a025c0428bff24ee08cc20884cf087a025c0428bff049a21341b586b10a9210ec21b84410fda1fbc3f08883039627d2220c4cf06d6183c1de851f07ad09361b586b10a92207440d881f127e1ffc44289f50876072e15a80ac810b110443d87fb0fd20f2c268854d0466072c2a58031052e10f412586b10a920ef42578ad70822133ca0089ad049a10dc1eb80c3056a0e942a887611352552405080852ce5154604b89e4895b039c07284ac89a3110441889f515ad12be269832b0159110691f96d115ad10f656b8233087245c451e4439839a03f630780fc802b134400a442789f612ba1e5cad7082208cc35883bd099e226463b851f0881093620884cf06d626b4096843684671c445a242158c5a202a102c62b077a132c3c084a681ff025c01d801101fe0854302853b040a2b2c315871509960ff41de84a7108a1fbc41a83dd133e52b41268595148d08561028acb01fe004431584cb07fa0ef42538bd11599081607f8011042a468410284870466468407f80110d2e1aec2a89453169d08ce24386a50d8a18ac38a84110992140498e8c45087a223c33c89931501081610a91a1002203fc315803b27b258645438b41040a104426483cb1539081600880ff0c5600ec9ec9619040a1cec448893f042a2a1c8d08c8f0076025c5cc8a5a840b00ec10a801101fe1b445d080110076468410242158076004410a961b046637d40a59410846700ec574821580221f7c07f420589ce1324208862b150e2d041e59497174d03fe9ec8faf040a08cc07f82152342) (ReplayFast.packedGroup 6 0x25aa128c009271e2c7a10ec32f13d507460048a9e838742e415790508247014c004834d0696048c15380270e6e0bcc06c90b91f1241ec092820d05ea1ef43bc93291e2e058c0588f4a8247014c1a5812302c606e68c08f4a82470024013834d0696048a0a1c5591619048e5bf812321723c5c1588a7481d705741a6834b26ba4cd48e7829b171601a47fc872d2d11014e029834d2221014e02984bb004e03ac09b8009069a0d2c2098143067e479450a832f1619050e8ee80339fa242e478b803301ca0ac4a409523041a41ea029c4bb004e03ac09b8009069a0d2c13d82892222014c26c8a9e80a7092c02981b9067a2c140a18bff0c0e1a2444188350c022f320dcc12300a742e487a8fd102e205cc78b8e27130e0ac4b8f877d0ee6014a0b0cf2f056243320a1c32b161504de1a580e082470cfc2ba40eb869a002407580f52342025c94e812302ce13747d78513026d00ce78b90b920a200cc7e841379fbe3ccc867803320c5048e06c809709764d548f1817c81d704dc07581710376042a07ace0501e90026004939702c603641a6834b02463d2caaf91d0824f0dcc2b7870c824739ac7bf40f5a3425eac5324009869a0d2c07a800926ba03848e88f7e81c312ec07040c3967e0784595400981ea048c1a6834b0a62049c0a1804f00121cdc88880c280130ac4095853106962a244618579035e0a240fc8a8507220024178800d03c22a2c6e2920307fe2a0c878859106e643ea004c579065a0ac40b09051042638ac3de87790f1e0024aa9416187222a14461812b251e099c83d8e27041a29641ff842a8287013c07a8123069a0d2c04b91a100763bdc1658f1f150e078453d412781ea0d341a590b881eb0d341a58127009e050c25d935501ea0c847e1830d0a61050e1a5834d024e050c0b0418795162c2c19789fc82631b6409883f482c344a47ba4143a3a2469c9ae9203242904c62aa8706825b3d9c12c8e00824f048c09382b1009d049e16c82db069a0d2c093896b26ba4e3c8e88a8b280e12ec7b54127867614c2091c123024e0d3416c8f0c82473bfc1a58f17004e048c25d8ee7061a0d2c0e183230c925062093c34b1e2d048e1a58f171dca0d349a740c381863e22070c32105464d52062c69b0d1e559c4e740c385ba41ea044c5bb0e19017608b811d084203d4501404f80ba013c013c05d004e3df40618eaf016e06540628e2480bb02d402e8fc524b2030c75780271efa0654281405d8186009c610805d0982437a02ec0c31d5e02d487280271efa017478a80e3024201041cb81a321d6049c3b3808901b6038486d80b521ca009c7be8445072e017478a80e30242203c09185992ea243b2093c3f1016a439402e8f152dda10c421983af147e43a4201825101b646849f8817681c30ebc09340c3816a030c86f80e1282e4962093c2070262050c03140e1816a43940138f7d00ba50e4ae58e25075e0edcb768126818750e4712884f21c2563c24840b58186438409680b5025a009c070412d804e3df47e3812d03023ffa096cfc7004e3df40ca94171d5d03c607c816081c34b7461040c3876a030c7e3802701c23df2061d5812bce022202ec05d01e2030c87080271efa06549588eae81e705bc6018d0e818701740b890e901860f4471240f182c63f1a070c1950a9503160b28fc6818705bc02e4089804e308202ec0271efa3ffc02e802702d643a40b48e251842579c1e890e080bb06047e3404f88ce3ffa013c0271ffe013c87596ef030e0f1c7e3402780ba009c0278088816b05940b38e2507a243a2044d0e521c2147c8754027818603847e380b5087e01748728137009e43ac0b881731e2a389409680e526aa009c07a88b521b65bb4a2080c5073a203c3be90b701120b3c078971505de0dcc4859321010503c602e90e5018604dc0b88f15025a05cc6f78e2501c23f1c06d80b5087e42dc2688033209e03c48cd8391076e0ebc87696ed0f3503c685b90e5043a08941149079010643b4b8a804301820e9494f40c381c202d402e804f272e3c547e390e521d6030c87440e180ba439402790eb02ce146487440c3829603c425284311595017609b8d97016a117422f845321be011425d8fc700ba0ed406d919b040e4d540138025003e038407a80eb002e03cc78a90db1e3a0e4c0dc90b70256030c1a5808303a255c4081904f086a087425090e920f24c0c0b981eb1c4a092c13941d181060e4c022877d23aa074405d8c748187435c0618350837312ec7e3804f21d603161a480c48187437c11585551c0a4ef40dc9521216e43b483c8d5505b22c6202ec04f21d602d422e90df21c20f8c1ca84bb008a114c22f843f026e365c8f59397004e03d478a802f01860d2c04180c901e6436c1bf87e7069242dc044812b00b903ce1d8964d26061282061c0c321d503160cf90d68187435c0cf8fc6816b04dc08d8d731f8e013c875801f2b120674757404f8e4e013a044d0b7041a085c1099079213612bc827404f9b2e0db40278e25016e030c0608eaf21c20fb484d404f86da022402790de8113031409b94392b4a3abc01380bd01e5013e04490db018a0dd485b84b706da05cc0b78fc71e2a039487290e90862013c84d8133026e048c1e6854921c241241b9904f2e2a1e9a044c0c506ea42dc25b836d02e605bc7e38f1501ca43948748431009e)) (q (ReplayFast.packedGroup 6 0xdfe34d82a305420dfc21281d929c600ec0b29439298a3ebc3dc8fd886ff05cc0ecc3d503b2308c26f41d986ca07642f094dd03b20f540d882412e5210241bf8faf2d9638a21eac15b0885076612094dd04de07644ca83e50482537413781d9132a4894611815b06ef10145fa41d986b20f540ec824129ba09bc2eb922502c6059c4b583771a1d0f961a4915e87c73cb415890ca87ab0904b948400878f05aca4c436583b236dc0ec95af02c6587216ac217041a41a20ecc2d5078e25ac12081d90d1e4e7c91242d5848207643479225078e4e7c12081d90d1e09bca6e82d5244a0f1c1bf835909765464027808307aa056c7d78f3306ca3e8a1eac04f1c3a41cc6d28ea8879b3ccc7d190cf06cb3d6c84541d984825ca4a6e826f1dbe076416a84150b860d941e6939707aa450c7d281991fc10f561e683c7273d07661e6837f03b209ba1b2c2412e523b7ca6e826f0e4216241ea84150afe0b540de815d2c3a256407c836501b10766b0e81d912b205ac0b181570472562a1eac2412e52537457743cd84825ca4a6e826f1dbe0f1c4b582d5082a170c1e6814907aa4d540278fa5010643448468f5b1e690f5613794dd1dbe0904b9483c712d60b5420a8aee879b0d641e3c26f29ba308c12095b9132a457c91283c70692056c5fa43c79eaa04fc184437f9dbe0d0c1bf438d9c823b8c71f818d0d050dfeb7f9344855b04fcb36410ba49e227204dc4d92d65019ea2b8aca802f0504146856f013600cc23b806707720024a76801b08ee49a40a08457089e144c483871f2b62056400b966c8137050403383b9051a15bc147920b006611dc04d861b272e1974623956d1fda1cca04dc14100ce00cc23b83b907620a342b7828f24160a240ba84df083a1c7c0b5814110ea53b404d82ad098a115c00b810b141a009436095f71a790dd61ba8c1d09c6304a1bac4eb09ca31ba1b9d37d06610db6927817a86a303240608e30869749743e793d2867b0544274940b234621ec91f8d02861b1b64a8842f18b0e56442c042db867e2f4a16cc77f14490b0e9ab851c856f13d48ce4273806636da08ac1150cce04546b8834900661994ac0870c822b09cc019803b009e36dc1ac81150af227ec1948a88855b108c1b34273a4fe14c208ac3070c6e00cca39977f022a035c20f40338066004c6b840eb81c648f204ac68728c100ce07580330076137c04a83450493056c1244095812a009a128c339004d092628a8442843b1c7c15641fd8d0e19f20e8c71f0cfd0076267801c838f136c31441798676106a0a1c34719b1045617f8114826f1704baf41318bfa1da2093c6372981009e0138350824709bc63041158512539207ac717188902360468ea881d70024147803301d603d42f0811502f214549198c788237054c1a24115851e0a248f1964481eb02540048353051a03ac0198407051200ec0ae80f52b0a050460180670e92049c3409095169a21d4a7694a92bde05ec2f483450a2a21e43dc8eac81eb29942da94d881d70024019949881b3055c0154095851e0c1c1a380330512002404a80d927ea02a4065801f0236339204ac30705fe101c085898d003e02bc04a40d9851e0c1c019803b001203340bb93fb18f10256a4c816b284100ce203828d05120a3c01d80090e5e1b74376803300c20c1c2df86bd202e025432c865307522e4c8c888c123ba03360bb93f102fd025636e828f051a1bb401983070d7a1a1c030978b234e16fc80b834721a60a2439782b70076002443a915f038e0254323827d24b2104c18684fc812b4ba423a847307060e34289403380120d4c147828d0dda1c34ad685bf0cae194436e87090512101c00480331f5a07f41a28095063a29440664095a32e3142019c345006601be0ad851280670a3c14686ed0e1a14342378033068a04542eb86dd244a520c2ff8247005644e41b34033851a0a3c376870d0cae101c32880952b5a16fc144800908d20e2c8cb802300523144124831d1d01009e1a98009869a009c0ae80091a7203d2004c033026e00245d184cb01b100ce09b834d0066009c0ae8131222206bc075834b2406002413d960d175e2ee40918b8d02c60b3c3478b95109601bc5da413789b20362091c34b0371036606c834d004e44441a591811a9503661a6802722220d2c0b381b8804f0364019802700120d341a5812302864d74a03952f2bee058c0b28167026e13340e841438e46050c197832b142904de58a832f1435048e06c8033004e00241a6834b02464d74a0393612a5e57dc0b1816502ce2e8c26581d0824703640138009241d03660138009012e036409b8123153d04de0d781f900660d2c9ae94072a5e04dc0a98157268a57f4015868f0d3617d4483973303870e0c23a4123858615d206cc00905122a6c1a580332406025c1a6815d02622a7c54e8a911532135c5d64033869a0364029803301ea05c40dd4053ae0e03fa019c0d92342048c94e8053004e00241a6834b038600cc0b881631af500ce10e8b0d163e0cfcba68032843b05840b38f4105620ad482141c389aa2c445bb8ad7067e070a0e8c1611c72418412c89fe8247025c06cc1230696014c06c81d122b6484c92b81670f72352a0e8c12304e60d2c9ae802700120d340e895f7043a070c4ff962f02de0594019421d84e6009c004821d04a109ce1a680eb027a) (q (ReplayFast.packedGroup 6 0x1c6c04b91a101fa53fc30d86370aae585419c80130e8e45ac3318589296e2e4c09c8487196627cc6f1934d106504e609c89f3049e2f4a09cc53113de5c440bc8b1081fb06ec06191a1012e132c1de8011003a03f430483fd0272013c30f82bb09d2207491f893f0fde20d4412923107ba0f5c2968533017e0e7424781cb0b2a2644bd6864d115255720e5c9f306522cf207ec4cb077a072c243823301fa5b6c96b41cb97aa2cfc52281cb1a0903f62518487082208cc96b80fd18ee0fd40e68a6684672d744f983bf17e1072e5ea8b3f065229120ddc0c32342025c008801d03762a6c0e58bf10f8e2f520e5c1e102f229120ddd3d70c0605740618097003a0ff4027813903761654b6382bb02a2207441088351322499c3218a190bba0b420ddd1a1049e344a09cc03b018646840088aa509d20f7a076c0ed0581030e0e58011003a00ec14581bb04661374623975d2c1a45b4b8b85ed08021a1423b851d098605941a480c307fa332409c8d0e8187030c64194f88467072c14581bb003a1b2c04b860f00222b2c59396c7090e07841778a2917d20734b0a86f3002608ca0ddc011003a53fc0dd84dd15965b1c0f08be88517072c00e828b29fe06ec26e8acb2d8e2e7a145c0970396004400e828b2eba583454d83392d8e16545bb8a192e222c42145cb7914360b4c59341cb8022072c8c481bb152e007426e83188397004400e803b05164bec0e583192e2e11dc199805f121e2f7a199c1e115990c669bb8aca8517004404b84dd23422f9c20a8b4e846716248b541cba5f62a5a07fcfcf1f9219047de401d8076007407f8b00803b18f41fe803b1602007411980970802072a127c179152d007601d805317ae46845f986af012e28bc30b836b04662fac26783bd0e4603f40e6804f150e0ccc127825929fe1f44a008b010ef61fa41fe835f247e007425694d68467014c01d823317920d2c119c4dd188e17b48b68685097a1384ada803b2eba2c0402980970c5a08cc20086f1225e0c6414584d5148d0c6626a8bd684671374ada91a100a6025c01d823317ae28bc5d28bf284675d7401d8b010c5a1374ada80970e460eec18c823315ae2e94538431989ba56d414b8719188e17b48b686850986052c25e803b2eba2c048d080972c1a142c19c85c506321f2c3e483e1100e314c54b82cd18f50d2e01d809714721374a8f804e83971c648d0860b007631240e58c1f181228e461383bd046e525c98a85e509c2586460a86272481072e01d8c492342182c0e58a5b27de291a0e5c719234208dc0e5862d0e3200ec6298acb08964c6a0e5c62d234200ec6448c8f1b7a072a07fd75d007653fc54380ff012e46841a58c1f181228e421c8c268697468404b803b29fe2a1c1a58acb191e2e9452d434b812e00ec20d834b148d106e8d0803b29fe2a1c8b8841585a627ca1a5c03b29fe2a1c1948237052e0eec624834b15962e948d08c8e81ff03fc01d91a10c7d027e04f806087ef39dc54c43c795d61394562436fa086417c3759064863f192c262431d865a013a139c273172200ec5d3882b170d09ce1398ba885a70ca4027427384e615a45c342738d562e42124c3f11aea148c28f8eec844f089c098851d0262089c0df899b05364894a7f93f120890916031853f2b29089e0df8273053604c43328227059e051cafc4227828257e20dfc22702120924113829b00d20a3c098815d037e4894965801704890926147822702620a6c3638c59068e21d49c683b9048b05ac28e42278536057416782d318b20bf40dfc72d037d079e06091848263079c0988227049108ae17e82fb00c5079e09882270a2e057439984150456473c013904d05fa107cb38800903cd08ae9588131044e145c24b829b0456489441c80db00120d24b38896b00d20edc1148498845704c4113815d0e661054115834909be5262115c131044e10544b58163078d089e098829b0686488c18f950f271a009c5c5904d0d1a17fc17e8063297218d428741e789be0c0a098c1310dc2488a098c131053648940f380db01a2106c92f82270a263e9a113c29b02620fda0f3c29b026248940f3822706dd079e20d829b0262489492f841500c60ea403784708263106c14d815d0bfe091c1208245047204c406e822b0e5a018c0f394b900d20b4c015834701da4e32098c29b0bee17bc20d8425085604c406d834900c65654b3841318482109418e8131048e5764218cd0902ed10ae1db865e884b106c0ae938d24be04c41228247047217fc212815b02a600aca5c806301b61ccc3dc84df1d0910969c6829b28b6089e0b18989044e0b3a20dc2fd021225aa20ac29b082a45dc14d8415059e051cb3044158536050420d84152cc110861179594883708ac2b7441588360a6c37b9671082a489220dc41b082a4e5220dc29b028205741048436882b058c139422b84561d0a202c50d0cc9088e2d98222856737dc1598e1087b7325c0428ca6833f0f6c0d281a7033e391a1ffce6f03463d121facb5309fe2cd21bfd60126625a6215ad35d1f510766825903f056a42d2062c0c503b20904029814902ca05cc9aa8323244a110c1a1868f0f721ba427c913e81a73b047548ed1011a391421982b1162103160ec837f028a034c120814902ca47ac9129375018a11da1bfc1d904820dfc0b2922487cb3e7484482dd2195) (ReplayFast.packedGroup 6 0x5c4079813d004e0bfc37d87010f121c7c82b84f90a6d03ce0b8816301e60194a04851189f2144429b45b38012199c04a8cac8b57133467f40f3868a05c40b78c0319d205c408a840901e514de29f913e887754d450e40d781ae0ed403043b7a3ea09bc64885372efe0edc21d405b80b612349e040478346011a2d2c9e102f50b1e31b82c68adf05042b745a18772051c03142c58dfe16a20cbc43515ce1aa43068cc681ff3ac4726864101fe0b14739819727a10b160d0819b1e9103fe7268eb10c820b1407f45258b5614922ccc71f0d290f1e87191091c6644dc9db905c802300441e3437780220dda1b0c01106c1061e0088186819b00440664595802229722c9c0112655163e0088cf08b1b004435c45878022251a2c2c0112a79160e0088a7c8b0300445cd45758022160a2b6c011299d15860088de08ab700445184559802247922abc01129910aae00882aa8137004404d455580224fc22a8c0111de9153600889de88270044209454b802220a22a1c0112f5d150600897968a7f00443dc45238022524228fc0111ec91466008870e8a2f00444ea450580222762281c011126913fe0088bae89fb00445be44f180222e8a275c01115d5137e0088afc89bb004454444d180222b82261c011179513060088c16896f004459b44af802229ba256c011186512960088bfc894300445f2449980222cba248c011193111fe0088bec88e700446394471802231aa237c01115a911a60088a9e88cf00445de445f80222ee2229c011160d11360088cb888970044562443980222c2a21ac011160510ae0088c36884b004453944238022327220fc0111639106e0088b72882b00445a543f580222d5a1f5c01114210f860088b6887bf00444fd43db802229521e1c01114750efe0088a688777004457a4389802230a21afc01116c10d2e0088ca086670044633432580222e5218cc01118a90bee0088c5c85df004461f42db80222d0a16cc01114910b4e0088bd885a3004460542a980221b02145c52120fd03060608a1e80fb01f48868541064e0f0c1e28273854600aa136c71f0f11075606881d50d79097e2ec943904da0df212ed43923023b7a127cfdb227e067476a40b7810202dc3b780a083b71e5497782cc83b335dc3c28ae882f700445438a7b02f607640f08b1d1626076c58741d982f62c940ec8505164107665438b0d02f62c940888a7b273a2014008875b165e4be453d417b802229ec54381d902f60aac3708487049e2cbc26b825f16560974270924284bb093c5908011049e2a1c1558a7b090e2cbc26b825f165607640bd825d0c1a18545948a012e1a2d5440b83f1051250c212ec011049e2a1c1558a7b090e2cbc26b825f165607640bd89bd04b9097e0088b2f0d6a2c82127c011150e29ec24382ab03c22c7426b824f16361ad4587424f950e07640bd824f04bb5c345aa424f802229ec54381e1280a2c720ecca8703b21c2c58841d980222a1c0ec8b2f161a4aec97141d980222a1c36282ab16de0cfc26b87fc82f72cc458f81e1168903ee0ec8c0681db05ec0bf80fb01d9090e0b88163098508f600884de808b0114020844c846f13bc2748c70845743cc87c8521200d06ee28581ba824f0f4c98c815b09660c92077c1150c6e58cc0938185047a526c17d822b014e21740f180ef0dbe1722077c15d0e3a490c11b850f01de158421182be847b06bc69181ca846f1874121933302ba18dc38e970d04725d449c989c101b640040bb4233ae22073430886b1046e0ca414b87cb0f9224fc3d087af22c640e412e891b057a0e7c10b87b082f31c5c0bc4215982a30045e081e1170508163158cab0c85028e36980a283f7099c93e41cb876e036c031403b807614ac2918ece83771b84b1181d082f30a6419d841712fa109c20b966a827318b453c40498a860fac0248e70824306640ce8e5a820f05040fc40f58f7a0be2061c267044a2ec493e40858db61612002c0052885014e0b391d680773b2c2908ec6803b041c0bb401180a6021400887390076007406180f50ce604840068b2328a619245e7412180222ddc284975d159503d6061801d0022014c24384d5105613d4090852d01ea0aa49a340f580a65d7407a8e908243004427a801d104a453446a93fe8187014c042860907fa007400886c5007613d49238539112220d4486859503f60b640618bd305b608f207ed35507110216029801129fe007423f800d010a2a6a07ac01d002200344158b88810b0074008847f001a1b140428539248e224441a94ad0b2a09cc061d2c5040a2b2a042c011003a439c00e8011001a1b1496280851b3a2a5a033c4c900cd025e0908812810b13c4a898bbe80cf1a9436284e701ea104470b8293242e0ba416787fb2d15004603380fd0186004400e9425010a2fec6328097258a1f0c64b409796da025c5368329046e0a5c63283db194e5a1426e8b99106220ec8c787a30f660c5c12f8b7b0579021606180fd0022025cbae91a115ae04e40428bf719260efc5b14085810a2d641698bee827327cc0428a5e81fb030c008803b29fe40cc033c0c30022007403380970186004400e83fd01fa2f6c5258c570e3208dc60686090776085207ed6c722d1019e96280670c3e03f45ed40678076030c008806681fb025c061801d0c3e292c0bc8b968187030c008801d0076))))) (q (q (q (ReplayFast.packedGroup 6 0x65c393849b2192149c86683ed1d52060cb5c8fc2832f3fdc86783370322065a0e1cf751fee10a40c0924f1f85065e9278ea881f308940fd40ad8bfe17dc2f78c2480c31b6407c80ad00c24eccb99835719de505c2f484d1096a352c26b8ac881f3002403091810be103de1ff8e8a815b018405681f12766138490180f7032e03e42c4858b061a0eec6518acc832f137c6518ace81f30fe4100885510f903de07b853100c202b49018abf01f2348453c40f98da614f422586071276103c55b40f780c21b64b9980ad032e0ff405686d9276601840f8874d0bea17dc6b8920301ee12d4193978101f103de89793572be203dc88f4197898e04da07cc5e9282e0dd2056c6d9276635c49018af9158203e4056853108c204da07cc43515ce065c2668af101461cc435b93ec815b1b646b88ac124062be49d984e115a210d4389847d081e1aac3118a0b052e16246ab8a8480c30184298865d015a0184b7086d90e9a009c1828cef009e505c06480091e963b7c0418feb0af20f7c0f28754815b03e438e86d92766116466086b700c25b843a686272406013c0e185310a7e0eec26f844b09d618142c583f9015a4b020e1c04f01f21c7436c93b308b233040ae869f00c25b8430385310a7e0cacbb78a7914fe02b443d40f98e3a1b649d9845919821adc0ae80612dc213846b8804f086a1d5c5f48bc717aa27145f84061a766018422c86d90e9a17dc6b89203193e182c3d2406180c239e4a0340618db21d342fb871d281206c49af935d004e457c07c815700c2017434d81c300550d5ea73835686eb4ac496e8d1a8127024c05742bf868227f213cc04f2176434470e93b72085088614780090be2493c057862524a1043e7fb901b22a24092079c4f509d2325a05ac0b500ba009a05ac1b101e6017423d822108ee024400181f1022a1b6405a8a1d07724c34383869f15364dcc21a8713021d02d623b80030db204540f882bf00ba13843a583750bea10ec262400388ee0afc02e800302e63e2c13c9095097e1442001c0b50012020c23b86e5057e03cc02e8483143a0e441dc83b11e3a000c86290d11f86387410c8641011d000e0418351042e0f84158812b05f21ef43e0877923aa000caa943e181063b9c8da808f1bed0e3e7098df71c023d6c70e42e19dca3e7c7ba84d727810b561ed8a270656281a15fc16702ca120c838427f89420f6c1948414845f2ab41f08329077d08861a18221045e0afca41816702b609fc29b42bf9f16476a117c34304425064079800900ba09fc11783cd016909fe1a18514845f423c7808f71213241a416a82b11b45088627083d509f1024602e81450122536204bd0f91db206847d1405dab02017423b80b5057e0514004805d01e608bc1a4870105fe0c140d8806324160ec478e8221010a5064041866505d2025c13f92a125120b845508469152621bc5484221a51e476c11091f526ba145420992bf09ea43e215fc05d03e20d24901822f001219941c7827fa8324d8c54d8af919762b7204bc5e521e243ec78b8041012d043e56e8af91582188c568405d8b420bfc004822f06920172064c16528723d2a02ec08302ba199402e82bf1b4243c487d910f041e03241d18219153623b44788f89021e09fa15fc15d05e61c849c6829b12d2116ca8c83e7151e0d04563405d82ba051438e92030e9e1b843a6805d089e505c2f382bf0ac619ca2d0c1b10b420c149ba467395de43ec7d281a11db5168637690b2845f08bc0d885a0826304c4113800913364e548e78163069225aa21ec15d0066517c6db8145087a1d12335c1af0362018a331c50b2e1e4cc464f465d85fe009a32bd1d129060d12326c40f1595192e31988ac8bc308f42f04649ac3a260c7aa8d3e8bf722c43ca44eda5f24e2456544ab89ae419a24ac4cd24421d6c5ad85fa8037143c00d851287ff3b442958ecc82433f6409083fe861f19ac9bf430180f201c424a8300815b48fc1e085fb09ca12ac33b830f0159133e69992b486cb4604a1c826e866710442748cd283b3076426383d306661364248433383b2134c267833283b3114c0ec8365150e1a2443d914d09da186a31fc3bd1821186e5748c8b158513b692b833906863c1c584436583b24cd419c8f7b04f64d2c1b284e10c3618ac276874108be2a5c44686a90eb61364bb744ed84f607649a5836509c2186c99a83391ef65424446875b08a62bccb4b933909a62ba21b2d61d06ca0314a1c816909da25aa30dc44d2d2e31a46bc8c9a89db58749748fa683b327e430d8b0908a62a743158af709da2b4c31f86ab03b118fe30d8b09153a1b44229915d15a518d61978329094918a62e4933f2dc6143a30fd49517ad186e54e861f0a622b0c2e484530c3618a456f8055150e322cb028ae88c53114c0ed8ad28c3f2a7419d8a9d0532114ca698ad28c370d0c229831d863a14c230bc5c92445184627a917883930dac9b283d903925b4a2c7c58f1595183e00480828c1b059476f460ba5d22b6c97342b5a66a56e415a45fd990a32ba2f8c699044517a611194191e95179685c94e71f111726370868f06860c840ad850f2769171e0ad823c814f029c6cd45c38066561a2e0c48713c116a68868323064217dc12382a31cc903ce0d880f2827b3f7c7d181951db103ce0798477027a1c7436c802705fe1c042d4413d88ee) (ReplayFast.packedGroup 6 0x51bc11a4031843608347d285771ed500a68c081970052015c7b5820d008600247b080311c0202fc01694d100a20164aea94bb293e3e9431e83b507523e6ca3886eb228d01667408fa71ec250dc29485551f3d01460098345001200a40188e01000208941a3806900a201647cb8f9b2baa0e947d2406980123e9c06e828f286e0f441fd84611f3d0166112805110663e5a02bd28f000100a6000928f032e00a41068009250a065c014820d043642346b68001044a033c14895e90ca2263a014c0290012065c0008225009e015c40191c10522173c06e805901d6062474094371d4214a40f6405985ba4a3c94240578012065c000828f00ae0b7494780b12509015e0148041006200240cb94d1009e03ac02b910500b206241268ea1005a005c3ce8ed101ee0e94aea8fbe80b3013c4f5832f08d1015e14780b0805300c4004819729a200041a3801f230200240008197005208349478fe880530024704802d220a015c80a80410002065c02780eb1de200a48128059072a0e6c806900b06ba513a02cc02d0f3a0a9c1e78451201500a600490151c1244140168001032e0d1c2c483a323b21e7496d82a7079e005cafb900b238200a41b84057808200041128197009e0d1c00480dd2baa0a44812821b01d63bc400b901b25b60e948ec405187220e841d1839b00c63e6c7df8f8f0282157470f4031a87200c4028816d01165764004810b0a5250da028c0091d0100c60048001068e3d8400f943919fa000407c8197009e0d1c0048ef12092038c91e821b041a40947f485a72351007e79894268003065c0278013068e002403c801f1fca0abc109806900ae01640008e0900fe3bc401880af1ec2038ca40942723a20084b2e40318012007c1a38013032e01e4034805700b2000470480d500a2013c7f282af0062351c80d810f07420e5c80a900d2ae602b432791b8815f065c004801f068e004c03c806900ae01640008e0901aa0e446a3813b00c6047c11690150746409203fc07f0012007c1a38013032e01e4034805700b20004704816928723a0203fc009003e0d1c009819700f201a402b80590002382406a80510722013c7f282af0062561409a8063045a4094087839908ba4032000cfe50426013c157825900021ef417a82f90dca0cdc185800d1466156a034c009003e0d1c03f806905960a74bc880af272e509a057c07f003e0024027834700d20b2c7f2829d2f223fa40cb8213055e02bc17a939729a102be0da87bb0f1a07ca03fc1970012007c1a3807f066e0c2c0e1407f832e002400f8fe5009e0abc26e807f009e002400f8fe504b238246a3807928723a2c05e811f202901fe004801f1fca013c12c8e09032e50e4232804f1fca084c12c8e0900fe136480f407f82da05d47db85451de1007e0cb804f020a0abc03c807f003e070c19c80130296056c05783eb142627fc50486d1105902be082807f0386065c02782af09ba0414027825b04b2007c0578197055e01fc109807900260ce40ad811b025a1a8458f8b150d8a21aa08dc0130236493c0cb812f009e0d1c0048a8705f200cc3de88030ef2045c750824d265205b4170412d809e01fc0098079030e007c0ad81810259007e0098657003d060635086cb020a013c12d833910d504b60278105032e0abc03f8a7e815f065c0278105055e01fc03c8009272e02bc00f924f02d205ac126810b04b213641f540afa72e065c02782af002600248e88657068a06cc92781690616093412c833122aa073a03fc34700d20a6c0e1401f815e0024218801f00f2597200fc1810012065c08281c500260d14185807f025a007c0578e810e4201e4004811f23d6191a0c0c197020a00240e28013068a0c2c03f812d003e02bc39080791d02047c8f5818301ed04b60278177061a4e5c12c8200815f004c1a2830b038a065c02781050012033ca1c80af00fe0c3412c8e0302ee06049cb812c838b4604004910500f2031c05c8ce1023f2ec48e0946a80031e3c4d482af04b20004050410580f2004c1a2820323023a4c1ba8009044e00cc082811f2062010c0cb812f009e4e5c77d82b1150e0714ab2905f090e016c13b41c5838a3a4a101c80304063a4c067924f015e3ee400f8181022e3d9a101c1891ece497c0e2c1831f71047e03c91d1004a070ca41924f1d26047c401811706e9047e8e881c32906493c74981c5004a087c10180331aba06240c88f6720c6047c231846b222e1a74bc182a883f718d454341d78aa22a1a082c0b9064e50e47494079832e013c00983470012092c141828903860c2c1b28465066e0d5c09780b903ae0b0c8e88657004a0f7c77d82b106e63c6c07187d10fa63d9c3bd877323d6045c08281fb20be01e426a816d0a5615ea161c04f05860ac477d83dfa72e0dd60c48f66858740c479c80b9025e0c2c125804f06621f443e987bf0ee60bd40fd818305ba3ee47b3925f2aca05b416141d7809e00c4157821306621f443df87910eca0be40e781d7274a0e443728597036615242e6979121190d5e0278e93055e0cc43e88791039e4e940d997911d350cde0278fe5055e0cc43e88791039e4e940d997911fd10c9e7f280bf1c210c3615783310fa21f4c3c88773274a028470942019c02060470141cf855e084c0e741fb9d26347c70841c380260d120cbc3471b1200247fb80130386)) (q (ReplayFast.packedGroup 6 0x14063850e813f0d0c2e4809e80ab0d0c2e48005015a033428780550185033600280ad06861b8c059850b018f056c1fe840126f63ac2061c005015a00bc1a1850f0172010c057844b09be13742348591017b0b9c43988351a3902be30386a1015e29e455f8abb0b221334392875b1a162a3a057c6a1015e4aac57240af8a7e39da056c343005e17249cc87530caa4d443a8814b0a7e02b49a880b9015e112c26f84dd09d600442c886a7284643dc2b9881a815f1a84bb7888110f6208c91f80af1cee508c57240b9950e186c22940af94f25434adb40ad88d22a3c1fb8a9c81430a84139409f80aa18a202cc15100b1023609f826c80cf121c033408b899a0cf2040c68f03f9011e0d2804680ff132c31f4079802650c2034c0132ce1016e38f853e80b3468c18a85d5234900e61f98038800f0494003405190f648fc9224043a6ba580c2d4838702a60362002c00515a10106389875b061e217a014c65d000236da002c041005210d461881c70052010421a86ab000a135c0218bb7270629b41b4836b0bd6329a021c041005200145b6830b160a0104014843509ae001414b832b13a2273435593d50a5e1fcc309810d16ce275c441814d029e177411d87ef186251f427988ad1f62461cae0835b0eda4c8a020c005086a135c35584f5067e010c54d4005800a2a6a018d5010ff206a401840058052001407980510082325a016c6dd0d6e009c3849021000200b2028c43509ae1aac1a08042800b0014014843509ae1aac5fd8b0509ea010e36893c2805300a4580806106862a6c021805700a2127202bc0610686000436c86632e2e1074285970f12de4cc423c92dd1ac6014c0b683590802037c04f4051886a2b7426b86ab059a32d440285d10eb6524a021c029160201841a193f9093a010c5738435002a2a12021c061000210d49d08db708f606a441e8ae680534f240148435090e1aac9758bc680530c2c014800515ce01066bc84348067058c00c403185d2006200ac151002a0cac14b85d50ba60c5c3e79640803300641ac402f86860182016c4930ce1008e059891d00460bc2014d61327f100960d6903c803735d41248f210a423baa00bc01f009d004e000801b002600b439c8289051e002490980251ff604dc00b85130a35009600d828f0002484c1448009047a171c0af965d005205da00dc01b002600b40008009004a23542aa941280370004004801b04bd00a69cb8ce48037004c019802d0002002446a827d005211da009c033005a0a24146828f000200241a986590ca6004cab7802f00361c7c52880cd272e0c240df88d5223a43d42aa81b8805f004c016800100120c0c115823d0caa2352016c02d00020882016c0330002571c21c889f15ae2c2424392eb158d00a622c81b8804b00241448ffb0a3a005c065836c803f294c2ba832d00bd0066000802680270004004818f06a5003e4b58344801707ec0eb400587a6056c23084428003460400080051e62065c0278013068e0024232800f004a002c1a2801f041e5594130941a80170024002800100260d1c0059397068a25ac00c94831c4605da00cc0290012004c1a2815b1f5e408a005c009009e065c0008f3108ca003c1a3812f0172060c0c8800b005a0064106928d005208fa016cfd7227600a6009806f0689002e002800b272e3caa005c00f0322060c009800b1dce3ccc29396b91e5d00966a38d6d025e02e40c18191041a34ac6ea957b1b9a006467c816b0a4e374200fc13b23d6427c00f401985620064242805a803300bc1c2400f832e00040028f311d3608340048e8b025e003c6708225009e004c1a38029272e0d147478e4512d60ac4afb8019004a47ac7684029a20a030c063401f804a57da00cc02f08ca454476d855d1d820e742198dc4801f065c0048e8b025e11940028001044a013c125828704ce44146f5928f1d3608340078ec51d1a3b449cb8e450562296402d9449091603d2007c19700024a3c74d820d04ce37ac00491050512092c745812f009e002c72282b128921ef42328a5905f20e641c986e51db65134760400ba72e00160008225032e013c1a380090052092c14382670062002c0c4800f23020014882824d1f7e4a3c10d802d00825344942808d01d63a8400c8ec5003e3b441d296b6803f05049054019805a38340fb87711a01003e670924f25050016018800b03120024014828718f2000413382890496065ca68804f00260d1c8c091051d0209349479285011a08340758ea100a2003c7688ec5041a00b40208397088a00643b2800480170024014828718f200c400082670512092c0cb94d1044a013c00983471a8e007c7049181005a44147408e8b010202843b887d90ef61e1c9948ef100864094028901b00ae044c005800f201a0e5c4f18381041a15ac8d48fe8801f54fc1308269036e003c69b40579a8e10fc97883ad07d247140db40518772041a021c041043638b4ac190150ade406a018c0091ec2000401482671c0202fc01682890496065ca68804f002646042328e61010202843b887750faa00c40de8f6b041a010a018c009000200a4134828718f246047408261002600c40078512806300240cb94d11ec2000401482671c0202fc12591811cc2020405087750faa1dc4232802d0512013c009803100871d941c881f9068a0c2c78d8ee50282) (q (ReplayFast.packedGroup 6 0x29c3a3811500aa004c00e84b50972142c0a480cd0e3a058c1a4816501a2007c03c80ad1c3e0b2c07d817a803f036cba88403015e01ec1d7801f018630141e340d1819a06142be81dc816f029c00e809f25ba0454285923302921584b6f8013022a15841a4816501063b4471a90c904ae085c05b40a7822a027c00e850b2466004c25a814906aa54646a585611d310076009809f0a160524066801d01a2030c03c80a7015e55bc06f81cb04e9007600e802681a30454154871d0e8e3494a5f818e803b027c28594e7003a04a474040758b0a114a00ed417013e50e408a80130292033438e80b100ea01ccbcc80d1037e147436f8177003a12c4160418fade23e6c7eb9417032a3b420abc34d03ed027e06696d9019a055c04f818f032620e4349811d098a55bc2f681fc8327027c0a492b12089063ea75837d0232176204fc15702be004c34681b103e5011e023809e82af05240ab8193031d065e32d801f1c9d064e0b385fd2089063e0a4815f00261a3418184bd031e5d4c0974157a4660334b6c4149819a5b6408a8476826f004c1aa4127880602b207fc06d0e4903f62558574814f4ac40fe40478326011c72881911ea5012607f81968087067c024402b80660a8c693811724664d748e686e3054600bc015804306c602e48fc8136813f08ac75a407f9c5e38840cc92a080670904185824b029201fc153961d239e5a5c14d815700022504324928f009e020c19887d10fa61dec3d4803306923d5404f9439250a3a845f188e91cc1027e12091cf0692000432496971ef60dda019c0330d9901fe02a807f01fa027c92b81270672071431380a6830301b495a40a789ea1d04446875b014e0aac95a846f1056112a053cad325f2114a04fc0fd09ea01fc12080a7016206040098149049608f429f851320aa031411290ab1da6081479683e30176432c04f81fe840b4b9c63c40fd887201b404d92b31102208c44187ef048201fc0c0809d0c262c248c38b39171e1704606409b898e0f4c04d40418d960a544f0804110d901fe116807f040a08ec07e815b07a6110c26384e10d1222143ae802f07fa14b42438ad681fb081407e802f15d903f607e814b00fe01b4102802f09a64f943458c0c81fb456c000802f029203f428980c5195d08ee0178b08840b01fc03686070c56081411d833924ae456c0a5834117421404269875e847708ec92b915b02963124ba78691174108ee00081d90105081603f82050672495c1408696840b01fc0368917111a1d6cbb784c707a613b203fc22d047601fc017842307fa567421584e50a2644c203fc22d047608fc102915b0a32052c2c38539111a488403f8aca840b08b411d853f0c5608b411d823f0d8a0ce48fd88910fde18241fe8205009e48c431586c523f6223c3db859d0b360c2c12583350fa2146430881ad081a0b24af68cc50a0508fe017844d092218ac1de84cb094e20d40ec899e847700bc98c815b24ae0f4c22186870d1e0ce426384e10476113422f860907fa1b440ec803c847708ec238846707fa121c2a789e08477245c44888350a725e7ca5683190b121644310973705f508b60178a870476106c116815b0886138429c82da845b08ec1168a8684772a1c017830b0496013c19887d30ee608ec1268249047d09363038a87005e056c1e98443098e1384a8e9125110a0ff45a2875d090e14b2124c60709b25474441887b0fde48fc8a6891716b20ff41de800107ba01fc6978082847f456c26c85c721e908ee0178235a71e2a2a116c02f08361b1431583f50a02486416d422990321454114822b914e523a114c51510323ad2113c25304ae22fc6bf81a31bf508969cb8856844346d40564175815a05d4a6341e99dbe069e1378b1703d1064e0238193034e39220ebc229124900160eb8005274d087e20e974929c1086e33d82930cea4a2a017c63d005d015e31e8056800b10f4002413182620012009c0130009084e31e95fa84070edc00240a7814e0012100c5b3000907f6163800481df03bc00241fb844e00120eac1d5000907de377800483e70c7c00241ed880a00120eec4490009075e1bd8004822b04540024185830a00120e7c4f70009071e3bb8004838b252400241c38b6e001203cc079000906fea3b8004837355b400241b7a47200120dac5c300090696a608004832f1984002418fa8fe00120c4cdff000906066cd800482eb5dfc0024169850a00120afd2430009054ea2f8004829f18f4ae9414d8c7a4c920a0c63d081104fe31e976c827718f440141378c7a260209ac667000901a60348004825f5e6c0024037806e0012096c63d0549047eb38800482371434002411390b20012087c63d03b90436b9a8004821758cc002410790960012082d503000903e6869800481ef1a0400240f599a20012079cd19000903ae203800481c718f42e540df8b72001206ec5b5000903662d8800481ab16bc00240cf8b5a0012066c6370009031e30e80048187186400240bd8b7e001205cc63d0c7502be32f8004815b1994002409f89ba2a2c53d938b14fd015630b802e80970afc4f5404385460a848d68e0e805f00142e48343005e0154021875326a2179c2fb865522be1a1c34d8c430a7e11b411e81f10095010e02a8589000a00bc1a1809f015a142c02180b9015e112c26e80bd08d102b61a186e30166) (ReplayFast.packedGroup 6 0x1be39d92550da213fa024d255155a0cfc32293ff1859010e1fe801c805750e4112400f800e006400792e9016d003e81181771fbe50e467a4007804e00041a48043001e020c027802b097654640b28163044e012476c90cf1c763e8c79990630176001a024c02b02b601547d7402b804e013c0008083001e010c1a48055088600ac024943900de094c8318fb9033a3a4a037c02b0086009c027800f06920c2c0378fdf219e3ccc71b812b01ca0dca037c04300aa110c7d7404980020122015c0430362110c02a939701623ebc09e400f80860f540079397008606c40b1817100560a6c04980658a7e0482015c027001e058ca419397008600ac01980012a86079403d8065029e01fa032c027001e058ca41802b0066079403d954303620004093400f80860f54013834900aa010c000800f02ce05cc024cfaf1e85003e013800101060d2402a800f251e010c0158033009e032425d8165079a0e3c12b954d0a460582021c05500de06c40138049251e520c01580330692000402a804f1eb2010c032817102e6003caa181e500f6100c0568083029e388471e83e11f0a3d32024c02b004e0d244c181af29060124980803300020154afc807100fa05c40b980831caa013c7e58755010e2a1c2438a04810f06340478fc3055e3ee2038c02b004e0d240d780492bf200cc000805501060764038807d80ca144a038c08302e205cc7e58755090e27ba024c071004e0d24015800100aa01f40d8804900f6081ca0b851300ca12cc132824302e6100c05691b5010638849d880e508ca3f2c0ec8351091a17e2024c089004e0d244c181af036201f4a4180010e42476c0318049244a1a1c34d82a30f124d5423a83a9074e02b49509417009e38840ca80d2809300ac0138349035e06c403183910002520c8ed903b011201f401987210bde17dc123811f0092313c11c83a7075e3a5404184751c4243fc0ec80a9272e021c2478ded1c7a1d5406040898056009c1a48983036201f401980010d1e11ac9128093023e013c04192a303b20dbc12982af13d101f6015872708ae4dd40a280270692260ca41802b00660004390867123b6054c1d883b5009e4a8404192890092489434385670f1246d47ad92a3287209e2024c5ef063608242b282a88057009c1a4800100aa1c84015948300fa1c3404a90950006124c91286dd283e17dc120930303d601241d5857f0b3e08c43384049804e00ac1a4807d012a489402a8001023e110c7d7804880fb00ac0138349036206bc03e829b2b5e10840e98419048a585c05a808880fb0284015807d036206bc013834908860154064939701c202d406285d70125038639086dd0dd21bf43c440c982fa50e429f824e818b2064a0c813c814300ac03e8443047901f6013802b008601941a4817100fa00040b98083009e56741fe8fd51c623c9c7c290c480fb009c1a4802b040101c602a851480870154289402b8976009c1a4800100aa00ac0ad8167036206bc0b18165001e010c2898faf018a0124aa19301117e27ac29183e480931c340a68e2e8057058c015802706920154007800102b6059c0b2826f0a7e03ec62f89e88057009c1a481b32a3212ec3728001037a059c0b2802b02b614fa015c0830056012470d8ea720de369485a402b9bfa00ac7bc4049842e049417b8efd085a41da021c13503da20cc386402b9cb636947b440278056002403e80430096056c0b3816302ca4d74ad78027060a0ad40f2825500e100ae1aa804300aa056c28980490026010c0239565032600ac9a2407d808601f401392e9249e050a03ec04b008600cc1aa81651c4e020c027825702b6059c038c52321e90126927804380aa1b8c038958901c2010c024807d0a25012637180712b1200240708e4d03620c8c2f7832105461a1c050938d221a456c025805502e205cc6f2804906ba37c4b1b81c104aa010c28a8cdf08aa0e0c72582111cda100c7708eb107fa3dda024c07101c21b8cac48043035e06c400483230bfe0c84151869b0d1e028402a83670192012428a83b3030a58b2064c3230bfe1b8c03883210d3602841b381b1027e0322038c3230bee17bc19082a322b61c8409b81772872339408b807114a104de1919397266e3392064c0270026055c1aa404b81920ce409b8339019205248ad938d06420a8c02a8339031e012c11a832f0316045c973813a82934b7419c814925d2009a0a4c05506720324037804681930944004833900aa0384064860f009e1b8c15a95890096095c0a44193a5d2497c09dc13b069d06464f583410849063e0768438831b0acc70e41859f6a098a04bc0971eda3aec0d18f88829337ac0d08e008253493c02340ed868211a206fd5852531036e1b584db07ad036611e853f2b3a44ba06ac4fb02a2105c364829902f2044419d86f50f6a201417240d1a9de0fe417787f505f5014606880af00a2035405794ef08dd035602884e902a20b4420884c9095248fc41283fd255901462748151099a0144a8e40d1805e163c0578acb03c22e140578acb0d4a121c26b86b4816f3e9c96e8cae815f114c57486071586246456940a78c0e133424a84e507f2493204fc0d901aa018a03cc0130159007e6fc8de9031a06446ed401d809e0154009809f003a12d42858149019a1c740538747003e006428e80ed2efa05d200fc0b7013e)))) (q (q (ReplayFast.packedGroup 6 0x5ec00a8023177e2dd424384110081008e00b802102f600a400acc09002a2f22010c0170016007400fccd71595005e005801d002e007c3508023004205ec29880298656022a011c6e100461a84005801d095600a430180b50e4900a6005810702ba13cc066801d0e3a27040fe83f1005214cc0d4823d108d00a61e088272442497429840238d42002c00e80219596121c975401f803e002c00e8ae8803f2b4c29885ab002a2a1c00dc00b002603bc2e2833313d5005e005801d0956006c56f801717d6017c0518aad0dbe143c0af40178016007400d82370a1e2b7c005801d0956005c0368a8706560a5c0af81b70d860ce402c864d2289005e0058477002d006e0058477003a006c2879465002f004c89d80ef002d006e0058477003a143ca32801b00be44ea00dc00b08ee007489d817b0656006a005c00b009d006e2ba87990116017a005c00b0036125c6908021005e007c0049417005204f4998809701063c241a48022805313bc27982148047014c0b186a3079a0564a32401f8016006c24b8021003e3e9ca1c92dd02ed007e00f801b0016125c69081f1004200bc0118839032e050c7aa40238046002c00d8d21092e0084015401f8036002c24b8d2103e20084017801f004600a4015d18101624b74958812d093d00a60cb80df0cb63ab466e83ef01f9008e005801b092e34840f88021005e18e436f9351000200ac0118197021e09ba00fc00b0036348424b81f1004200bc16782cb0d1e01c400f86390046043c0cb401f8016006c1658021251e348424b81f1098e0184021829f25ba05b4ace804725c2007c03d8001007636947b7401b8042002c0ae82a7005e1c7437080290086107402b85bd11be07440dd972d08da024cace958f02aa4b740b68293053a014c1c1816b070e337c3898df11bba00b44b7801b007e01ec974925f141e013403b820d01c62b8c3ce91d51b8a0b7c3e0877d0f2a1aac4a982f90202220437580e70ae100b6aa0820f26ea3b7402385251c960e3400f92e101c600047b7903b1cbe0e7c0f3402980160084370815d0e3a01449d082ff0602355c01489f7005a0dfca0b809102e2058c0324051805e002c02880af018a12ac359806b09561a845658bc3090e1ad2035d51d1102208c3ff86a125562efc5ba848704361044365893880c300bc028805f015e2ab443b858f01a201f2010c02100d6018401780a080d7008428787470002002c0ae871d00d611ec22c8455089e21c40398db705fe355c24981b1282e024401681d702e2058c0b790010f3e317c2914073805e02bc0288aad018a12ac43b406b805e4e8405040218016010c285820b1a425674a5f912a801701ac0218081001602140b9816d2b3a01cc28580210e6901ce035808100160214ace816d0086250a010d4e70031002e005806b0e3a50e405880b323024cdc12e807300420f140d3408180d600bc049959d00861364897406b8e7200bc05483fd011a0264a32850f03e2002c01780a5015e567404084d912aa449c441887b090248fc05c86390dbe029c0358bc0814b018496480011dbd023626c8607013207c4017809d011a03243f787f11106216c95a80ff0c861a7c94b4099801600bc38e86e1010a02740529439012618241fe84d92b3a023406487ef0fe2220c42d92b501fe190c34f85890e0e03c404c9306819313641fe8609243621fc55d40c5805e01f4057805105a653bc23f408587fa021205ccaad05760cac5a840a785760cac5a8806b1665023609c832b0a610216005959d010a0004004918126dd0216718871d04de3c14041928f210a369476680b301624cdc010807303d1002e017873901520214017800b0b2a015c046400b8c0e0214370802f018a002c05c92ab014e125434f847b10a607d438240c5805e1a8495580b994461532042c02f0e7202a40178085241e076c6754085810a09fa05ac87b247e0aec298408d8126002c0408881104633ac243800b0b4a483a042c2d5065e0cb45924081805e4adc049405b816a016a03cc0b50031016e00c803d828e10dc01e959300f100f623b805b028e0c148ca920b0e021bec01e81f100ba564c11e871f185e03140008081096a04a2040c00105fe023438f817706fa09ac25884b3184a1a7404080850171031637d8701007a08f438f8c2f028e10dc02e95930192031471740c980ba051c01e84370df61c0411e871f185e564c788405b8e021bec0a3803d086e0174ac9823d0e3e30bc02d917b2542111c062c55525f9016e8ca8212807b07c402e959307fa11dc8ca8b3b02821bec38082ff0722360c93484e100b609ec89783fd0c12155c26a803d0da20c9202dc05d24d20ff48bd8e6925be44cc26a853f00b6166450692a108820882060c6b71b9102ee20884e7099209c2054c439012702a4021809303e2567489584d108fa11ba054c09303e202a4239858309e2150c1fe959d0a1e3e54919941902323f4c8098183007502a604980a909c6139426040a98126134423483bd01524b1c40d8807059a0b4a054c33b0dae044406a817908a632f421340a180a214c204ac53f047a44ba049c09300ae01d2049c3fd01b1023e29f9244811308f4922814b108d0016ace83fd21e1000e0098db7000a04d400192f2810f4e5c774407f83520ff429a407d80a2130a03dcfe70516420a038d59d0a35) (q (ReplayFast.packedGroup 6 0x14c001801585b615b420a84b7083e18cc283400b800200240058015026201d200ac05305b612dc4158a868017000402980030042107c16d84b706be403c9d140098002002c12582a700a6002400a815b000e012ca41801929423e0407980370a3e0074448893f08de2e641dd401d80a613d415b855309fd005600080090dca014c27a80130016156400a850309fa5d0c9338233112a2a5c2a9810d09fd0056029824b054e00543e4888f2746023a00ac0530ab200544469167295614c200ac0010f6e1ebc14a80530da2156427a824b054e0adc2a98627036a005417181ef01e608bc48d834a802b000402982b70c4e06d427a85590aa64e8c36887af0fc20a54372871505da0bac00a83890d620734531899722c60af41cf842f01ce168ca8a8102802b0ca4261400980160004009824b054e020c004815b000e520c027801904a6095c7c08fb91fca38440c180cb1d25002602984f50ab2002444691672956129427e9453090e0b4a005c0150016000402989eb003e13d497183bf1122044c3fb83790c960f0a005c001002a0a9c029801d0a8213d403788910fde1fdc22588ad0016152a00ac015095e014c4f59453090e0b6200fc2a700a613d403e855311221fdc3f783c3000221a41ed802105b258244f9400b804211bcb0483ba8013014c9ff923b0959001600081308007000c000c001000a014a000c04f0012009c00380008013002c002800900c219740354001801600140048001009e36dc03b400b8016181c0028009005e057417f801f006200e401280350d5218b427992a701d2133a01cc009005e007c26c824b0c0e00143ca86ab11061fbc3fb8835246200e4031803f0c5a13cc95382d70c0202ac24484850c6100e63ca88830fde0ff426c86070e2614ec1b581c901b60f6413d85e30bb60f22018c0050062010435f805e805f0014017824b005613cc02e402f800a0152005c4d90016181c0028725110a1d741fe855f005d002e35480050d56002c012c0050012007c01d400580f200941fe800509b218ac02d8087000a214c428875b229a4ad433491fc804b0ff400284d900fe181c31580090dca0ce427a8f070c2217ec20683cb1ace223c44681ab035a0e943f788350f6e201c3ad9231133e4ad434482190cda19a4337804527fa009401c93f317010116022897280ff001400486dd010a0ce403f95091122223441a875b09b20ff4a5692b50b121a7c382847b09ea103203fc0850672001403f84f50bf62b2c0428061083a021419c8f07111a1d6c00284f50bf600241e9815b283e131c3448b10810b18ac03c8f07112220d4042808786aa09ec4cf408587fa06a403c80050c561364308405b83521842002c0ed1e0e224441a840b010a016c002870d001102160768f07112220d400284f500120214003808d083a0f4c0ad941f098e13741fe94832b3a1034a56847b0b120304b5393192c5607ac0438734811b01fc275408581da3c1c1fe88930eba13d404680850a6502360d480ed1e0e224441a862b133e09ec0028061069d001607684f5000a0d24ace83fd226202442aa808c811f130c25b97430785022e0a8808e80ff01fc140844a8113128c29f808880ff0a041e0807f009602ec237407f8a120a0416983c10502156405d407980962352006c00d13d50026ace83fd012a022c6c1912f07a602a426a84f5226200a40488093218a09440048083042e10fc27a807907fa18247838d671122224c3fb875d00fe04cc1d286eb0a2e141425680ab27f9024eace83fd011602541e98d83015213d48988091225e13541a490f1067e0b4a048c0291b82147422c9437003250e40bf82b91a1d023694d9397011a4052045c3fd2b3a022c004941702e6059c0b880831d9a38c47ea8f27009e066c7c290f106924312045c3fd2b3a022c9cb901500324ba4046cfd502ee060ca1c8ecc811702dc2aa929a810b135426c846e8103004c001830703da02b4a2281b10a39002e0058e148007002c001407d8016064203dc00b045101e6005836080ef002c0c3407380160bca038c00b2f2901b60058fae80d7002c2094065801656c2031c00b137d0186005834480bf002c60c405d80162b1a02cc00b1799015e005851280ab002c5454053801610e2028c00b167101360058a70808f002c4fe4043801628f2020c00b18fd00fe0058c2a8077002c62b403580163032018c00b188100be0058ad6805b425402e90168057002c01586ad15422b1c14a802d267a14c4468832b0fe600bc9338887256900be18883130bba1cac0c18fb0805b002c47e890113fa1ab404d8613256a4a9c1f98883110a1fbc41a875d230e4b3c299809d017e0e740d58189238e18c4300402b8d5a00ac97a93e0805715a4547402980161452011c0790e19008607b81b5002603740568a3f018603d48e985f30d6e1b7407c8707039e28341a4817702fe178425a821e803f0bfc0f1891103be0b2c2dd810900c607e49d5401d818e044c08280f5075255bc0b4401b815a00d4740401789b2321c95b4015806601d2005c0150016015408a8074802b002c08a80550016007400b8015003e307c6048bc90b56006a00fc0170016007400f8017002a00842d5802313d6078451a40238016004c0774021977e2dd4005801d17861b2c005801d0d6600c200ac01700160074255806d0042) (ReplayFast.packedGroup 4 0x40088305060e000c0098009001606c409a802d069219ac0f6812f004e0ebc03980f7297a136430990f502ce05cc11e81c7098a541c2708255024600544f5400b8012002c26c801d004e01cc87a401d80020044005808100120c1c26c801d0006004c030884707a60ab492f95e702fe3ab40dc8174803b0004183800301d61be408d82c52b9d002e000800b0dba004418380eb047a107400e80bd019e1c0c37f8bdd13ee0874a06838b0aaa219200ec001001608f420e80130dba0044056812f003a155495882230002004c056806901d6018491282a30d0e0b0438280d702ed0076000841d0026007a005c001002608f400e812f001600a400fc4c502b601c200ec011060e0c1401e823d0dfe1be40148001023a41140ea807b1072056c0304015a59a01aa008c001002200043868023039e00640038060802304d400c400f800e003c9cb80b680130054004801100a6007c00e804b000e18bc40f8088803b014c2ac8021003a12648f682da8043014c2ac84fd23da0c9200ec0530ab218bc40f80110bbe007200fc00909d5007604582d2802b000400480030262014c2ac858f0b1a019c6fa81510949002e80b803d21290026000800900a6002c00e84770aea005409885810b1a164c31980290a0e151c22f40158016002400a8052803b))) (q (ReplayFast.packedGroup 3 0x5e6479d800f0162015c0ad84030035002e003801303f601c2002c04f09ea13cc004800b00860cb41978059000a0142005c0010006001c009835500660182003c001002600240d880070016138455c806d09e613d420e805903e6059c0b2804f23760cb4782804280170024003831d0006002c00880070a6227e40068046802300040d880b1001217d400984d91dbe18340b9806500ae093a005c0010362002c0d297510215002e0008007036206bc0d480030026002400883f10015004600080ad0386027c4f99161001621ec1f9914d0092010a005c4d9002e14cc517804d104e209419f875b229a4ad4334873e8007) (q (ReplayFast.packedGroup 2 0xc0028bc9000e004c004835500320ce4bce888d0eb606040078a2f0c2a187a007c00105fa004c26c82032672078c5f94005800200140038003001207ec0278a87065e00aa006c00b000a001c0048001002613643098c4d2249002e000800b0012013c006832b00a9003600080070032001400180130a62) (ReplayFast.packedGroup 0 0x8013000e000c1aa830b00c1000e000800b001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34814 : (runProg 6 (evenMask 217) (s34814,get4 s34814 0) p34814).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2597 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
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
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4191 := (m.poolC true [22, 25] [2] 0 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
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
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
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
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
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
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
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
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h23 h38 h48 h64 h78 h87 h91 h94 h96 h102 h103 h106 h112 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s34814 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3712,Z7455,(R u1 Z4 1)⟩,⟨(R Z967 u91 91),Z5074,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R (R (R Z2077 u102 102) u103 103) u112 112),(R (R Z5708 u103 103) u106 106),(R (R (R Z2077 u102 102) u103 103) u112 112),(R (R (R Z2077 u102 102) u103 103) u112 112)⟩,⟨(R u117 Z2752 117),(R (R Z6763 u64 64) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u1 Z176 1),Z3876,Z7619,(R u1 Z176 1)⟩,⟨(R Z1208 u32 32),(R (R Z5202 u23 23) u87 87),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u48 Z2248 48),Z5809,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u121 Z2931 121),Z6940,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4251 u23 23) u87 87),Z7804,(R Z461 u14 14)⟩,⟨Z1435,(R (R Z5307 u23 23) u87 87),Z1435,Z1435⟩,⟨(R u15 Z2417 15),Z6182,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3094,Z7115,Z3094,Z3094⟩⟩,⟨⟨(R u15 Z706 15),(R Z4579 u106 106),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1789,(R (R (R Z5454 u91 91) u103 103) u106 106),Z1789,Z1789⟩,⟨Z2661,Z6498,Z2661,Z2661⟩,⟨Z3420,Z7260,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3741,Z7486,(R u65 Z29 65)⟩,⟨(R u68 Z1004 68),(R Z5101 u91 91),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u121 Z2125 121),(R Z5730 u103 103),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u117 Z2786 117),(R Z6843 u94 94),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R Z249 u14 14),(R Z4132 u91 91),(R (R Z7666 u64 64) u128 128),(R Z249 u14 14)⟩,⟨(R u121 Z1279 121),(R (R (R Z5221 u23 23) u87 87) u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2294 u106 106) u112 112),Z5855,(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩,⟨(R u57 Z2947 57),Z6976,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4330 u91 91) u106 106),(R (R Z7831 u64 64) u128 128),(R u4 Z548 4)⟩,⟨(R Z1496 u94 94),(R Z5329 u103 103),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u48 Z2461 48),Z6258,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7158,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u15 Z722 15),Z4636,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u4 Z1836 4),(R Z5485 u91 91),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2690,(R (R Z6600 u64 64) u128 128),Z2690,Z2690⟩,⟨Z3531,Z7290,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3789,Z7520,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1058 117),(R Z5149 u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2194,(R Z5760 u106 106),Z2194,Z2194⟩,⟨Z2878,Z6886,Z2878,Z2878⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4190 u23 23) u87 87),Z7719,(R u4 Z346 4)⟩,⟨Z1317,(R (R (R Z5264 u23 23) u87 87) u103 103),Z1317,Z1317⟩,⟨Z2345,Z5982,Z2345,Z2345⟩,⟨(R Z2998 u106 106),(R (R Z7015 u64 64) u128 128),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4384 u106 106),(R (R Z7851 u64 64) u128 128),(R u68 Z587 68)⟩,⟨(R u15 Z1572 15),(R Z5379 u106 106),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6338,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨(R Z3235 u64 64),Z7182,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u65 Z845 65),Z4692,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u53 Z1885 53),(R Z5533 u103 103),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2710,(R (R Z6672 u64 64) u128 128),Z2710,Z2710⟩,⟨Z3585,(R (R Z7342 u64 64) u128 128),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3837,(R (R Z7563 u64 64) u128 128),(R u68 Z160 68)⟩,⟨Z1103,Z5179,Z1103,Z1103⟩,⟨Z2226,(R Z5783 u106 106),Z2226,Z2226⟩,⟨Z2908,(R (R Z6916 u64 64) u128 128),Z2908,Z2908⟩⟩,⟨⟨Z387,(R (R Z4224 u23 23) u87 87),(R (R (R Z7758 u64 64) u94 94) u128 128),Z387⟩,⟨Z1358,(R (R Z5283 u23 23) u87 87),Z1358,Z1358⟩,⟨Z2401,(R (R Z6100 u64 64) u128 128),Z2401,Z2401⟩,⟨(R u121 Z3037 121),Z7044,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R Z651 u79 79),(R Z4538 u103 103),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u65 Z1694 65),Z5406,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2607,(R Z6410 u94 94),Z2607,Z2607⟩,⟨Z3351,(R (R Z7201 u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨Z905,Z4728,Z905,Z905⟩,⟨(R u38 Z1950 38),Z5555,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u53 Z2732 53),Z6719,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3641,(R (R Z7397 u64 64) u128 128),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3721,Z7465,(R u1 Z15 1)⟩,⟨(R u4 Z973 4),Z5080,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R (R Z2081 u103 103) u112 112),(R (R Z5714 u103 103) u106 106),(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,⟨(R u53 (R u38 Z2756 38) 53),(R (R Z6792 u64 64) u128 128),(R u53 (R u38 Z2756 38) 53),(R u53 (R u38 Z2756 38) 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3880,Z7627,(R u65 Z202 65)⟩,⟨(R u96 Z1223 96),(R (R Z5206 u23 23) u87 87),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u48 Z2255 48),Z5814,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u121 Z2935 121),Z6944,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4272 u103 103),Z7808,(R u78 Z478 78)⟩,⟨(R Z1444 u91 91),(R (R Z5311 u23 23) u87 87),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R u15 Z2421 15),Z6202,(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨(R Z3101 u128 128),Z7124,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u15 Z710 15),(R Z4588 u106 106),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R Z1813 u103 103),(R (R Z5460 u91 91) u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2666,(R (R Z6532 u64 64) u128 128),Z2666,Z2666⟩,⟨Z3428,(R (R Z7264 u64 64) u128 128),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3760,(R Z7491 u94 94),(R u65 Z33 65)⟩,⟨(R u68 Z1012 68),Z5107,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2138,(R Z5741 u103 103),Z2138,Z2138⟩,⟨(R u53 Z2807 53),Z6860,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z277 u102 102),(R Z4151 u106 106),(R (R Z7681 u64 64) u128 128),(R Z277 u102 102)⟩,⟨Z1291,(R (R Z5227 u23 23) u87 87),Z1291,Z1291⟩,⟨Z2318,Z5861,Z2318,Z2318⟩,⟨(R u57 Z2951 57),(R (R Z6991 u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4348 u91 91),Z7835,(R u4 Z557 4)⟩,⟨Z1505,Z5334,Z1505,Z1505⟩,⟨(R u48 Z2469 48),(R (R Z6290 u64 64) u128 128),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨(R Z3181 u64 64),Z7164,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z758,Z4644,Z758,Z758⟩,⟨(R u68 Z1851 68),(R Z5497 u91 91),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2694,Z6634,Z2694,Z2694⟩,⟨Z3548,(R Z7297 u94 94),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3803,(R Z7526 u94 94),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1070 u87 87),(R Z5155 u106 106),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z2210,(R Z5765 u106 106),Z2210,Z2210⟩,⟨(R Z2883 u64 64),Z6902,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z353 4),(R (R (R Z4194 u23 23) u87 87) u91 91),(R (R Z7726 u64 64) u128 128),(R u4 Z353 4)⟩,⟨Z1330,(R (R (R Z5268 u23 23) u87 87) u106 106),Z1330,Z1330⟩,⟨(R u48 Z2349 48),Z6006,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u57 Z3002 57),Z7023,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z595,Z4400,Z595,Z595⟩,⟨(R u96 Z1638 96),Z5386,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2560,Z6350,Z2560,Z2560⟩,⟨Z3257,Z7186,Z3257,Z3257⟩⟩,⟨⟨Z864,Z4708,Z864,Z864⟩,⟨(R u38 Z1928 38),(R Z5539 u103 103),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z2716,(R (R Z6685 u64 64) u128 128),Z2716,Z2716⟩,⟨Z3593,Z7364,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3854,Z7575,(R u68 Z164 68)⟩,⟨Z1115,Z5185,Z1115,Z1115⟩,⟨Z2233,(R Z5787 u106 106),Z2233,Z2233⟩,⟨(R u57 Z2914 57),Z6924,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4234 u23 23) u87 87),(R (R (R Z7765 u64 64) u94 94) u128 128),(R u1 Z398 1)⟩,⟨Z1394,(R (R Z5289 u23 23) u87 87),Z1394,Z1394⟩,⟨(R u48 (R u15 Z2405 15) 48),Z6122,(R u48 (R u15 Z2405 15) 48),(R u48 (R u15 Z2405 15) 48)⟩,⟨Z3068,Z7071,Z3068,Z3068⟩⟩,⟨⟨(R u78 Z683 78),(R Z4546 u103 103),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1712,Z5410,Z1712,Z1712⟩,⟨Z2611,Z6442,Z2611,Z2611⟩,⟨Z3357,Z7223,Z3357,Z3357⟩⟩,⟨⟨Z914,(R (R Z5057 u23 23) u87 87),Z914,Z914⟩,⟨Z1995,Z5562,Z1995,Z1995⟩,⟨(R u117 Z2738 117),Z6728,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3671,(R (R Z7422 u64 64) u128 128),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3729,Z7475,(R u65 Z21 65)⟩,⟨(R u4 Z982 4),Z5086,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u57 Z2089 57),(R Z5719 u103 103),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u53 Z2760 53),(R (R Z6805 u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3884,Z7641,(R u65 Z212 65)⟩,⟨(R Z1231 u87 87),(R (R (R (R Z5212 u23 23) u87 87) u91 91) u106 106),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z2266,Z5826,Z2266,Z2266⟩,⟨(R u121 Z2939 121),(R Z6949 u94 94),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u15 Z512 15),Z4291,(R (R Z7814 u64 64) u128 128),(R u15 Z512 15)⟩,⟨Z1469,(R (R Z5317 u91 91) u106 106),Z1469,Z1469⟩,⟨(R (R Z2450 u79 79) u112 112),Z6218,(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,⟨Z3105,(R Z7133 u94 94),Z3105,Z3105⟩⟩,⟨⟨(R u15 Z714 15),Z4617,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨Z1818,(R (R Z5467 u91 91) u106 106),Z1818,Z1818⟩,⟨Z2671,(R Z6550 u94 94),Z2671,Z2671⟩,⟨Z3491,(R (R Z7277 u64 64) u128 128),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3775,(R (R Z7500 u64 64) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1018,Z5113,Z1018,Z1018⟩,⟨Z2149,(R Z5749 u103 103),Z2149,Z2149⟩,⟨(R u53 Z2818 53),(R (R Z6873 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R (R (R Z332 u79 79) u87 87) u103 103),Z4172,(R (R Z7687 u64 64) u128 128),(R (R (R Z332 u79 79) u87 87) u103 103)⟩,⟨Z1300,(R (R Z5232 u23 23) u87 87),Z1300,Z1300⟩,⟨Z2322,Z5868,Z2322,Z2322⟩,⟨(R u57 Z2955 57),Z7003,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4360 u91 91),(R (R Z7841 u64 64) u128 128),(R u4 Z564 4)⟩,⟨(R (R Z1521 u14 14) u32 32),Z5339,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R (R u48 Z2477 48) u64 64),Z6302,(R (R u48 Z2477 48) u64 64),(R (R u48 Z2477 48) u64 64)⟩,⟨(R Z3205 u128 128),Z7170,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),Z4680,(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u68 Z1859 68),(R Z5502 u91 91),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2699,(R (R Z6650 u64 64) u128 128),Z2699,Z2699⟩,⟨Z3568,Z7303,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3826,(R (R Z7538 u64 64) u128 128),(R u4 Z147 4)⟩,⟨Z1084,Z5161,Z1084,Z1084⟩,⟨Z2217,(R Z5775 u106 106),Z2217,Z2217⟩,⟨Z2892,Z6908,Z2892,Z2892⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4198 u23 23) u87 87),(R (R Z7732 u64 64) u128 128),(R u68 Z367 68)⟩,⟨Z1338,(R (R (R Z5273 u23 23) u87 87) u106 106),Z1338,Z1338⟩,⟨Z2354,(R (R Z6028 u64 64) u128 128),Z2354,Z2354⟩,⟨(R u57 Z3012 57),(R (R Z7030 u64 64) u128 128),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u15 Z615 15),Z4416,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),Z5392,(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨Z2582,(R Z6364 u94 94),Z2582,Z2582⟩,⟨(R Z3261 u128 128),(R Z7192 u94 94),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z887,Z4719,Z887,Z887⟩,⟨(R u38 Z1939 38),(R Z5543 u106 106),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u53 Z2722 53),(R (R Z6700 u64 64) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3601,(R (R Z7369 u64 64) u128 128),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3861,Z7586,(R u68 Z168 68)⟩,⟨(R Z1124 u94 94),Z5191,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2237,Z5793,Z2237,Z2237⟩,⟨(R u57 Z2920 57),Z6929,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4239 u23 23) u87 87),(R (R Z7786 u64 64) u128 128),(R u65 Z422 65)⟩,⟨Z1403,(R (R Z5299 u23 23) u87 87),Z1403,Z1403⟩,⟨(R u48 Z2409 48),Z6140,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨(R Z3075 u64 64),(R (R Z7081 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u78 Z691 78),(R Z4552 u103 103),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R (R Z1760 u102 102) u106 106),Z5416,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2634,(R Z6456 u94 94),Z2634,Z2634⟩,⟨Z3375,Z7235,Z3375,Z3375⟩⟩,⟨⟨Z932,(R (R Z5065 u23 23) u87 87),Z932,Z932⟩,⟨Z2030,Z5573,Z2030,Z2030⟩,⟨(R u117 Z2742 117),Z6740,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3677,Z7438,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3735,Z7480,(R u65 Z25 65)⟩,⟨(R u4 Z989 4),(R (R Z5092 u91 91) u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u57 Z2100 57),(R Z5724 u103 103),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u117 Z2780 117),(R (R Z6828 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4122 u23 23) u87 87),(R Z7649 u94 94),(R u65 Z219 65)⟩,⟨(R u57 Z1248 57),(R (R (R Z5217 u23 23) u87 87) u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2290 u106 106) u112 112),Z5835,(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨(R u121 Z2943 121),Z6966,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z541 u79 79),Z4308,(R (R Z7822 u64 64) u128 128),(R Z541 u79 79)⟩,⟨Z1473,(R Z5322 u91 91),Z1473,Z1473⟩,⟨(R u48 Z2455 48),(R (R Z6232 u64 64) u128 128),(R u48 Z2455 48),(R u48 Z2455 48)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7146,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u15 Z718 15),Z4626,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u4 Z1828 4),(R Z5478 u91 91),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2681,Z6570,Z2681,Z2681⟩,⟨Z3501,Z7284,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3782,(R Z7512 u94 94),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1033 53),(R Z5145 u103 103),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z2159,(R Z5753 u106 106),Z2159,Z2159⟩,⟨(R u117 Z2843 117),(R (R Z6880 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z339 4),Z4182,(R (R Z7704 u64 64) u128 128),(R u4 Z339 4)⟩,⟨Z1311,(R (R (R Z5259 u23 23) u87 87) u103 103),Z1311,Z1311⟩,⟨Z2334,Z5872,Z2334,Z2334⟩,⟨(R u121 Z2976 121),Z7007,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4366 u91 91),(R (R Z7845 u64 64) u128 128),(R u68 Z580 68)⟩,⟨Z1553,(R Z5372 u103 103),Z1553,Z1553⟩,⟨Z2507,Z6322,Z2507,Z2507⟩,⟨Z3211,Z7176,Z3211,Z3211⟩⟩,⟨⟨(R u1 Z823 1),Z4686,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u68 Z1864 68),(R Z5506 u91 91),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2705,Z6658,Z2705,Z2705⟩,⟨Z3579,(R (R Z7319 u64 64) u128 128),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3830,(R (R Z7551 u64 64) u128 128),(R u4 Z156 4)⟩,⟨Z1093,Z5168,Z1093,Z1093⟩,⟨Z2222,(R Z5779 u106 106),Z2222,Z2222⟩,⟨Z2901,Z6912,Z2901,Z2901⟩⟩,⟨⟨(R u68 Z377 68),(R (R (R Z4214 u23 23) u87 87) u106 106),(R Z7742 u94 94),(R u68 Z377 68)⟩,⟨Z1346,(R (R Z5277 u23 23) u87 87),Z1346,Z1346⟩,⟨(R u48 (R u38 Z2362 38) 48),Z6074,(R u48 (R u38 Z2362 38) 48),(R u48 (R u38 Z2362 38) 48)⟩,⟨(R u121 Z3026 121),(R (R Z7035 u64 64) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u78 Z634 78),(R Z4520 u103 103),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),Z5396,(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨Z2599,Z6394,Z2599,Z2599⟩,⟨Z3325,Z7197,Z3325,Z3325⟩⟩,⟨⟨Z895,Z4723,Z895,Z895⟩,⟨(R u38 Z1946 38),(R Z5549 u106 106),(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R u53 Z2727 53),(R (R Z6712 u64 64) u128 128),(R u53 Z2727 53),(R u53 Z2727 53)⟩,⟨Z3620,Z7392,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3868,(R (R (R Z7596 u64 64) u94 94) u128 128),(R u68 Z172 68)⟩,⟨(R Z1128 u94 94),(R (R (R Z5197 u23 23) u87 87) u103 103),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2241,Z5803,Z2241,Z2241⟩,⟨(R u57 Z2927 57),Z6934,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4246 u23 23) u87 87),(R (R Z7795 u64 64) u128 128),(R u65 Z430 65)⟩,⟨(R Z1420 u32 32),(R (R Z5303 u23 23) u87 87),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2413,(R (R Z6168 u64 64) u128 128),Z2413,Z2413⟩,⟨Z3087,Z7093,Z3087,Z3087⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R Z4567 u106 106),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨Z1765,(R Z5423 u91 91),Z1765,Z1765⟩,⟨Z2649,Z6478,Z2649,Z2649⟩,⟨Z3413,(R Z7253 u94 94),Z3413,Z3413⟩⟩,⟨⟨(R Z942 u23 23),(R (R Z5070 u23 23) u87 87),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R u48 Z2038 48),Z5582,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u117 Z2747 117),Z6749,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3686,(R Z7444 u94 94),Z3686,Z3686⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3713,Z7457,(R u1 Z9 1)⟩,⟨(R (R Z968 u87 87) u91 91),(R Z5077 u103 103),(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨(R (R (R Z2078 u102 102) u103 103) u112 112),(R (R Z5709 u103 103) u106 106),(R (R (R Z2078 u102 102) u103 103) u112 112),(R (R (R Z2078 u102 102) u103 103) u112 112)⟩,⟨Z2753,(R (R Z6778 u64 64) u128 128),Z2753,Z2753⟩⟩,⟨⟨(R u1 Z180 1),Z3877,Z7620,(R u1 Z180 1)⟩,⟨(R u96 Z1219 96),(R (R Z5203 u23 23) u87 87),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u48 Z2249 48),Z5811,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u121 Z2932 121),Z6941,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4252 u23 23) u87 87),Z7805,(R Z462 u14 14)⟩,⟨Z1436,(R (R Z5308 u23 23) u87 87),Z1436,Z1436⟩,⟨Z2418,Z6186,Z2418,Z2418⟩,⟨Z3098,(R (R Z7117 u64 64) u128 128),Z3098,Z3098⟩⟩,⟨⟨(R u15 Z707 15),(R Z4582 u106 106),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1793,(R (R Z5455 u91 91) u103 103),Z1793,Z1793⟩,⟨Z2662,Z6501,Z2662,Z2662⟩,⟨Z3422,Z7261,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3756,(R (R Z7487 u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R u68 Z1006 68),(R Z5104 u103 103),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u121 Z2126 121),(R Z5731 u103 103),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u117 Z2788 117),(R Z6845 u94 94),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u78 Z256 78),Z4134,(R (R Z7672 u64 64) u128 128),(R u78 Z256 78)⟩,⟨(R u121 Z1280 121),(R (R (R Z5224 u23 23) u87 87) u103 103),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2295,Z5856,Z2295,Z2295⟩,⟨(R u57 Z2948 57),(R (R Z6981 u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4332 u91 91) u106 106),(R (R Z7832 u64 64) u128 128),(R u4 Z551 4)⟩,⟨(R Z1497 u94 94),(R Z5330 u106 106),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u48 Z2463 48),Z6274,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3158,Z7160,Z3158,Z3158⟩⟩,⟨⟨(R u15 Z723 15),Z4637,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u4 Z1837 4),(R Z5486 u91 91),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2691,Z6602,Z2691,Z2691⟩,⟨Z3534,(R (R Z7291 u64 64) u128 128),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3791,(R (R Z7521 u64 64) u128 128),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1059 117),(R Z5151 u106 106),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2196,(R Z5762 u106 106),Z2196,Z2196⟩,⟨(R Z2880 u64 64),Z6898,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4191 u23 23) u87 87),Z7720,(R u4 Z347 4)⟩,⟨Z1322,(R (R (R Z5265 u23 23) u87 87) u103 103),Z1322,Z1322⟩,⟨Z2346,(R Z5990 u94 94),Z2346,Z2346⟩,⟨Z2999,Z7016,Z2999,Z2999⟩⟩,⟨⟨(R u68 Z589 68),Z4388,(R (R Z7852 u64 64) u128 128),(R u68 Z589 68)⟩,⟨(R u96 Z1583 96),(R Z5380 u106 106),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6342,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3237,Z7183,Z3237,Z3237⟩⟩,⟨⟨(R u65 Z849 65),Z4700,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u117 Z1914 117),(R Z5534 u103 103),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2713,Z6674,Z2713,Z2713⟩,⟨Z3586,(R (R Z7352 u64 64) u128 128),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3839,(R (R Z7565 u64 64) u128 128),(R u68 Z161 68)⟩,⟨Z1105,Z5181,Z1105,Z1105⟩,⟨Z2228,(R Z5784 u106 106),Z2228,Z2228⟩,⟨(R Z2909 u128 128),Z6917,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4230 u23 23) u87 87),(R Z7759 u94 94),(R u1 Z389 1)⟩,⟨Z1363,(R (R Z5286 u23 23) u87 87),Z1363,Z1363⟩,⟨(R u48 Z2402 48),Z6102,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨(R u121 Z3039 121),Z7050,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4540 u103 103),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u65 Z1698 65),Z5407,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2608,Z6418,Z2608,Z2608⟩,⟨Z3352,Z7204,Z3352,Z3352⟩⟩,⟨⟨Z908,Z4730,Z908,Z908⟩,⟨Z1982,Z5556,Z1982,Z1982⟩,⟨(R u53 Z2735 53),(R Z6721 u94 94),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3642,Z7400,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3722,(R (R Z7467 u64 64) u128 128),(R u1 Z16 1)⟩,⟨(R u4 Z976 4),Z5082,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R (R Z2082 u102 102) u112 112),(R (R Z5715 u103 103) u106 106),(R (R Z2082 u102 102) u112 112),(R (R Z2082 u102 102) u112 112)⟩,⟨(R u53 Z2757 53),Z6800,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z206 65),Z3881,(R (R Z7631 u64 64) u128 128),(R u65 Z206 65)⟩,⟨Z1224,(R (R Z5207 u23 23) u87 87),Z1224,Z1224⟩,⟨Z2256,Z5816,Z2256,Z2256⟩,⟨(R u121 Z2936 121),(R (R Z6945 u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4275 u106 106),Z7810,(R Z490 u106 106)⟩,⟨Z1447,(R (R Z5312 u23 23) u87 87),Z1447,Z1447⟩,⟨Z2439,Z6206,Z2439,Z2439⟩,⟨Z3102,Z7125,Z3102,Z3102⟩⟩,⟨⟨(R u15 Z711 15),Z4599,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R Z1814 u103 103),(R (R Z5461 u91 91) u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2667,(R Z6538 u94 94),Z2667,Z2667⟩,⟨Z3479,Z7266,Z3479,Z3479⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3761,Z7492,(R u65 Z34 65)⟩,⟨(R u68 Z1013 68),Z5109,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2140,(R Z5742 u103 103),Z2140,Z2140⟩,⟨(R u53 Z2808 53),(R (R Z6862 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u15 Z290 15),(R Z4152 u106 106),Z7682,(R u15 Z290 15)⟩,⟨Z1294,(R (R Z5229 u23 23) u87 87),Z1294,Z1294⟩,⟨Z2319,Z5862,Z2319,Z2319⟩,⟨(R u57 Z2952 57),(R Z6997 u94 94),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4352 u91 91),(R (R Z7836 u64 64) u128 128),(R u4 Z560 4)⟩,⟨Z1507,Z5336,Z1507,Z1507⟩,⟨(R u48 Z2472 48),(R (R Z6292 u64 64) u128 128),(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨(R Z3182 u64 64),(R (R Z7166 u64 64) u128 128),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u48 (R u15 Z765 15) 48),Z4646,(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨(R u68 Z1853 68),(R Z5498 u91 91),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2695,Z6638,Z2695,Z2695⟩,⟨Z3550,Z7298,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3806,(R Z7527 u94 94),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1076,(R Z5156 u106 106),Z1076,Z1076⟩,⟨Z2212,(R Z5766 u106 106),Z2212,Z2212⟩,⟨(R Z2884 u64 64),Z6904,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u68 Z361 68),(R (R (R Z4195 u23 23) u87 87) u91 91),Z7727,(R u68 Z361 68)⟩,⟨(R Z1335 u94 94),(R (R (R Z5269 u23 23) u87 87) u106 106),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u48 (R u38 Z2350 38) 48),Z6010,(R u48 (R u38 Z2350 38) 48),(R u48 (R u38 Z2350 38) 48)⟩,⟨(R u57 Z3003 57),Z7024,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z599,Z4404,Z599,Z599⟩,⟨(R u96 Z1640 96),Z5388,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2573,Z6354,Z2573,Z2573⟩,⟨(R Z3258 u128 128),(R (R Z7187 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z879,Z4716,Z879,Z879⟩,⟨(R u38 Z1931 38),(R Z5540 u103 103),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2717,(R (R Z6686 u64 64) u128 128),Z2717,Z2717⟩,⟨Z3594,Z7365,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3858,Z7576,(R u68 Z165 68)⟩,⟨Z1118,Z5186,Z1118,Z1118⟩,⟨Z2234,(R Z5788 u106 106),Z2234,Z2234⟩,⟨(R u57 Z2916 57),Z6926,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4236 u23 23) u87 87),(R (R (R Z7767 u64 64) u94 94) u128 128),(R u65 Z415 65)⟩,⟨Z1396,(R (R Z5290 u23 23) u87 87),Z1396,Z1396⟩,⟨(R u48 Z2406 48),Z6126,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3072,Z7076,Z3072,Z3072⟩⟩,⟨⟨(R u78 Z685 78),(R Z4547 u103 103),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u38 Z1729 38),Z5412,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨Z2613,(R (R Z6446 u64 64) u128 128),Z2613,Z2613⟩,⟨Z3359,(R (R Z7226 u64 64) u128 128),Z3359,Z3359⟩⟩,⟨⟨Z915,(R (R (R Z5058 u23 23) u87 87) u91 91),Z915,Z915⟩,⟨Z1998,Z5563,Z1998,Z1998⟩,⟨(R u117 Z2739 117),(R (R Z6730 u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3672,Z7428,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3730,Z7476,(R u65 Z22 65)⟩,⟨(R u4 Z984 4),Z5087,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u57 Z2091 57),(R Z5721 u103 103),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u53 (R u38 Z2761 38) 53),(R (R Z6817 u64 64) u128 128),(R u53 (R u38 Z2761 38) 53),(R u53 (R u38 Z2761 38) 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3885,(R (R Z7642 u64 64) u128 128),(R u65 Z213 65)⟩,⟨Z1235,(R (R (R Z5213 u23 23) u87 87) u91 91),Z1235,Z1235⟩,⟨Z2276,Z5827,Z2276,Z2276⟩,⟨(R u121 Z2940 121),(R (R Z6958 u64 64) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z517,Z4292,(R (R Z7816 u64 64) u128 128),Z517⟩,⟨Z1470,(R Z5318 u91 91),Z1470,Z1470⟩,⟨(R (R (R Z2451 u79 79) u103 103) u112 112),Z6222,(R (R (R Z2451 u79 79) u103 103) u112 112),(R (R (R Z2451 u79 79) u103 103) u112 112)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7135 u94 94),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u15 Z715 15),Z4618,(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R u4 Z1822 4),(R (R Z5469 u91 91) u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2675,(R Z6562 u94 94),Z2675,Z2675⟩,⟨Z3493,Z7279,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3776,Z7507,(R u4 (R u1 Z39 1) 4)⟩,⟨Z1023,Z5114,Z1023,Z1023⟩,⟨Z2151,(R Z5750 u103 103),Z2151,Z2151⟩,⟨(R u53 Z2820 53),Z6874,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R (R (R Z333 u79 79) u87 87) u103 103),Z4173,(R Z7691 u94 94),(R (R (R Z333 u79 79) u87 87) u103 103)⟩,⟨Z1302,(R (R Z5233 u23 23) u87 87),Z1302,Z1302⟩,⟨Z2323,Z5869,Z2323,Z2323⟩,⟨(R u57 Z2956 57),Z7004,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4362 u91 91),(R (R Z7842 u64 64) u128 128),(R u4 Z566 4)⟩,⟨(R (R Z1523 u14 14) u32 32),(R Z5365 u103 103),(R (R Z1523 u14 14) u32 32),(R (R Z1523 u14 14) u32 32)⟩,⟨(R (R u48 Z2478 48) u64 64),Z6306,(R (R u48 Z2478 48) u64 64),(R (R u48 Z2478 48) u64 64)⟩,⟨(R (R Z3206 u94 94) u128 128),(R (R Z7171 u64 64) u128 128),(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩,⟨⟨Z811,Z4681,Z811,Z811⟩,⟨(R u68 Z1860 68),(R Z5503 u91 91),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2700,(R (R Z6652 u64 64) u128 128),Z2700,Z2700⟩,⟨Z3570,Z7304,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3827,Z7540,(R u4 Z150 4)⟩,⟨Z1087,Z5162,Z1087,Z1087⟩,⟨Z2219,(R Z5776 u106 106),Z2219,Z2219⟩,⟨Z2895,Z6909,Z2895,Z2895⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4200 u23 23) u87 87),(R Z7733 u94 94),(R u68 Z371 68)⟩,⟨(R Z1339 u94 94),(R (R (R Z5274 u23 23) u87 87) u106 106),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u38 Z2356 38),Z6034,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u57 Z3013 57),Z7031,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u78 Z631 78),Z4418,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),Z5393,(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨Z2585,Z6366,Z2585,Z2585⟩,⟨Z3263,Z7193,Z3263,Z3263⟩⟩,⟨⟨Z888,Z4720,Z888,Z888⟩,⟨(R u38 Z1941 38),(R Z5545 u106 106),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u53 Z2724 53),(R (R Z6706 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3602,Z7385,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3862,(R (R Z7587 u64 64) u128 128),(R u68 Z169 68)⟩,⟨Z1125,Z5192,Z1125,Z1125⟩,⟨Z2238,Z5794,Z2238,Z2238⟩,⟨(R u57 Z2921 57),Z6930,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4240 u23 23) u87 87),(R (R Z7790 u64 64) u128 128),(R u65 Z424 65)⟩,⟨Z1404,(R (R Z5300 u23 23) u87 87),Z1404,Z1404⟩,⟨(R u48 (R u15 Z2410 15) 48),Z6150,(R u48 (R u15 Z2410 15) 48),(R u48 (R u15 Z2410 15) 48)⟩,⟨Z3076,Z7087,Z3076,Z3076⟩⟩,⟨⟨(R u78 Z693 78),(R Z4555 u106 106),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R Z1762 u106 106),Z5417,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2635,Z6462,Z2635,Z2635⟩,⟨Z3376,(R (R Z7237 u64 64) u128 128),Z3376,Z3376⟩⟩,⟨⟨(R Z938 u23 23),(R (R Z5067 u23 23) u87 87),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u48 (R u38 Z2032 38) 48),Z5574,(R u48 (R u38 Z2032 38) 48),(R u48 (R u38 Z2032 38) 48)⟩,⟨(R u117 Z2743 117),Z6742,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3682,Z7439,Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3737,(R (R Z7482 u64 64) u128 128),(R u65 Z26 65)⟩,⟨(R u4 Z990 4),(R Z5094 u91 91),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u57 Z2102 57),(R Z5726 u103 103),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u117 Z2781 117),Z6835,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z225,(R (R Z4124 u23 23) u87 87),(R (R (R Z7651 u64 64) u94 94) u128 128),Z225⟩,⟨(R u121 Z1268 121),(R (R (R Z5218 u23 23) u87 87) u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2291 u106 106) u112 112),Z5836,(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,⟨(R u121 Z2944 121),(R (R Z6970 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z543 u91 91),Z4310,(R (R Z7826 u64 64) u128 128),(R Z543 u91 91)⟩,⟨Z1484,(R Z5323 u91 91),Z1484,Z1484⟩,⟨(R u48 Z2456 48),Z6234,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7149,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u15 Z719 15),Z4628,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u4 Z1831 4),(R Z5479 u91 91),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2683,Z6582,Z2683,Z2683⟩,⟨Z3503,(R (R Z7286 u64 64) u128 128),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3783,Z7513,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1041 53),(R Z5146 u103 103),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2161,(R Z5755 u106 106),Z2161,Z2161⟩,⟨(R (R Z2857 u87 87) u103 103),(R (R Z6882 u64 64) u128 128),(R (R Z2857 u87 87) u103 103),(R (R Z2857 u87 87) u103 103)⟩⟩,⟨⟨(R u4 Z340 4),Z4184,(R (R Z7711 u64 64) u128 128),(R u4 Z340 4)⟩,⟨Z1312,(R (R (R Z5260 u23 23) u87 87) u103 103),Z1312,Z1312⟩,⟨Z2336,Z5954,Z2336,Z2336⟩,⟨(R u121 Z2977 121),(R (R Z7008 u64 64) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4368 u91 91),(R (R Z7847 u64 64) u128 128),(R u68 Z581 68)⟩,⟨(R u15 Z1565 15),(R Z5374 u106 106),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6326,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨(R Z3232 u64 64),(R Z7178 u94 94),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z833,Z4688,Z833,Z833⟩,⟨(R u53 (R u38 Z1874 38) 53),(R Z5507 u91 91),(R u53 (R u38 Z1874 38) 53),(R u53 (R u38 Z1874 38) 53)⟩,⟨Z2706,Z6662,Z2706,Z2706⟩,⟨Z3581,(R (R Z7331 u64 64) u128 128),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3831,(R (R Z7556 u64 64) u128 128),(R u4 Z157 4)⟩,⟨Z1094,Z5169,Z1094,Z1094⟩,⟨Z2223,(R Z5780 u106 106),Z2223,Z2223⟩,⟨Z2904,Z6913,Z2904,Z2904⟩⟩,⟨⟨(R u68 Z378 68),(R (R (R Z4216 u23 23) u87 87) u106 106),(R (R (R Z7747 u64 64) u94 94) u128 128),(R u68 Z378 68)⟩,⟨Z1347,(R (R Z5279 u23 23) u87 87),Z1347,Z1347⟩,⟨(R u38 Z2365 38),Z6077,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u121 Z3027 121),(R (R Z7036 u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u78 Z635 78),(R Z4524 u103 103),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u1 Z1663 1),Z5403,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2601,(R (R Z6398 u64 64) u128 128),Z2601,Z2601⟩,⟨Z3331,Z7198,Z3331,Z3331⟩⟩,⟨⟨Z899,Z4724,Z899,Z899⟩,⟨(R u38 Z1947 38),(R Z5550 u106 106),(R u38 Z1947 38),(R u38 Z1947 38)⟩,⟨(R u53 Z2728 53),Z6714,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3632,(R (R Z7394 u64 64) u128 128),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3873,(R (R Z7604 u64 64) u128 128),(R u68 Z173 68)⟩,⟨Z1182,(R (R (R Z5198 u23 23) u87 87) u106 106),Z1182,Z1182⟩,⟨Z2242,Z5804,Z2242,Z2242⟩,⟨(R u57 Z2928 57),(R Z6936 u94 94),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4248 u23 23) u87 87),(R (R Z7796 u64 64) u128 128),(R u65 Z431 65)⟩,⟨(R u96 Z1431 96),(R (R Z5304 u23 23) u87 87),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u15 Z2414 15),Z6170,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3088,(R (R Z7094 u64 64) u128 128),Z3088,Z3088⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R Z4568 u106 106),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨Z1770,(R Z5428 u91 91),Z1770,Z1770⟩,⟨Z2658,Z6486,Z2658,Z2658⟩,⟨Z3415,(R Z7254 u94 94),Z3415,Z3415⟩⟩,⟨⟨(R Z943 u23 23),(R (R Z5071 u23 23) u87 87),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R u38 Z2042 38),Z5583,(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u117 Z2748 117),Z6750,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3707,(R Z7449 u94 94),Z3707,Z3707⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3718,Z7458,(R u1 Z12 1)⟩,⟨(R (R Z969 u87 87) u91 91),(R Z5078 u106 106),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨(R (R Z2079 u102 102) u103 103),(R (R Z5711 u103 103) u106 106),(R (R Z2079 u102 102) u103 103),(R (R Z2079 u102 102) u103 103)⟩,⟨(R u53 Z2754 53),Z6787,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u1 Z181 1),Z3878,(R (R Z7622 u64 64) u128 128),(R u1 Z181 1)⟩,⟨Z1221,(R (R Z5204 u23 23) u87 87),Z1221,Z1221⟩,⟨(R u48 Z2253 48),Z5812,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u121 Z2933 121),Z6942,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z466 u14 14),(R Z4256 u91 91),Z7806,(R Z466 u14 14)⟩,⟨(R u96 Z1438 96),(R (R Z5309 u23 23) u87 87),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u15 Z2419 15),Z6190,(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨(R Z3099 u128 128),Z7122,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u15 Z708 15),(R Z4584 u106 106),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1799,(R (R Z5456 u91 91) u103 103),Z1799,Z1799⟩,⟨Z2663,Z6526,Z2663,Z2663⟩,⟨Z3424,Z7262,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3758,(R (R Z7488 u64 64) u128 128),(R u65 Z31 65)⟩,⟨(R u68 Z1008 68),(R Z5105 u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u121 Z2128 121),(R Z5739 u103 103),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z2805 u102 102),(R (R (R Z6847 u64 64) u94 94) u128 128),(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R u78 Z262 78),(R Z4148 u103 103),Z7675,(R u78 Z262 78)⟩,⟨(R Z1282 u91 91),(R (R (R Z5225 u23 23) u87 87) u106 106),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2299,Z5858,Z2299,Z2299⟩,⟨(R u57 Z2949 57),Z6986,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4336 u91 91),Z7833,(R u4 Z554 4)⟩,⟨(R Z1498 u94 94),Z5331,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u48 Z2465 48),Z6278,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨(R Z3179 u64 64),Z7161,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u15 Z724 15),Z4639,(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u4 Z1838 4),(R Z5487 u91 91),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2692,(R (R Z6626 u64 64) u128 128),Z2692,Z2692⟩,⟨Z3546,(R (R Z7292 u64 64) u128 128),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3799,(R Z7522 u94 94),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1067 117),(R Z5153 u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2198,(R Z5763 u106 106),Z2198,Z2198⟩,⟨(R Z2881 u64 64),(R (R Z6900 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4192 u23 23) u87 87),(R (R Z7722 u64 64) u128 128),(R u4 Z351 4)⟩,⟨Z1328,(R (R (R Z5266 u23 23) u87 87) u103 103),Z1328,Z1328⟩,⟨Z2347,Z5994,Z2347,Z2347⟩,⟨(R u57 Z3000 57),(R (R Z7021 u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4392,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u91 91),(R Z5381 u106 106),(R (R (R Z1605 u79 79) u87 87) u91 91),(R (R (R Z1605 u79 79) u87 87) u91 91)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6346 u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3255,Z7184,Z3255,Z3255⟩⟩,⟨⟨(R u65 Z851 65),Z4702,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u117 Z1917 117),(R Z5536 u103 103),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2714,Z6678,Z2714,Z2714⟩,⟨Z3589,(R Z7353 u94 94),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3840,(R (R Z7566 u64 64) u128 128),(R u68 Z162 68)⟩,⟨Z1108,Z5182,Z1108,Z1108⟩,⟨Z2230,(R Z5785 u106 106),Z2230,Z2230⟩,⟨(R Z2910 u128 128),Z6920,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4232 u23 23) u87 87),(R (R (R Z7762 u64 64) u94 94) u128 128),(R u1 Z392 1)⟩,⟨Z1364,(R (R Z5287 u23 23) u87 87),Z1364,Z1364⟩,⟨(R u48 Z2403 48),Z6110,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3052,(R (R Z7052 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R u78 Z680 78),(R Z4543 u103 103),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u65 Z1700 65),Z5408,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2609,Z6422,Z2609,Z2609⟩,⟨Z3353,(R Z7205 u94 94),Z3353,Z3353⟩⟩,⟨⟨Z911,Z4731,Z911,Z911⟩,⟨Z1984,Z5557,Z1984,Z1984⟩,⟨(R u53 Z2736 53),Z6722,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3645,(R (R Z7410 u64 64) u128 128),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3725,(R (R Z7473 u64 64) u128 128),(R u1 Z18 1)⟩,⟨(R u4 Z978 4),Z5084,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2083,(R (R Z5716 u103 103) u106 106),Z2083,Z2083⟩,⟨(R u53 Z2758 53),Z6801,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z207 65),Z3882,(R (R Z7632 u64 64) u128 128),(R u65 Z207 65)⟩,⟨(R u96 Z1226 96),(R (R (R Z5208 u23 23) u87 87) u91 91),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u48 Z2259 48),Z5824,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u121 Z2937 121),Z6947,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z493,Z4289,(R (R Z7811 u64 64) u128 128),Z493⟩,⟨Z1450,(R Z5313 u91 91),Z1450,Z1450⟩,⟨(R (R Z2448 u103 103) u112 112),Z6210,(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩,⟨(R Z3103 u128 128),(R (R Z7127 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u15 Z712 15),Z4600,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨Z1815,(R (R Z5462 u91 91) u103 103),Z1815,Z1815⟩,⟨Z2668,(R Z6542 u94 94),Z2668,Z2668⟩,⟨Z3481,Z7269,Z3481,Z3481⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3762,Z7495,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1015 68),Z5111,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2141,(R Z5744 u103 103),Z2141,Z2141⟩,⟨(R u53 Z2809 53),(R (R Z6868 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),Z4165,(R (R Z7684 u64 64) u128 128),(R (R Z328 u79 79) u87 87)⟩,⟨Z1296,(R (R Z5230 u23 23) u87 87),Z1296,Z1296⟩,⟨Z2320,Z5865,Z2320,Z2320⟩,⟨(R u57 Z2953 57),(R Z6998 u94 94),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4356 u91 91),Z7837,(R u4 Z561 4)⟩,⟨Z1509,Z5337,Z1509,Z1509⟩,⟨(R (R u48 Z2475 48) u64 64),Z6294,(R (R u48 Z2475 48) u64 64),(R (R u48 Z2475 48) u64 64)⟩,⟨Z3183,Z7167,Z3183,Z3183⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),Z4648,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R u68 Z1854 68),(R Z5500 u91 91),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2697,Z6642,Z2697,Z2697⟩,⟨Z3563,Z7299,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3808,(R Z7528 u94 94),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1079,Z5157,Z1079,Z1079⟩,⟨Z2215,(R Z5767 u106 106),Z2215,Z2215⟩,⟨(R Z2885 u64 64),Z6905,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u68 Z365 68),(R (R (R Z4196 u23 23) u87 87) u91 91),(R (R Z7729 u64 64) u128 128),(R u68 Z365 68)⟩,⟨(R Z1336 u94 94),(R (R (R Z5271 u23 23) u87 87) u106 106),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u48 Z2351 48),Z6014,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u57 Z3010 57),(R (R Z7026 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u15 Z611 15),Z4408,(R u15 Z611 15),(R u15 Z611 15)⟩,⟨(R u96 Z1649 96),Z5389,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2576,Z6358,Z2576,Z2576⟩,⟨(R Z3259 u128 128),Z7190,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z882,Z4717,Z882,Z882⟩,⟨(R u38 Z1935 38),(R Z5541 u103 103),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨Z2718,(R (R Z6688 u64 64) u128 128),Z2718,Z2718⟩,⟨Z3595,Z7367,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3859,(R (R Z7577 u64 64) u128 128),(R u68 Z166 68)⟩,⟨Z1121,Z5189,Z1121,Z1121⟩,⟨Z2235,Z5790,Z2235,Z2235⟩,⟨(R u57 Z2917 57),Z6927,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4237 u23 23) u87 87),(R (R (R Z7768 u64 64) u94 94) u128 128),(R u65 Z418 65)⟩,⟨Z1397,(R (R Z5291 u23 23) u87 87),Z1397,Z1397⟩,⟨(R u48 Z2407 48),(R Z6130 u94 94),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨(R Z3073 u64 64),Z7077,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u78 Z687 78),(R Z4548 u103 103),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1736,Z5414,Z1736,Z1736⟩,⟨Z2623,(R (R Z6448 u64 64) u128 128),Z2623,Z2623⟩,⟨Z3372,Z7229,Z3372,Z3372⟩⟩,⟨⟨Z916,(R (R Z5059 u23 23) u87 87),Z916,Z916⟩,⟨Z2001,Z5564,Z2001,Z2001⟩,⟨(R u117 Z2740 117),Z6734,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3674,Z7431,Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3732,(R (R Z7478 u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R u4 Z986 4),(R Z5088 u91 91),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u57 Z2093 57),(R Z5722 u103 103),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u53 Z2762 53),Z6824,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3886,(R Z7643 u94 94),(R u65 Z214 65)⟩,⟨(R u57 Z1239 57),(R (R (R Z5214 u23 23) u87 87) u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2278,Z5831,Z2278,Z2278⟩,⟨(R u121 Z2941 121),Z6964,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z523,Z4296,(R (R Z7817 u64 64) u128 128),Z523⟩,⟨Z1471,(R Z5319 u91 91),Z1471,Z1471⟩,⟨(R (R (R Z2452 u79 79) u103 103) u112 112),Z6226,(R (R (R Z2452 u79 79) u103 103) u112 112),(R (R (R Z2452 u79 79) u103 103) u112 112)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R (R Z7136 u64 64) u94 94) u128 128),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u15 Z716 15),Z4619,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u4 Z1825 4),(R (R Z5471 u91 91) u106 106),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2677,(R (R (R Z6566 u64 64) u94 94) u128 128),Z2677,Z2677⟩,⟨Z3495,Z7280,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3778,Z7509,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1030 53),(R (R Z5138 u103 103) u106 106),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z2154,(R Z5751 u103 103),Z2154,Z2154⟩,⟨(R u117 Z2833 117),(R (R Z6877 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z334,Z4175,(R Z7693 u94 94),Z334⟩,⟨Z1305,(R (R Z5234 u23 23) u87 87),Z1305,Z1305⟩,⟨Z2325,Z5870,Z2325,Z2325⟩,⟨(R u121 Z2973 121),Z7005,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4363 u91 91),Z7843,(R u68 Z574 68)⟩,⟨(R (R Z1524 u14 14) u32 32),(R Z5369 u103 103),(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩,⟨(R (R u48 Z2479 48) u64 64),(R Z6310 u94 94),(R (R u48 Z2479 48) u64 64),(R (R u48 Z2479 48) u64 64)⟩,⟨(R (R Z3207 u94 94) u128 128),(R (R Z7172 u64 64) u128 128),(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩,⟨⟨(R u1 Z814 1),Z4683,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1862 68),(R Z5504 u91 91),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2703,Z6653,Z2703,Z2703⟩,⟨Z3574,Z7305,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3828,Z7544,(R u4 Z153 4)⟩,⟨Z1088,Z5163,Z1088,Z1088⟩,⟨Z2220,(R Z5777 u106 106),Z2220,Z2220⟩,⟨Z2897,Z6910,Z2897,Z2897⟩⟩,⟨⟨(R u68 Z372 68),(R (R (R Z4210 u23 23) u87 87) u103 103),(R Z7739 u94 94),(R u68 Z372 68)⟩,⟨(R Z1340 u94 94),(R (R (R Z5275 u23 23) u87 87) u106 106),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u48 (R u38 Z2359 38) 48),Z6038,(R u48 (R u38 Z2359 38) 48),(R u48 (R u38 Z2359 38) 48)⟩,⟨(R u57 Z3014 57),(R (R Z7033 u64 64) u128 128),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u78 Z632 78),Z4420,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),Z5394,(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨Z2597,Z6372,Z2597,Z2597⟩,⟨Z3317,Z7194,Z3317,Z3317⟩⟩,⟨⟨Z889,Z4721,Z889,Z889⟩,⟨(R u38 Z1942 38),(R Z5547 u106 106),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u53 Z2725 53),(R (R Z6708 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3603,(R (R Z7387 u64 64) u128 128),Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3863,(R Z7592 u94 94),(R u68 Z170 68)⟩,⟨(R Z1126 u94 94),(R (R (R Z5193 u23 23) u87 87) u91 91),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2239,Z5795,Z2239,Z2239⟩,⟨(R u57 Z2922 57),(R (R Z6931 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4242 u23 23) u87 87),(R (R Z7793 u64 64) u128 128),(R u65 Z427 65)⟩,⟨(R Z1415 u32 32),(R (R Z5301 u23 23) u87 87),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u48 (R u15 Z2411 15) 48),Z6162,(R u48 (R u15 Z2411 15) 48),(R u48 (R u15 Z2411 15) 48)⟩,⟨(R Z3078 u64 64),Z7089,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u78 Z696 78),(R Z4556 u106 106),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R Z5420 u91 91) u103 103),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2645,Z6466,Z2645,Z2645⟩,⟨Z3378,(R (R Z7247 u64 64) u128 128),Z3378,Z3378⟩⟩,⟨⟨(R Z940 u23 23),(R (R Z5068 u23 23) u87 87),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u38 Z2033 38),Z5575,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u117 Z2744 117),Z6745,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3683,Z7441,Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3738,Z7483,(R u65 Z27 65)⟩,⟨(R u68 Z999 68),(R Z5098 u91 91),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u121 Z2121 121),(R Z5728 u103 103),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 Z2783 117),(R (R Z6838 u64 64) u128 128),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z228,Z4126,(R (R Z7659 u64 64) u128 128),Z228⟩,⟨(R u121 Z1270 121),(R (R (R Z5219 u23 23) u87 87) u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2292 u106 106),Z5837,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u121 Z2945 121),(R Z6972 u94 94),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z4312,Z7827,(R (R Z544 u79 79) u91 91)⟩,⟨Z1487,(R Z5325 u91 91),Z1487,Z1487⟩,⟨(R u48 Z2458 48),Z6242,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7151 u64 64) u128 128),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u15 Z720 15),Z4633,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u4 Z1833 4),(R Z5482 u91 91),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2684,Z6585,Z2684,Z2684⟩,⟨Z3505,Z7287,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z88,Z3786,Z7516,Z88⟩,⟨(R u53 Z1043 53),(R Z5147 u103 103),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2162,(R Z5757 u106 106),Z2162,Z2162⟩,⟨Z2859,(R (R Z6883 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R u4 Z341 4),Z4186,(R (R Z7717 u64 64) u128 128),(R u4 Z341 4)⟩,⟨Z1313,(R (R (R Z5262 u23 23) u87 87) u103 103),Z1313,Z1313⟩,⟨Z2342,Z5970,Z2342,Z2342⟩,⟨(R u121 Z2979 121),Z7010,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4380 u103 103),(R (R Z7848 u64 64) u128 128),(R u68 Z583 68)⟩,⟨Z1566,(R Z5376 u106 106),Z1566,Z1566⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6330,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨(R Z3233 u64 64),Z7179,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u65 Z840 65),Z4690,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u53 (R u38 Z1879 38) 53),(R Z5508 u91 91),(R u53 (R u38 Z1879 38) 53),(R u53 (R u38 Z1879 38) 53)⟩,⟨Z2707,(R (R Z6669 u64 64) u128 128),Z2707,Z2707⟩,⟨Z3582,Z7334,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3833,Z7557,(R u4 Z158 4)⟩,⟨Z1098,Z5170,Z1098,Z1098⟩,⟨Z2224,(R Z5781 u106 106),Z2224,Z2224⟩,⟨(R Z2906 u128 128),Z6914,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4220 u23 23) u87 87),(R Z7750 u94 94),(R u68 Z379 68)⟩,⟨Z1349,(R (R Z5281 u23 23) u87 87),Z1349,Z1349⟩,⟨(R u78 Z2384 78),Z6086,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R u121 Z3028 121),Z7038,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z644,(R Z4532 u103 103),Z644,Z644⟩,⟨(R u65 Z1689 65),Z5404,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2602,(R (R Z6400 u64 64) u128 128),Z2602,Z2602⟩,⟨Z3337,Z7199,Z3337,Z3337⟩⟩,⟨⟨Z901,Z4726,Z901,Z901⟩,⟨(R u38 Z1948 38),Z5551,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u53 Z2729 53),Z6716,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3633,Z7395,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3874,(R (R Z7617 u64 64) u128 128),(R u68 Z174 68)⟩,⟨(R (R Z1203 u23 23) u32 32),(R (R Z5199 u23 23) u87 87),(R (R Z1203 u23 23) u32 32),(R (R Z1203 u23 23) u32 32)⟩,⟨(R u48 Z2243 48),Z5805,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u57 Z2929 57),Z6937,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z436,(R (R Z4249 u23 23) u87 87),(R (R Z7802 u64 64) u128 128),Z436⟩,⟨(R u96 Z1432 96),(R (R Z5305 u23 23) u87 87),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2415,Z6174,Z2415,Z2415⟩,⟨Z3092,Z7103,Z3092,Z3092⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R Z4570 u106 106),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z1782,(R Z5429 u91 91),Z1782,Z1782⟩,⟨Z2659,(R (R Z6490 u64 64) u128 128),Z2659,Z2659⟩,⟨Z3417,(R (R (R Z7256 u64 64) u94 94) u128 128),Z3417,Z3417⟩⟩,⟨⟨(R (R Z964 u87 87) u91 91),(R (R Z5072 u23 23) u87 87),(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨(R u48 (R u38 Z2044 38) 48),Z5584,(R u48 (R u38 Z2044 38) 48),(R u48 (R u38 Z2044 38) 48)⟩,⟨(R u117 Z2750 117),Z6760,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3708,(R Z7450 u94 94),Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3719,(R (R Z7460 u64 64) u128 128),(R u1 Z13 1)⟩,⟨Z970,Z5079,Z970,Z970⟩,⟨(R (R (R Z2080 u102 102) u103 103) u112 112),(R (R Z5713 u103 103) u106 106),(R (R (R Z2080 u102 102) u103 103) u112 112),(R (R (R Z2080 u102 102) u103 103) u112 112)⟩,⟨(R u53 Z2755 53),Z6790,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u1 Z186 1),Z3879,(R (R Z7626 u64 64) u128 128),(R u1 Z186 1)⟩,⟨(R u96 Z1222 96),(R (R Z5205 u23 23) u87 87),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u48 Z2254 48),Z5813,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u121 Z2934 121),Z6943,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u78 Z472 78),Z4258,(R (R Z7807 u64 64) u128 128),(R u78 Z472 78)⟩,⟨(R u96 Z1439 96),(R (R Z5310 u23 23) u87 87),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u15 Z2420 15),(R Z6194 u94 94),(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨(R Z3100 u128 128),Z7123,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u15 Z709 15),(R Z4586 u106 106),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨Z1805,(R (R Z5458 u91 91) u103 103),Z1805,Z1805⟩,⟨Z2665,(R (R Z6530 u64 64) u128 128),Z2665,Z2665⟩,⟨Z3425,Z7263,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3759,Z7490,(R u65 Z32 65)⟩,⟨(R u68 Z1010 68),Z5106,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z2131 u106 106),(R Z5740 u103 103),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2806,(R (R Z6855 u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨(R u78 Z268 78),(R Z4150 u106 106),(R (R Z7677 u64 64) u128 128),(R u78 Z268 78)⟩,⟨Z1288,(R (R Z5226 u23 23) u87 87),Z1288,Z1288⟩,⟨Z2316,Z5859,Z2316,Z2316⟩,⟨(R u57 Z2950 57),Z6988,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4340 u91 91),Z7834,(R u4 Z555 4)⟩,⟨Z1499,Z5332,Z1499,Z1499⟩,⟨(R u48 Z2467 48),Z6286,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨(R Z3180 u64 64),(R (R Z7162 u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u15 Z725 15),Z4642,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u68 Z1848 68),(R Z5496 u91 91),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2693,(R (R Z6628 u64 64) u128 128),Z2693,Z2693⟩,⟨Z3547,Z7295,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3801,(R Z7525 u94 94),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1069 117),(R Z5154 u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2207,(R Z5764 u106 106),Z2207,Z2207⟩,⟨Z2882,Z6901,Z2882,Z2882⟩⟩,⟨⟨(R u4 Z352 4),(R (R (R Z4193 u23 23) u87 87) u91 91),Z7724,(R u4 Z352 4)⟩,⟨Z1329,(R (R (R Z5267 u23 23) u87 87) u103 103),Z1329,Z1329⟩,⟨Z2348,Z6000,Z2348,Z2348⟩,⟨(R u57 Z3001 57),Z7022,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4398,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 Z1637 96),Z5384,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6348 u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3256,Z7185,Z3256,Z3256⟩⟩,⟨⟨Z859,Z4704,Z859,Z859⟩,⟨(R (R Z1919 u102 102) u103 103),(R Z5538 u103 103),(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨Z2715,Z6682,Z2715,Z2715⟩,⟨Z3591,(R (R (R Z7361 u64 64) u94 94) u128 128),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3841,Z7567,(R u68 Z163 68)⟩,⟨Z1114,Z5183,Z1114,Z1114⟩,⟨Z2232,(R Z5786 u106 106),Z2232,Z2232⟩,⟨(R Z2911 u128 128),Z6923,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4233 u23 23) u87 87),(R Z7763 u94 94),(R u1 Z396 1)⟩,⟨Z1367,(R (R Z5288 u23 23) u87 87),Z1367,Z1367⟩,⟨(R u48 Z2404 48),Z6114,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3060,(R (R Z7067 u64 64) u128 128),Z3060,Z3060⟩⟩,⟨⟨(R u78 Z682 78),(R Z4544 u103 103),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1706,Z5409,Z1706,Z1706⟩,⟨Z2610,Z6430,Z2610,Z2610⟩,⟨Z3355,(R (R Z7214 u64 64) u128 128),Z3355,Z3355⟩⟩,⟨⟨Z913,Z4732,Z913,Z913⟩,⟨Z1986,Z5560,Z1986,Z1986⟩,⟨(R u117 Z2737 117),Z6725,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3651,Z7417,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3726,Z7474,(R u65 Z20 65)⟩,⟨(R u4 Z980 4),Z5085,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u57 Z2086 57),(R Z5717 u103 103),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u53 (R u38 Z2759 38) 53),Z6803,(R u53 (R u38 Z2759 38) 53),(R u53 (R u38 Z2759 38) 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3883,Z7640,(R u65 Z208 65)⟩,⟨(R u96 Z1228 96),(R (R (R (R Z5211 u23 23) u87 87) u91 91) u103 103),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u48 Z2261 48),Z5825,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u121 Z2938 121),Z6948,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u15 Z499 15),Z4290,Z7812,(R u15 Z499 15)⟩,⟨Z1455,(R (R Z5316 u91 91) u103 103),Z1455,Z1455⟩,⟨(R (R (R Z2449 u79 79) u103 103) u112 112),Z6214,(R (R (R Z2449 u79 79) u103 103) u112 112),(R (R (R Z2449 u79 79) u103 103) u112 112)⟩,⟨(R Z3104 u128 128),(R Z7131 u94 94),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u15 Z713 15),Z4604,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R Z1816 u103 103),(R (R Z5463 u91 91) u103 103),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2670,(R Z6546 u94 94),Z2670,Z2670⟩,⟨Z3489,(R (R Z7271 u64 64) u128 128),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3763,Z7499,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1016 68),Z5112,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2145,(R Z5747 u103 103),Z2145,Z2145⟩,⟨(R u53 Z2817 53),Z6871,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z4168,(R (R Z7686 u64 64) u128 128),(R (R Z329 u79 79) u103 103)⟩,⟨Z1299,(R (R Z5231 u23 23) u87 87),Z1299,Z1299⟩,⟨Z2321,Z5867,Z2321,Z2321⟩,⟨(R u57 Z2954 57),(R (R (R Z7000 u64 64) u94 94) u128 128),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4358 u91 91),(R (R Z7839 u64 64) u128 128),(R u4 Z563 4)⟩,⟨Z1518,Z5338,Z1518,Z1518⟩,⟨(R u48 Z2476 48),Z6298,(R u48 Z2476 48),(R u48 Z2476 48)⟩,⟨(R Z3184 u64 64),(R (R Z7169 u64 64) u128 128),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),Z4676,(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u68 Z1857 68),(R Z5501 u91 91),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2698,Z6646,Z2698,Z2698⟩,⟨Z3566,Z7301,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3823,(R (R (R Z7530 u64 64) u94 94) u128 128),(R u4 Z144 4)⟩,⟨Z1081,Z5160,Z1081,Z1081⟩,⟨Z2216,(R Z5774 u106 106),Z2216,Z2216⟩,⟨Z2891,(R Z6907 u94 94),Z2891,Z2891⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4197 u23 23) u87 87),(R (R Z7731 u64 64) u128 128),(R u68 Z366 68)⟩,⟨(R Z1337 u94 94),(R (R (R Z5272 u23 23) u87 87) u106 106),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u38 Z2353 38),(R (R Z6026 u64 64) u128 128),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u57 Z3011 57),Z7028,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u15 Z613 15),Z4414,(R u15 Z613 15),(R u15 Z613 15)⟩,⟨(R u96 (R Z1653 u94 94) 96),Z5391,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2581,(R Z6362 u94 94),Z2581,Z2581⟩,⟨(R Z3260 u128 128),Z7191,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z885,Z4718,Z885,Z885⟩,⟨(R u38 Z1937 38),(R Z5542 u106 106),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u53 Z2721 53),(R (R Z6698 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3596,Z7368,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3860,Z7584,(R u68 Z167 68)⟩,⟨(R Z1123 u94 94),Z5190,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2236,Z5792,Z2236,Z2236⟩,⟨(R u57 Z2918 57),Z6928,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4238 u23 23) u87 87),(R (R Z7781 u64 64) u128 128),(R u65 Z421 65)⟩,⟨Z1398,(R (R Z5298 u23 23) u87 87),Z1398,Z1398⟩,⟨(R u48 (R u15 Z2408 15) 48),Z6134,(R u48 (R u15 Z2408 15) 48),(R u48 (R u15 Z2408 15) 48)⟩,⟨(R Z3074 u64 64),Z7079,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4550 u103 103),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1741,Z5415,Z1741,Z1741⟩,⟨Z2633,(R Z6454 u94 94),Z2633,Z2633⟩,⟨Z3373,Z7232,Z3373,Z3373⟩⟩,⟨⟨Z917,(R (R (R Z5063 u23 23) u87 87) u106 106),Z917,Z917⟩,⟨Z2003,Z5565,Z2003,Z2003⟩,⟨(R u117 Z2741 117),(R Z6738 u94 94),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3675,(R (R Z7433 u64 64) u128 128),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3733,Z7479,(R u65 Z24 65)⟩,⟨(R u4 Z987 4),(R (R Z5091 u91 91) u103 103),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u57 Z2095 57),(R Z5723 u103 103),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u53 (R u38 Z2763 38) 53),Z6826,(R u53 (R u38 Z2763 38) 53),(R u53 (R u38 Z2763 38) 53)⟩⟩,⟨⟨(R u65 Z218 65),(R Z3914 u91 91),(R Z7647 u94 94),(R u65 Z218 65)⟩,⟨(R u57 Z1242 57),(R (R (R Z5216 u23 23) u87 87) u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2289 u106 106) u112 112),Z5834,(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨(R u121 Z2942 121),Z6965,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4303,Z7820,(R (R Z540 u79 79) u91 91)⟩,⟨Z1472,(R Z5321 u91 91),Z1472,Z1472⟩,⟨(R (R Z2453 u79 79) u103 103),(R (R Z6230 u64 64) u128 128),(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7144 u64 64) u128 128),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u15 Z717 15),Z4620,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u4 Z1827 4),(R (R Z5472 u91 91) u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2680,(R (R (R Z6568 u64 64) u94 94) u128 128),Z2680,Z2680⟩,⟨Z3498,(R (R Z7282 u64 64) u128 128),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3780,(R (R Z7511 u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1032 53),(R Z5139 u103 103),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2157,(R Z5752 u103 103),Z2157,Z2157⟩,⟨(R u117 Z2834 117),Z6878,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z335 4),Z4180,(R (R (R Z7696 u64 64) u94 94) u128 128),(R u4 Z335 4)⟩,⟨Z1310,(R (R (R (R Z5258 u23 23) u87 87) u103 103) u106 106),Z1310,Z1310⟩,⟨Z2332,Z5871,Z2332,Z2332⟩,⟨(R u121 Z2974 121),Z7006,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4364 u91 91),Z7844,(R u68 Z577 68)⟩,⟨(R (R Z1526 u14 14) u32 32),(R Z5371 u103 103),(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨(R (R u48 Z2480 48) u64 64),Z6318,(R (R u48 Z2480 48) u64 64),(R (R u48 Z2480 48) u64 64)⟩,⟨(R (R Z3208 u94 94) u128 128),Z7173,(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩,⟨⟨(R u1 Z817 1),Z4684,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u68 Z1863 68),(R Z5505 u91 91),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2704,Z6654,Z2704,Z2704⟩,⟨Z3575,(R (R Z7306 u64 64) u128 128),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3829,(R (R Z7545 u64 64) u128 128),(R u4 Z154 4)⟩,⟨Z1090,Z5164,Z1090,Z1090⟩,⟨Z2221,(R Z5778 u106 106),Z2221,Z2221⟩,⟨Z2898,Z6911,Z2898,Z2898⟩⟩,⟨⟨(R u68 Z373 68),(R (R (R Z4212 u23 23) u87 87) u103 103),(R (R (R Z7740 u64 64) u94 94) u128 128),(R u68 Z373 68)⟩,⟨Z1342,(R (R (R Z5276 u23 23) u87 87) u106 106),Z1342,Z1342⟩,⟨(R u48 Z2360 48),Z6042,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u57 Z3015 57),Z7034,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u78 Z633 78),(R (R Z4516 u103 103) u106 106),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R (R u96 Z1657 96) u128 128),Z5395,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2598,Z6374,Z2598,Z2598⟩,⟨Z3321,Z7196,Z3321,Z3321⟩⟩,⟨⟨Z890,Z4722,Z890,Z890⟩,⟨(R u38 Z1945 38),(R Z5548 u106 106),(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R u53 Z2726 53),(R (R Z6710 u64 64) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3613,(R (R Z7391 u64 64) u128 128),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3866,(R Z7593 u94 94),(R u68 Z171 68)⟩,⟨(R Z1127 u94 94),(R (R Z5194 u23 23) u87 87),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2240,Z5802,Z2240,Z2240⟩,⟨(R u57 Z2926 57),Z6933,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4244 u23 23) u87 87),Z7794,(R u65 Z428 65)⟩,⟨(R Z1419 u32 32),(R (R Z5302 u23 23) u87 87),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2412,(R (R Z6166 u64 64) u128 128),Z2412,Z2412⟩,⟨Z3086,Z7091,Z3086,Z3086⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R Z4558 u106 106),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R (R Z1764 u102 102) u106 106),(R (R Z5421 u91 91) u106 106),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨Z2646,Z6474,Z2646,Z2646⟩,⟨Z3412,(R Z7248 u94 94),Z3412,Z3412⟩⟩,⟨⟨Z941,(R (R Z5069 u23 23) u87 87),Z941,Z941⟩,⟨(R u38 Z2034 38),Z5576,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u117 Z2745 117),(R (R Z6747 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3684,(R (R Z7443 u64 64) u128 128),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3739,(R (R Z7485 u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R u68 Z1002 68),(R Z5100 u91 91),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u121 Z2123 121),(R Z5729 u103 103),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 Z2784 117),(R Z6839 u94 94),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u38 Z244 38),Z4128,Z7661,(R u38 Z244 38)⟩,⟨(R u121 Z1271 121),(R (R (R Z5220 u23 23) u87 87) u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2293 u112 112),Z5853,(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨Z2946,Z6973,Z2946,Z2946⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R (R Z4328 u91 91) u103 103),(R (R Z7829 u64 64) u128 128),(R (R Z545 u79 79) u91 91)⟩,⟨(R Z1495 u94 94),(R Z5326 u91 91),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u48 Z2459 48),Z6250,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7157 u64 64) u128 128),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u15 Z721 15),Z4635,(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u4 Z1834 4),(R Z5484 u91 91),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2689,(R (R Z6598 u64 64) u128 128),Z2689,Z2689⟩,⟨Z3506,(R (R Z7289 u64 64) u128 128),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3787,Z7518,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1056 117),(R Z5148 u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2189,(R Z5759 u106 106),Z2189,Z2189⟩,⟨Z2865,Z6884,Z2865,Z2865⟩⟩,⟨⟨(R u4 Z345 4),Z4188,Z7718,(R u4 Z345 4)⟩,⟨Z1316,(R (R (R Z5263 u23 23) u87 87) u103 103),Z1316,Z1316⟩,⟨Z2344,Z5974,Z2344,Z2344⟩,⟨(R u121 Z2981 121),Z7013,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4382 u106 106),(R (R Z7850 u64 64) u128 128),(R u68 Z586 68)⟩,⟨(R u15 Z1569 15),(R Z5378 u106 106),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6334,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨(R Z3234 u64 64),Z7180,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u65 Z843 65),Z4691,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u53 (R u38 Z1881 38) 53),(R (R Z5532 u103 103) u106 106),(R u53 (R u38 Z1881 38) 53),(R u53 (R u38 Z1881 38) 53)⟩,⟨Z2709,(R (R Z6670 u64 64) u128 128),Z2709,Z2709⟩,⟨Z3583,Z7340,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3835,(R (R Z7560 u64 64) u128 128),(R u68 Z159 68)⟩,⟨Z1101,Z5171,Z1101,Z1101⟩,⟨Z2225,(R Z5782 u106 106),Z2225,Z2225⟩,⟨(R Z2907 u128 128),Z6915,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z384,(R (R Z4223 u23 23) u87 87),(R (R (R Z7753 u64 64) u94 94) u128 128),Z384⟩,⟨Z1350,(R (R Z5282 u23 23) u87 87),Z1350,Z1350⟩,⟨(R (R (R Z2395 u102 102) u106 106) u112 112),(R (R Z6098 u64 64) u128 128),(R (R (R Z2395 u102 102) u106 106) u112 112),(R (R (R Z2395 u102 102) u106 106) u112 112)⟩,⟨(R u121 Z3036 121),Z7042,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z645,(R Z4536 u103 103),Z645,Z645⟩,⟨(R u65 Z1692 65),Z5405,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2606,Z6406,Z2606,Z2606⟩,⟨Z3341,Z7200,Z3341,Z3341⟩⟩,⟨⟨Z903,Z4727,Z903,Z903⟩,⟨(R u38 Z1949 38),Z5553,(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R u53 Z2731 53),Z6717,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3637,(R (R Z7396 u64 64) u128 128),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z175,Z3875,Z7618,Z175⟩,⟨(R (R Z1207 u23 23) u32 32),(R (R Z5200 u23 23) u87 87),(R (R Z1207 u23 23) u32 32),(R (R Z1207 u23 23) u32 32)⟩,⟨Z2245,Z5806,Z2245,Z2245⟩,⟨(R u121 Z2930 121),Z6938,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z440,(R (R Z4250 u23 23) u87 87),Z7803,Z440⟩,⟨(R u96 Z1433 96),(R (R Z5306 u23 23) u87 87),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u15 Z2416 15),Z6178,(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨Z3093,(R (R Z7106 u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R Z4576 u106 106),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨Z1787,(R Z5430 u91 91),Z1787,Z1787⟩,⟨Z2660,(R Z6494 u94 94),Z2660,Z2660⟩,⟨Z3418,Z7259,Z3418,Z3418⟩⟩,⟨⟨(R Z966 u87 87),(R Z5073 u91 91),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u48 Z2050 48),Z5586,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u117 Z2751 117),Z6761,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3710,(R (R (R Z7452 u64 64) u94 94) u128 128),Z3710,Z3710⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34814 ok34814)
