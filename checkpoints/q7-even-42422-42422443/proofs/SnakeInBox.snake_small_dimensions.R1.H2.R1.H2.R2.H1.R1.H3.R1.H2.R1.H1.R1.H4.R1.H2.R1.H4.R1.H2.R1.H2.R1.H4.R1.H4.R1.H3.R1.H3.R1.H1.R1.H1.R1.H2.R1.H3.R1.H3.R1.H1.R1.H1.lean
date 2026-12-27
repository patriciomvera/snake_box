import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s28384 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3424613) (lf 7674737355146901635140) (lf 155653)) (node (lf 3288670247) (lf 1008900880973856812) (lf 3288670247) (lf 3288670247)) (node (lf 42336231399437) (lf 1144039658134306916) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315497005) (lf 1153040261392826382) (lf 7315497005) (lf 7315497005))) (node (node (lf 1646761) (lf 119852807454727) (lf 1646761) (lf 1646761)) (node (lf 8707655931444491223180) (lf 917556) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14698569923) (lf 140752723296278) (lf 14698569923) (lf 14698569923)) (node (lf 8523800631) (lf 1153006177068728342) (lf 8523800631) (lf 8523800631))) (node (node (lf 12013707411) (lf 917509) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730988573316399126) (lf 12483166266) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 17114603727) (lf 1022431477239513148) (lf 17114603727) (lf 17114603727)) (node (lf 141304224751841) (lf 6789149504627947126816) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 33537319477269) (lf 442396) (lf 33537319477269) (lf 33537319477269)) (node (lf 14161584323) (lf 139653010145376) (lf 14161584323) (lf 14161584323)) (node (lf 9076870068535266394278) (lf 96766418878476) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3211569) (lf 1153029267886997542) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1335435) (lf 3375473) (lf 1335435) (lf 1335435)) (node (lf 12416589993) (lf 138550008840236) (lf 12416589993) (lf 12416589993)) (node (lf 1062963875027697804) (lf 1022425976460066828) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 8523735087) (lf 6493974571253223391252) (lf 8523735087) (lf 8523735087))) (node (node (lf 1155085) (lf 11678031918) (lf 1155085) (lf 1155085)) (node (lf 105015240155279) (lf 1035953265466703924) (lf 105015240155279) (lf 105015240155279)) (node (lf 12618104419557713788998) (lf 1022425977802244128) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 141303956299993) (lf 6936768487716607623190) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 10256777027746147745798) (lf 1026932874152804428) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 34638710399019) (lf 963872582355566650) (lf 34638710399019) (lf 34638710399019)) (node (lf 193520556769360) (lf 15235416144) (lf 193520556769360) (lf 193520556769360)) (node (lf 3260681) (lf 7674701306558673305632) (lf 3260681) (lf 3260681))) (node (node (lf 12819030159) (lf 13825064988) (lf 12819030159) (lf 12819030159)) (node (lf 56630687948871) (lf 8412643151291691417676) (lf 56630687948871) (lf 56630687948871)) (node (lf 66527500738601) (lf 8560226075896518934540) (lf 66527500738601) (lf 66527500738601)) (node (lf 3522875) (lf 104465416306736) (lf 3522875) (lf 3522875)))) (node (node (node (lf 188423) (lf 3424633) (lf 188423) (lf 188423)) (node (lf 12550758539) (lf 123156980039726) (lf 12550758539) (lf 12550758539)) (node (lf 8781587041621250719886) (lf 936826794463068174) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 974965) (lf 1153012774004375572) (lf 974965) (lf 974965))) (node (node (lf 9731956875) (lf 112159112134710) (lf 9731956875) (lf 9731956875)) (node (lf 11216124826914660876304) (lf 15301640246) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 66526963769431) (lf 1022413883576811558) (lf 66526963769431) (lf 66526963769431)) (node (lf 1007675) (lf 1153035863883120662) (lf 1007675) (lf 1007675))) (node (node (lf 10268893333) (lf 1135026961791287386) (lf 10268893333) (lf 10268893333)) (node (lf 9224227823600260169882) (lf 136353133035596) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1859683) (lf 78074720927756) (lf 1859683) (lf 1859683)) (node (lf 3277077) (lf 1153049058693939232) (lf 3277077) (lf 3277077))) (node (node (lf 12013838499) (lf 113257214492700) (lf 12013838499) (lf 12013838499)) (node (lf 7047028805) (lf 9298167932724164952142) (lf 7047028805) (lf 7047028805)) (node (lf 892971) (lf 1153003977508569102) (lf 892971) (lf 892971)) (node (lf 3490125) (lf 1153025970560024632) (lf 3490125) (lf 3490125)))) (node (node (node (lf 598041) (lf 3473791) (lf 598041) (lf 598041)) (node (lf 97318390292621) (lf 1035923579323858990) (lf 97318390292621) (lf 97318390292621)) (node (lf 123709085573325) (lf 1022431474555158548) (lf 123709085573325) (lf 123709085573325)) (node (lf 1859795) (lf 103364025614356) (lf 1859795) (lf 1859795))) (node (node (lf 9731956877) (lf 14362001415) (lf 9731956877) (lf 9731956877)) (node (lf 33538661834789) (lf 1035951066443415606) (lf 33538661834789) (lf 33538661834789)) (node (lf 16711884953) (lf 1022435874480783408) (lf 16711884953) (lf 16711884953)) (node (lf 1720444884832141422) (lf 1153024869035114522) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 10404224881745549475850) (lf 918829986595848220) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 16912982188) (lf 14362214486) (lf 16912982188) (lf 16912982188)) (node (lf 130307497435301) (lf 6125039685380314759180) (lf 130307497435301) (lf 130307497435301)) (node (lf 3178789) (lf 7674701308757696561188) (lf 3178789) (lf 3178789))) (node (node (lf 1026915284316102788) (lf 1035953265466703900) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 5167996995) (lf 9298167939321234718810) (lf 5167996995) (lf 5167996995)) (node (lf 1958059) (lf 1153012773601722382) (lf 1958059) (lf 1958059)) (node (lf 3277145) (lf 7674737350748855124028) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 286731) (lf 3408231) (lf 114362497499206) (lf 286731)) (node (lf 3825541157) (lf 1008900880973873196) (lf 3825541157) (lf 3825541157)) (node (lf 100344827885064449117683724) (lf 9298276032309361573990) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16980484301) (lf 6789077440436839301140) (lf 16980484301) (lf 16980484301))) (node (node (lf 1812045835) (lf 136347495137285) (lf 1812045835) (lf 1812045835)) (node (lf 1433647) (lf 927853678659469364) (lf 1433647) (lf 1433647)) (node (lf 14161584277) (lf 1022425977399590938) (lf 14161584277) (lf 14161584277)) (node (lf 17114800375) (lf 7674566193072293806102) (lf 17114800375) (lf 17114800375))) (node (node (lf 14161207443) (lf 16643981317) (lf 14161207443) (lf 14161207443)) (node (lf 66524279136309) (lf 7600977394952135344186) (lf 66524279136309) (lf 66524279136309)) (node (lf 17114554583) (lf 140754334220348) (lf 17114554583) (lf 17114554583)) (node (lf 141304291885280) (lf 7305703374689027883040) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 10478020867438799912972) (lf 123151745204252) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 1613893) (lf 138553766936676) (lf 1613893) (lf 1613893)) (node (lf 1908841) (lf 8560117989505461846028) (lf 1908841) (lf 1908841)) (node (lf 3424565) (lf 6936804530807277813808) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597603) (lf 3482023) (lf 1597603) (lf 1597603)) (node (lf 3154485291) (lf 9150548925446248644652) (lf 3154485291) (lf 3154485291)) (node (lf 44535523106831) (lf 1044959917515800588) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040911023) (lf 87970862596116) (lf 16040911023) (lf 16040911023))) (node (node (lf 81000834017446539126980612) (lf 1026916381478387758) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8781505959783715651750) (lf 126451354222644) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14564384979) (lf 1044959918857977888) (lf 14564384979) (lf 14564384979)) (node (lf 141303956185305) (lf 6936804516513626652694) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 963853893275631750) (lf 963883579015348302) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 94905178124558541550600218) (lf 1008908578629353530) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1585320401054597152) (lf 15235481688) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3195149) (lf 7305793446681575456800) (lf 3195149) (lf 3195149))) (node (node (lf 855771900466610318) (lf 15301640220) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 7896134315035445444742) (lf 8412724216084984234060) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136904835916005) (lf 17181016076) (lf 136904835916005) (lf 136904835916005)) (node (lf 3195205) (lf 108863462883376) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1237127) (lf 3219847) (lf 1237127) (lf 1237127)) (node (lf 33538124898341) (lf 136351119769646) (lf 33538124898341) (lf 33538124898341)) (node (lf 62127843434569) (lf 1044959917650018318) (lf 62127843434569) (lf 62127843434569)) (node (lf 974947) (lf 7674638249566820237332) (lf 974947) (lf 974947))) (node (node (lf 7600842263877932630150) (lf 8926396470) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 797232803100295312) (lf 16912449590) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 12691900403601495359512) (lf 1022425978204897318) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2056379) (lf 87971265249306) (lf 2056379) (lf 2056379))) (node (node (lf 10805780629) (lf 123154362925152) (lf 10805780629) (lf 10805780629)) (node (lf 68723570860085) (lf 119860592590926) (lf 68723570860085) (lf 68723570860085)) (node (lf 811043) (lf 6051198665889813790732) (lf 811043) (lf 811043)) (node (lf 3227927) (lf 7231916400593078714404) (lf 3227927) (lf 3227927))) (node (node (lf 1351717) (lf 1117010363385823260) (lf 1351717) (lf 1351717)) (node (lf 13490512069) (lf 9150621001731984375886) (lf 13490512069) (lf 13490512069)) (node (lf 909355) (lf 84671925010446) (lf 909355) (lf 909355)) (node (lf 3457359) (lf 8560226100085774745656) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1253511) (lf 113258757996549) (lf 1253511) (lf 1253511)) (node (lf 103915728511141) (lf 125351036895284) (lf 103915728511141) (lf 103915728511141)) (node (lf 1008921229322190992) (lf 140752723279892) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 8389599349) (lf 1153025968144105492) (lf 8389599349) (lf 8389599349))) (node (node (lf 10805715085) (lf 14630469639) (lf 10805715085) (lf 10805715085)) (node (lf 33538661720085) (lf 1035953265466703926) (lf 33538661720085) (lf 33538661720085)) (node (lf 1558312547387064346) (lf 140752723509296) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 14093884496544902529086) (lf 114359544709146) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14698111115) (lf 1008901980485435420) (lf 14698111115) (lf 14698111115)) (node (lf 69823216705583) (lf 123159932829786) (lf 69823216705583) (lf 69823216705583)) (node (lf 1044961022799544484) (lf 7674566187574735667212) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3162407) (lf 17181212708) (lf 3162407) (lf 3162407))) (node (node (lf 88859811084653856798556166) (lf 126451354222620) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6107521091) (lf 1026943867859796064) (lf 6107521091) (lf 6107521091)) (node (lf 1663147) (lf 8560081961807954444302) (lf 1663147) (lf 1663147)) (node (lf 3440987) (lf 8560226102284798001212) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1138821) (lf 3260777) (lf 1153049061244076102) (lf 1138821)) (node (lf 7046897705) (lf 113261241024556) (lf 7046897705) (lf 7046897705)) (node (lf 114912724082885) (lf 1022399588180606988) (lf 114912724082885) (lf 114912724082885)) (node (lf 7584211047) (lf 82473304375316) (lf 7584211047) (lf 7584211047))) (node (node (lf 11476770955) (lf 11543085061) (lf 11476770955) (lf 11476770955)) (node (lf 26941189316623) (lf 1135020364117164084) (lf 26941189316623) (lf 26941189316623)) (node (lf 118761350267028) (lf 1044959918455324698) (lf 118761350267028) (lf 118761350267028)) (node (lf 17114783959) (lf 6789140491931134230550) (lf 17114783959) (lf 17114783959))) (node (node (lf 1220629) (lf 16912449543) (lf 1220629) (lf 1220629)) (node (lf 11511308765289750265880) (lf 9371864826031473524794) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 2089179) (lf 15235317828) (lf 2089179) (lf 2089179)) (node (lf 3260675) (lf 8560081971703559094304) (lf 3260675) (lf 3260675))) (node (node (lf 12819112079) (lf 136347495350300) (lf 12819112079) (lf 12819112079)) (node (lf 13758931139) (lf 138553901154406) (lf 13758931139) (lf 13758931139)) (node (lf 57731273498665) (lf 104463000387596) (lf 57731273498665) (lf 57731273498665)) (node (lf 3227961) (lf 8560118009296671146032) (lf 3227961) (lf 3227961)))) (node (node (node (lf 303109) (lf 3391859) (lf 303109) (lf 303109)) (node (lf 11745468587) (lf 1008901980485500974) (lf 11745468587) (lf 11745468587)) (node (lf 12322920481182758518798) (lf 1022401787338113038) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 1144045712428351662) (lf 6936714443421567451156) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 112711552868493) (lf 1089588) (lf 112711552868493) (lf 112711552868493)) (node (lf 8781505959233624260750) (lf 136347495825460) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 119311441649815) (lf 1022418281489170468) (lf 119311441649815) (lf 119311441649815)) (node (lf 1153058410315186392) (lf 1153022669743390742) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 3825410071) (lf 1026938371710943318) (lf 3825410071) (lf 3825410071)) (node (lf 105016045559963) (lf 9372062984415078187066) (lf 105016045559963) (lf 105016045559963)) (node (lf 17248821457) (lf 2097403) (lf 17248821457) (lf 17248821457)) (node (lf 3162383) (lf 8560181050895361425440) (lf 3162383) (lf 3162383))) (node (node (lf 1297054836503805968) (lf 16912449564) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 8486466157489704943750) (lf 8486529206778466173004) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1117020816129425608) (lf 7010429358823966933006) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3162439) (lf 118759067680816) (lf 3162439) (lf 3162439)))) (node (node (node (lf 204807) (lf 3441021) (lf 204807) (lf 204807)) (node (lf 33538124849165) (lf 8265060175009817395246) (lf 33538124849165) (lf 33538124849165)) (node (lf 62128917192781) (lf 1022401787740766228) (lf 62128917192781) (lf 62128917192781)) (node (lf 811059) (lf 6936804515414115024916) (lf 811059) (lf 811059))) (node (node (lf 3288473615) (lf 13690830853) (lf 3288473615) (lf 3288473615)) (node (lf 1466419) (lf 963883575726948406) (lf 1466419) (lf 1466419)) (node (lf 16711885015) (lf 15235072038) (lf 16711885015) (lf 16711885015)) (node (lf 1711436586065690684) (lf 7010510430214329516058) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 14563942553) (lf 125353251962980) (lf 14563942553) (lf 14563942553)) (node (lf 33538661785629) (lf 13825343566) (lf 33538661785629) (lf 33538661785629)) (node (lf 1859747) (lf 8559955859918876213260) (lf 1859747) (lf 1859747)) (node (lf 3162395) (lf 1153018272636338212) (lf 3162395) (lf 3162395))) (node (node (lf 88253503491431971867082756) (lf 1035947767908483100) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14027399365) (lf 8486511197877514797142) (lf 14027399365) (lf 14027399365)) (node (lf 109412288176133264657432618) (lf 87970459942926) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3244369) (lf 127555697705016) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1253509) (lf 95666437472284) (lf 1253509) (lf 1253509)) (node (lf 130304812916909) (lf 1008908577555300404) (lf 130304812916909) (lf 130304812916909)) (node (lf 6107619411) (lf 1022408384944848918) (lf 6107619411) (lf 6107619411)) (node (lf 8389566517) (lf 1153030366190682132) (lf 8389566517) (lf 8389566517))) (node (node (lf 14027071633) (lf 15033171975) (lf 14027071633) (lf 14027071633)) (node (lf 34638441930791) (lf 1144052852273938486) (lf 34638441930791) (lf 34638441930791)) (node (lf 1126020317460381850) (lf 1022431476971077688) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 17249067199) (lf 1153040262198132762) (lf 17249067199) (lf 17249067199))) (node (node (lf 981886983751221386) (lf 113254932578332) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 140200551866543) (lf 136354072559706) (lf 140200551866543) (lf 140200551866543)) (node (lf 108203214782563847118798918) (lf 6493992581253686394892) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3309863) (lf 6936804525309719674918) (lf 3309863) (lf 3309863))) (node (node (lf 127005338427555) (lf 1135043453861691420) (lf 127005338427555) (lf 127005338427555)) (node (lf 13758980235) (lf 9298194964217533874272) (lf 13758980235) (lf 13758980235)) (node (lf 8389533805) (lf 103363622961166) (lf 8389533805) (lf 8389533805)) (node (lf 3318163) (lf 7674728344649111994430) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1138823) (lf 3391851) (lf 1153049061915164752) (lf 1138823)) (node (lf 15637749927) (lf 125355869110316) (lf 15637749927) (lf 15637749927)) (node (lf 130305886822541) (lf 1022408384273760268) (lf 130305886822541) (lf 130305886822541)) (node (lf 8523735143) (lf 6936669407425293664276) (lf 8523735143) (lf 8523735143))) (node (node (lf 13624270987) (lf 981879285692973100) (lf 13624270987) (lf 13624270987)) (node (lf 91277957943850287122169894) (lf 1035951066443415604) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 48934106587207) (lf 1022413883174158368) (lf 48934106587207) (lf 48934106587207)) (node (lf 13872496543863466164312) (lf 7305658333195195957270) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10182836929063844724740) (lf 17046757502) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 16644513944) (lf 927843785336537146) (lf 16644513944) (lf 16644513944)) (node (lf 2089167) (lf 15235334214) (lf 2089167) (lf 2089167)) (node (lf 3383707) (lf 101165807632416) (lf 3383707) (lf 3383707))) (node (node (lf 1269911) (lf 1026922976333217820) (lf 1269911) (lf 1269911)) (node (lf 15369609413) (lf 17046683760) (lf 15369609413) (lf 15369609413)) (node (lf 66527500754985) (lf 8560172032700990390284) (lf 66527500754985) (lf 66527500754985)) (node (lf 3391803) (lf 103365904662576) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1351813) (lf 3539315) (lf 1351813) (lf 1351813)) (node (lf 11745452195) (lf 112161863598126) (lf 11745452195) (lf 11745452195)) (node (lf 14027448463) (lf 1022413881966198798) (lf 14027448463) (lf 14027448463)) (node (lf 13577312605488510992464) (lf 8560027921910960783380) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 918828891648401540) (lf 126452897726516) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 62125695688721) (lf 13825065014) (lf 62125695688721) (lf 62125695688721)) (node (lf 135804116066455) (lf 972867686110003236) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153058409375531192) (lf 7674728322658879438870) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 5972893717) (lf 1008926172224684122) (lf 5972893717) (lf 5972893717)) (node (lf 9224227824150620029098) (lf 123158993305676) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123709622460577) (lf 6124958620587021942796) (lf 123709622460577) (lf 123709622460577)) (node (lf 3293455) (lf 118757993938976) (lf 3293455) (lf 3293455))) (node (node (lf 123156108083344) (lf 1035940071326973980) (lf 123156108083344) (lf 123156108083344)) (node (lf 5973286983) (lf 8043744299713359953998) (lf 5973286983) (lf 5973286983)) (node (lf 1117020816129196200) (lf 8559955861018387841038) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3375437) (lf 7674692312553558081592) (lf 3375437) (lf 3375437)))) (node (node (node (lf 598021) (lf 3359103) (lf 598021) (lf 598021)) (node (lf 90673421238057828838834188) (lf 8486511175887282241582) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 101553310987325458780586000) (lf 1022413882368851988) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023635) (lf 8560117993903508357140) (lf 2023635) (lf 2023635))) (node (node (lf 5435957261) (lf 13825064967) (lf 5435957261) (lf 5435957261)) (node (lf 12550824099) (lf 1008923970718318646) (lf 12550824099) (lf 12550824099)) (node (lf 15101272265) (lf 1022418282294476848) (lf 15101272265) (lf 15101272265)) (node (lf 1153060609606910140) (lf 1153018271965249562) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 32437539397643) (lf 1144050653720461432) (lf 32437539397643) (lf 32437539397643)) (node (lf 139100906021037) (lf 119861129461846) (lf 139100906021037) (lf 139100906021037)) (node (lf 107598678076773038304280612) (lf 1153003977374351372) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3178785) (lf 7010609514903689986084) (lf 3178785) (lf 3178785))) (node (node (lf 774711505958748292) (lf 1035951066443415580) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 15638077641) (lf 8486529212276024311894) (lf 15638077641) (lf 15638077641)) (node (lf 1941707) (lf 1153011674090078222) (lf 1941707) (lf 1941707)) (node (lf 3473751) (lf 104466221613116) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1384593) (lf 229383) (lf 1384593) (lf 1384593)) (node (lf 130303739076749) (lf 14630469684) (lf 130303739076749) (lf 130303739076749)) (node (lf 1794259) (lf 1022431474689376278) (lf 1794259) (lf 1794259)) (node (lf 8121147479) (lf 127553281785876) (lf 8121147479) (lf 8121147479))) (node (node (lf 1812111379) (lf 15301640199) (lf 1812111379) (lf 1812111379)) (node (lf 34638307581975) (lf 119859250413626) (lf 34638307581975) (lf 34638307581975)) (node (lf 1843419) (lf 1044959920468590648) (lf 1843419) (lf 1843419)) (node (lf 9445881521099734106302) (lf 6789140497428692369440) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 15944730714125) (lf 125351036878876) (lf 15944730714125) (lf 15944730714125)) (node (lf 4765294659) (lf 126458870415456) (lf 4765294659) (lf 4765294659)) (node (lf 128108608413863) (lf 7010510422517748121612) (lf 128108608413863) (lf 128108608413863)) (node (lf 3506477) (lf 103365233573926) (lf 3506477) (lf 3506477))) (node (node (lf 1035923583082487942) (lf 11543150636) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14698504387) (lf 9372081019704308629600) (lf 14698504387) (lf 14698504387)) (node (lf 7315693645) (lf 1153030365788028942) (lf 7315693645) (lf 7315693645)) (node (lf 3490145) (lf 114361960628286) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 155655) (lf 3457381) (lf 8560181070686570725444) (lf 155655)) (node (lf 3825541159) (lf 1035922479140732972) (lf 3825541159) (lf 3825541159)) (node (lf 44535388872717) (lf 9298276031209849946212) (lf 44535388872717) (lf 44535388872717)) (node (lf 16980484325) (lf 17181032462) (lf 16980484325) (lf 16980484325))) (node (node (lf 7379454317793767374980) (lf 125351036682247) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 8707709976289488486540) (lf 16643981364) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14698569875) (lf 1022407285701640218) (lf 14698569875) (lf 14698569875)) (node (lf 7986798679) (lf 6051252714582900473878) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161191059) (lf 1089648) (lf 14161191059) (lf 14161191059)) (node (lf 1515577) (lf 136351925076026) (lf 1515577) (lf 1515577)) (node (lf 1843407) (lf 15235252284) (lf 1843407) (lf 1843407)) (node (lf 1157564759124410592) (lf 7305658338692754096160) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 33537319477261) (lf 113254932594716) (lf 33537319477261) (lf 33537319477261)) (node (lf 13624729795) (lf 126459138850916) (lf 13624729795) (lf 13624729795)) (node (lf 8781695141208057757862) (lf 1153018271025725452) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3244337) (lf 114360350015526) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1597579) (lf 3408241) (lf 1597579) (lf 1597579)) (node (lf 15637815465) (lf 139649520484396) (lf 15637815465) (lf 15637815465)) (node (lf 1062962225558880396) (lf 1022431474018287628) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7449731119) (lf 6789122476433113088020) (lf 7449731119) (lf 7449731119))) (node (node (lf 42334217805837) (lf 11677319175) (lf 42334217805837) (lf 42334217805837)) (node (lf 105015105872015) (lf 125351842578484) (lf 105015105872015) (lf 105015105872015)) (node (lf 12618104419557713788950) (lf 1022431475360464928) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 141303956299961) (lf 7674638250666331865110) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 84023517546404981246148614) (lf 112159112429644) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 34638710399003) (lf 9150548933142830039098) (lf 34638710399003) (lf 34638710399003)) (node (lf 1585320401054597152) (lf 1044959922079203408) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3293449) (lf 104464342564896) (lf 3293449) (lf 3293449))) (node (node (lf 1237135) (lf 14362001436) (lf 1237135) (lf 1237135)) (node (lf 98530627489893313900199942) (lf 9150512914241415659596) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66528037642313) (lf 1153035863212032012) (lf 66528037642313) (lf 66528037642313)) (node (lf 3244351) (lf 8560145030894435418160) (lf 3244351) (lf 3244351)))) (node (node (node (lf 319495) (lf 3449251) (lf 319495) (lf 319495)) (node (lf 1417261) (lf 125356003328046) (lf 1417261) (lf 1417261)) (node (lf 1712209) (lf 1022431474152505358) (lf 1712209) (lf 1712209)) (node (lf 958563) (lf 6789194534027151147028) (lf 958563) (lf 958563))) (node (node (lf 96216999387275) (lf 117656670355510) (lf 96216999387275) (lf 96216999387275)) (node (lf 97318524526761) (lf 15435874358) (lf 97318524526761) (lf 97318524526761)) (node (lf 53332287348761) (lf 1022418281623388198) (lf 53332287348761) (lf 53332287348761)) (node (lf 2072827) (lf 17181098006) (lf 2072827) (lf 2072827))) (node (node (lf 10805780631) (lf 1026943869269082208) (lf 10805780631) (lf 10805780631)) (node (lf 1548349) (lf 138552156323916) (lf 1548349) (lf 1548349)) (node (lf 827491) (lf 1152999579327774732) (lf 827491) (lf 827491)) (node (lf 3293461) (lf 6936723459416915230756) (lf 3293461) (lf 3293461))) (node (node (lf 11476983971) (lf 1117005965339246620) (lf 11476983971) (lf 11476983971)) (node (lf 5973352521) (lf 9371954909019137376334) (lf 5973352521) (lf 5973352521)) (node (lf 909411) (lf 6125012664882062114830) (lf 909411) (lf 909411)) (node (lf 3359055) (lf 7674728341350577111096) (lf 3359055) (lf 3359055)))) (node (node (node (lf 598057) (lf 3506559) (lf 598057) (lf 598057)) (node (lf 103915460059301) (lf 9372080992216517935150) (lf 103915460059301) (lf 103915460059301)) (node (lf 1008921229322191048) (lf 1022435872601735188) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1859763) (lf 8560136008302017871892) (lf 1859763) (lf 1859763))) (node (node (lf 10805715087) (lf 14362402902) (lf 10805715087) (lf 10805715087)) (node (lf 33538930286629) (lf 123152819290166) (lf 33538930286629) (lf 33538930286629)) (node (lf 9150593986187843141784) (lf 11811971120) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 14093884496544902529086) (lf 104463939911706) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12550627475) (lf 927837185984806940) (lf 12550627475) (lf 12550627475)) (node (lf 1564735) (lf 136353804124246) (lf 1564735) (lf 1564735)) (node (lf 1062977070778040516) (lf 6493974566855176880140) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3195173) (lf 8560226089090658467876) (lf 3195173) (lf 3195173))) (node (node (lf 1368103) (lf 125351842578460) (lf 1368103) (lf 1368103)) (node (lf 6107537483) (lf 9371954915616207143002) (lf 6107537483) (lf 6107537483)) (node (lf 1859787) (lf 7010555459613533536270) (lf 1859787) (lf 1859787)) (node (lf 3342681) (lf 108864268189756) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 548875) (lf 3424615) (lf 8560226107782356140102) (lf 548875)) (node (lf 7046766629) (lf 102266124582956) (lf 7046766629) (lf 7046766629)) (node (lf 12249124497688531386380) (lf 9372063008604333998182) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16980484269) (lf 6936651393026784149524) (lf 16980484269) (lf 16980484269))) (node (node (lf 1812062219) (lf 136348368306204) (lf 1812062219) (lf 1812062219)) (node (lf 26941189349415) (lf 1008918473160097844) (lf 26941189349415) (lf 26941189349415)) (node (lf 14564237461) (lf 1022431474957811738) (lf 14564237461) (lf 14564237461)) (node (lf 16712130791) (lf 87970996813846) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013756563) (lf 16644087928) (lf 12013756563) (lf 12013756563)) (node (lf 66524279136297) (lf 7896125300132025040954) (lf 66524279136297) (lf 66524279136297)) (node (lf 1794263) (lf 1022431477373730878) (lf 1794263) (lf 1794263)) (node (lf 141304291852512) (lf 7674638256163890004000) (lf 141304291852512) (lf 141304291852512))) (node (node (lf 1319067) (lf 125351036895260) (lf 1319067) (lf 1319067)) (node (lf 55530505183301) (lf 139653278580836) (lf 55530505183301) (lf 55530505183301)) (node (lf 62129454243941) (lf 1153022669072302092) (lf 62129454243941) (lf 62129454243941)) (node (lf 3473717) (lf 7674674293757002055728) (lf 3473717) (lf 3473717)))) (node (node (node (lf 7158066364012550996100) (lf 3506545) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3959791659) (lf 9298167914032467279916) (lf 3959791659) (lf 3959791659)) (node (lf 12322920481182758551622) (lf 140752723214348) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 17114718415) (lf 8560009907512451268628) (lf 17114718415) (lf 17114718415))) (node (node (lf 81000834017453136398098436) (lf 95666438012974) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 8781442908838841073806) (lf 1117019159478976564) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14564384967) (lf 140752723378208) (lf 14564384967) (lf 14564384967)) (node (lf 141303956185273) (lf 7674674279463350894614) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1253401) (lf 981902375437156438) (lf 1253401) (lf 1253401)) (node (lf 94905178115550791936065562) (lf 9298167921729048674362) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 15101272273) (lf 1044959922616074328) (lf 15101272273) (lf 15101272273)) (node (lf 3244301) (lf 7674728328156437577760) (lf 3244301) (lf 3244301))) (node (node (lf 1318945) (lf 15435874332) (lf 1318945) (lf 1318945)) (node (lf 8486430125394151096454) (lf 1008918474234003532) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136904835915945) (lf 1153049057351761932) (lf 136904835915945) (lf 136904835915945)) (node (lf 3227973) (lf 114361021104176) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1368199) (lf 3375485) (lf 1368199) (lf 1368199)) (node (lf 33538393350181) (lf 138550143057966) (lf 33538393350181) (lf 33538393350181)) (node (lf 62128917192783) (lf 140752723230734) (lf 62128917192783) (lf 62128917192783)) (node (lf 974931) (lf 96766955749396) (lf 974931) (lf 974931))) (node (node (lf 1187857) (lf 138547391594550) (lf 1187857) (lf 1187857)) (node (lf 97318457409680) (lf 17046683702) (lf 97318457409680) (lf 97318457409680)) (node (lf 12691900407449987383320) (lf 936839988602601510) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 1711436586065756268) (lf 8560009910810986151962) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 12416393365) (lf 1135030260460388448) (lf 12416393365) (lf 12416393365)) (node (lf 33539064438813) (lf 123159127523406) (lf 33539064438813) (lf 33539064438813)) (node (lf 1876195) (lf 6936642381429482881036) (lf 1876195) (lf 1876195)) (node (lf 3277079) (lf 7674638258362913259556) (lf 3277079) (lf 3277079))) (node (node (lf 29140078338083) (lf 1135024762163740700) (lf 29140078338083) (lf 29140078338083)) (node (lf 14027399367) (lf 9371981930616901648462) (lf 14027399367) (lf 14027399367)) (node (lf 811083) (lf 6493974567954688507918) (lf 811083) (lf 811083)) (node (lf 3490127) (lf 1153035866164822072) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1384583) (lf 125353386082309) (lf 1384583) (lf 1384583)) (node (lf 97318390243469) (lf 126450682740788) (lf 97318390243469) (lf 97318390243469)) (node (lf 1008921229322158224) (lf 1022401787874983958) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 8121131109) (lf 107762072190996) (lf 8121131109) (lf 8121131109))) (node (node (lf 11879456909) (lf 14630838362) (lf 11879456909) (lf 11879456909)) (node (lf 93091568025198314593337380) (lf 1117018059967332406) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1558312547386998810) (lf 1022420481854636088) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 17249067255) (lf 8560226083593100328986) (lf 17249067255) (lf 17249067255))) (node (node (lf 14698373275) (lf 1035923578652311580) (lf 14698373275) (lf 14698373275)) (node (lf 69823216672815) (lf 125358956118106) (lf 69823216672815) (lf 69823216672815)) (node (lf 1062975421309026468) (lf 87970325725196) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3211559) (lf 6789194543922755797030) (lf 3211559) (lf 3211559))) (node (node (lf 88859811120682653817520134) (lf 1117019159478976540) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13893214411) (lf 9298185957018279116896) (lf 13893214411) (lf 13893214411)) (node (lf 9224444023323630321834) (lf 8560117990604973473806) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3473755) (lf 1153035866433257532) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1204357) (lf 3309929) (lf 118761215164496) (lf 1204357)) (node (lf 11342766245) (lf 117659287601196) (lf 11342766245) (lf 11342766245)) (node (lf 112713566560397) (lf 1022401787203895308) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523751535) (lf 8559964871516177481748) (lf 8523751535) (lf 8523751535))) (node (node (lf 13624254603) (lf 11543814188) (lf 13624254603) (lf 13624254603)) (node (lf 34637904994319) (lf 1135024762163740724) (lf 34637904994319) (lf 34637904994319)) (node (lf 14094467220) (lf 140752723329050) (lf 14094467220) (lf 14094467220)) (node (lf 1144050661371723990) (lf 6936714444521079078934) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 29139004465171) (lf 17046683653) (lf 29139004465171) (lf 29139004465171)) (node (lf 11511308765289616048152) (lf 7896134307331279798330) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 17114521807) (lf 140752723673156) (lf 17114521807) (lf 17114521807)) (node (lf 3326211) (lf 1153018272367902752) (lf 3326211) (lf 3326211))) (node (node (lf 1319055) (lf 138546787041308) (lf 1319055) (lf 1319055)) (node (lf 125907840311491) (lf 139653412798566) (lf 125907840311491) (lf 125907840311491)) (node (lf 66528037642343) (lf 1153025967607234572) (lf 66528037642343) (lf 66528037642343)) (node (lf 3277113) (lf 1153022671488221232) (lf 3277113) (lf 3277113)))) (node (node (node (lf 565253) (lf 3424627) (lf 565253) (lf 565253)) (node (lf 11611234467) (lf 1135002771930923054) (lf 11611234467) (lf 11611234467)) (node (lf 12322920480632667160590) (lf 1022405085873045518) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 62129722695761) (lf 7231862348601457147924) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 774698310208405636) (lf 112159112134708) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1450033) (lf 12482723894) (lf 1450033) (lf 1450033)) (node (lf 118211661586583) (lf 1022420480512458788) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153058410315186360) (lf 1153024868766679062) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 5972893719) (lf 1035945570965700694) (lf 5972893719) (lf 5972893719)) (node (lf 103916399648939) (lf 113263388508236) (lf 103916399648939) (lf 103916399648939)) (node (lf 15101206689) (lf 140753059471464) (lf 15101206689) (lf 15101206689)) (node (lf 3211535) (lf 114359947362336) (lf 3211535) (lf 3211535))) (node (node (lf 10625756950164750401552) (lf 17046683676) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1646665) (lf 9150611993433217990732) (lf 1646665) (lf 1646665)) (node (lf 1117020816129425576) (lf 7231790287708884205582) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3211591) (lf 127555160834096) (lf 3211591) (lf 3211591)))) (node (node (node (lf 335879) (lf 3473789) (lf 335879) (lf 335879)) (node (lf 90671650296583557193433100) (lf 8265069182209072152622) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 62127843418129) (lf 1022405086275698708) (lf 62127843418129) (lf 62127843418129)) (node (lf 679987) (lf 7305739396888977145876) (lf 679987) (lf 679987))) (node (node (lf 5435957263) (lf 13691297868) (lf 5435957263) (lf 5435957263)) (node (lf 3691421747) (lf 981897974504865846) (lf 3691421747) (lf 3691421747)) (node (lf 14564384921) (lf 1044959919260631078) (lf 14564384921) (lf 14564384921)) (node (lf 14020088513050675347516) (lf 6789194537325686030362) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14564139161) (lf 1135032459349426276) (lf 14564139161) (lf 14564139161)) (node (lf 68723570810925) (lf 136353267253326) (lf 68723570810925) (lf 68723570810925)) (node (lf 1876069) (lf 1153002877862707212) (lf 1876069) (lf 1876069)) (node (lf 3277083) (lf 6936804524210208047140) (lf 3277083) (lf 3277083))) (node (node (lf 88255274378863047984037892) (lf 1117012562409111580) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14564270277) (lf 1008923971792142422) (lf 14564270277) (lf 14564270277)) (node (lf 1958125) (lf 1153009475066789902) (lf 1958125) (lf 1958125)) (node (lf 3342673) (lf 17181376568) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1384581) (lf 95666571690012) (lf 1384581) (lf 1384581)) (node (lf 130304007577741) (lf 13690830900) (lf 130304007577741) (lf 130304007577741)) (node (lf 6107586627) (lf 1022418280549646358) (lf 6107586627) (lf 6107586627)) (node (lf 7852564533) (lf 114359142055956) (lf 7852564533) (lf 7852564533))) (node (node (lf 14027202705) (lf 15033491552) (lf 14027202705) (lf 14027202705)) (node (lf 34638441930775) (lf 112162668904506) (lf 34638441930775) (lf 34638441930775)) (node (lf 15101288663) (lf 1022435875017654328) (lf 15101288663) (lf 15101288663)) (node (lf 17114783983) (lf 127553684439066) (lf 17114783983) (lf 17114783983))) (node (node (lf 18143888236565) (lf 117653515960348) (lf 18143888236565) (lf 18143888236565)) (node (lf 17114325179) (lf 138553095848026) (lf 17114325179) (lf 17114325179)) (node (lf 108203214782563847118798886) (lf 6936714439023520940044) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3375405) (lf 7674674288259443916838) (lf 3375405) (lf 3375405))) (node (node (lf 783718705347707014) (lf 1144050653250650140) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 13893198019) (lf 9371981940512506298464) (lf 13893198019) (lf 13893198019)) (node (lf 7584194637) (lf 1153024868229808142) (lf 7584194637) (lf 7584194637)) (node (lf 3375457) (lf 107764890763326) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1204359) (lf 3457387) (lf 17181638744) (lf 1204359)) (node (lf 11879653541) (lf 126455380754476) (lf 11879653541) (lf 11879653541)) (node (lf 1062963875027697860) (lf 1022413881831981068) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 7449927759) (lf 84672327663636) (lf 7449927759) (lf 7449927759))) (node (node (lf 11476885643) (lf 1026915281966759980) (lf 11476885643) (lf 11476885643)) (node (lf 97318524510351) (lf 123152819290164) (lf 97318524510351) (lf 97318524510351)) (node (lf 48934106587159) (lf 1022418281220735008) (lf 48934106587159) (lf 48934106587159)) (node (lf 13872496543863466164280) (lf 7674593214670058078230) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10182836931263069331460) (lf 927853682350473292) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 136351858360472) (lf 8043744288718243676218) (lf 136351858360472) (lf 136351858360472)) (node (lf 1144037465285902542) (lf 1044959921408114758) (lf 1144037465285902542) (lf 1144037465285902542)) (node (lf 3178761) (lf 8560118000500578123808) (lf 3178761) (lf 3178761))) (node (node (lf 12819062927) (lf 1135009369000722460) (lf 12819062927) (lf 12819062927)) (node (lf 8412634141899923931268) (lf 138555109113976) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66528037642341) (lf 108861046964236) (lf 66528037642341) (lf 66528037642341)) (node (lf 3440955) (lf 8560136023695180660784) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1613957) (lf 3252619) (lf 1613957) (lf 1613957)) (node (lf 12550791339) (lf 113261375242286) (lf 12550791339) (lf 12550791339)) (node (lf 13893198023) (lf 1022418280012775438) (lf 13893198023) (lf 13893198023)) (node (lf 13577312605488510992432) (lf 6494001592850987663380) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1171471) (lf 136347495333895) (lf 1171471) (lf 1171471)) (node (lf 62125695672337) (lf 14362001462) (lf 62125695672337) (lf 62125695672337)) (node (lf 9076770979996205891734) (lf 15235055652) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1024123) (lf 7674737329858134196246) (lf 1024123) (lf 1024123))) (node (node (lf 3825475609) (lf 1008926172358901850) (lf 3825475609) (lf 3825475609)) (node (lf 9224227824150620029082) (lf 125358016593996) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 141302345441441) (lf 6493893502061884063756) (lf 141302345441441) (lf 141302345441441)) (node (lf 3178773) (lf 8560262115688654241824) (lf 3178773) (lf 3178773))) (node (node (lf 2617548835) (lf 1008919572671741980) (lf 2617548835) (lf 2617548835)) (node (lf 7047028807) (lf 963883577471844430) (lf 7047028807) (lf 7047028807)) (node (lf 1117020815994978472) (lf 1153002877996924942) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3391821) (lf 8560136028093227171896) (lf 3391821) (lf 3391821)))) (node (node (node (lf 204817) (lf 3383707) (lf 204817) (lf 204817)) (node (lf 90673421238059478307602444) (lf 1008901981559586862) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 101553901283135817486237712) (lf 1022418280415428628) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2023603) (lf 1153022669609173012) (lf 2023603) (lf 2023603))) (node (node (lf 3288604689) (lf 13825531982) (lf 3288604689) (lf 3288604689)) (node (lf 12550824083) (lf 1035945568885194806) (lf 12550824083) (lf 12550824083)) (node (lf 16711950553) (lf 1022420481317765168) (lf 16711950553) (lf 16711950553)) (node (lf 140754468946108) (lf 101165404979226) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 50031738724379) (lf 11543085084) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685099180) (lf 123159664394326) (lf 12685099180) (lf 12685099180)) (node (lf 107598382910851810972958756) (lf 5903651734897633214476) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3211553) (lf 7674692301558441803812) (lf 3211553) (lf 3211553))) (node (node (lf 8412490009117514285188) (lf 123152819290140) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15638143177) (lf 9150611998930776129622) (lf 15638143177) (lf 15638143177)) (node (lf 1941675) (lf 7305658328797149446158) (lf 1941675) (lf 1941675)) (node (lf 3490135) (lf 8560145037491505184828) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1646737) (lf 1105948) (lf 1646737) (lf 1646737)) (node (lf 130304812884109) (lf 15033172020) (lf 130304812884109) (lf 130304812884109)) (node (lf 1728707) (lf 1022435872735952918) (lf 1728707) (lf 1728707)) (node (lf 8121147447) (lf 17181081620) (lf 8121147447) (lf 8121147447))) (node (node (lf 1812127763) (lf 15435874309) (lf 1812127763) (lf 1812127763)) (node (lf 93696104730989123407855654) (lf 123157785346106) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15101255887) (lf 140752723574840) (lf 15101255887) (lf 15101255887)) (node (lf 141304359002361) (lf 6936714450018637217824) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 33537051025429) (lf 138546787024924) (lf 33537051025429) (lf 33537051025429)) (node (lf 5570601027) (lf 15033303136) (lf 5570601027) (lf 5570601027)) (node (lf 131407143297191) (lf 7010555458514021908492) (lf 131407143297191) (lf 131407143297191)) (node (lf 3522861) (lf 7674701309857208188966) (lf 3522861) (lf 3522861))) (node (node (lf 1035923583015338118) (lf 927836086473228332) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14698504331) (lf 9150621013826612281444) (lf 14698504331) (lf 14698504331)) (node (lf 7315693613) (lf 114358739402766) (lf 7315693613) (lf 7315693613)) (node (lf 3514795) (lf 8560226103384309628990) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 548871) (lf 3506533) (lf 8560226106682844512324) (lf 548871)) (node (lf 7046766631) (lf 11543167020) (lf 7046766631) (lf 7046766631)) (node (lf 12249124497688531386436) (lf 9372063007504822370404) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 15906676941) (lf 1153049057485979662) (lf 15906676941) (lf 15906676941))) (node (node (lf 1138699) (lf 126450682527751) (lf 1138699) (lf 1138699)) (node (lf 8707709974640019669132) (lf 16912449588) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14564352197) (lf 1022413882771505178) (lf 14564352197) (lf 14564352197)) (node (lf 7986798647) (lf 6493974572352735019030) (lf 7986798647) (lf 7986798647))) (node (node (lf 10403111059) (lf 917511) (lf 10403111059) (lf 10403111059)) (node (lf 31339772813353) (lf 138550948364346) (lf 31339772813353) (lf 31339772813353)) (node (lf 2089185) (lf 1044959920737026108) (lf 2089185) (lf 2089185)) (node (lf 141304291885304) (lf 91270202834976) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 33537050976269) (lf 117653515976732) (lf 33537050976269) (lf 33537050976269)) (node (lf 14161600707) (lf 15301738596) (lf 14161600707) (lf 14161600707)) (node (lf 9076843046387410583718) (lf 7674674273965792755724) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3309873) (lf 17181229094) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1335443) (lf 3441009) (lf 1335443) (lf 1335443)) (node (lf 15637881001) (lf 9298077842039919706156) (lf 15637881001) (lf 15637881001)) (node (lf 1062963875027648652) (lf 1022435872064864268) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 17114718439) (lf 6936696429023057936404) (lf 17114718439) (lf 17114718439))) (node (node (lf 80999653353768227677749252) (lf 918829990421299246) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 131403384938639) (lf 1117018059967332404) (lf 131403384938639) (lf 131403384938639)) (node (lf 103367511405016791359471638) (lf 1022435873407041568) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 136905775456473) (lf 96767089967126) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10256777044238889312262) (lf 1117004866700378188) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 94905178124558541550665770) (lf 9371909862027747311674) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 193520556769312) (lf 140751447810128) (lf 193520556769312) (lf 193520556769312)) (node (lf 3326217) (lf 8560145022098342395936) (lf 3326217) (lf 3326217))) (node (node (lf 1564823) (lf 14630469660) (lf 1564823) (lf 1564823)) (node (lf 98531217785703672605851654) (lf 9371873843126332932172) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66528037642281) (lf 118756651761676) (lf 66528037642281) (lf 66528037642281)) (node (lf 3350935) (lf 1153025970023153712) (lf 3350935) (lf 3350935)))) (node (node (node (lf 581639) (lf 3473785) (lf 581639) (lf 581639)) (node (lf 26941055131685) (lf 126455514972206) (lf 26941055131685) (lf 26941055131685)) (node (lf 53331750412365) (lf 1022435872199081998) (lf 53331750412365) (lf 53331750412365)) (node (lf 958547) (lf 6936768486617095995412) (lf 958547) (lf 958547))) (node (node (lf 11745222795) (lf 119855693643830) (lf 11745222795) (lf 11745222795)) (node (lf 797232803100295312) (lf 917558) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 66526963769417) (lf 1022420480646676518) (lf 66526963769417) (lf 66526963769417)) (node (lf 2089211) (lf 1153049058022850582) (lf 2089211) (lf 2089211))) (node (node (lf 12416393367) (lf 1035951068523839584) (lf 12416393367) (lf 12416393367)) (node (lf 33539064504365) (lf 139651667968076) (lf 33539064504365) (lf 33539064504365)) (node (lf 843875) (lf 5682263784414951669772) (lf 843875) (lf 843875)) (node (lf 3162391) (lf 6789194542823244169252) (lf 3162391) (lf 3162391))) (node (node (lf 12013854883) (lf 1144027563506122780) (lf 12013854883) (lf 12013854883)) (node (lf 7047094345) (lf 8486529207877977800782) (lf 7047094345) (lf 7047094345)) (node (lf 1007727) (lf 6493947546356924235790) (lf 1007727) (lf 1007727)) (node (lf 3408207) (lf 1153030368606601272) (lf 3408207) (lf 3408207)))) (node (node (node (lf 79791760605869320014184452) (lf 3539327) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 95119232770189) (lf 442420) (lf 95119232770189) (lf 95119232770189)) (node (lf 8265082710607389065360) (lf 15234924564) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1728691) (lf 1153024868632461332) (lf 1728691) (lf 1728691))) (node (node (lf 11879456911) (lf 14630469637) (lf 11879456911) (lf 11879456911)) (node (lf 33538930286613) (lf 1135030259721961526) (lf 33538930286613) (lf 33538930286613)) (node (lf 1794139) (lf 15235153968) (lf 1794139) (lf 1794139)) (node (lf 1720444884832141374) (lf 1153025968546758682) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 14698111123) (lf 963865983540641820) (lf 14698111123) (lf 14698111123)) (node (lf 34638576148527) (lf 138552827412566) (lf 34638576148527) (lf 34638576148527)) (node (lf 1062977070778040484) (lf 6936696424625011425292) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3260709) (lf 1153035864822644772) (lf 3260709) (lf 3260709))) (node (node (lf 56628540203047) (lf 1117018059967332380) (lf 56628540203047) (lf 56628540203047)) (node (lf 6107553867) (lf 8486529214475047567450) (lf 6107553867) (lf 6107553867)) (node (lf 1859755) (lf 7674638246268285353998) (lf 1859755) (lf 1859755)) (node (lf 3359067) (lf 1153030368875036732) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 286739) (lf 3457383) (lf 1153035867104346182) (lf 286739)) (node (lf 3825606697) (lf 8264979109117012951084) (lf 3825606697) (lf 3825606697)) (node (lf 12249124496039062568972) (lf 1022395190134030348) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 15906480301) (lf 7305586274501646270484) (lf 15906480301) (lf 15906480301))) (node (node (lf 9597722763) (lf 136347495137287) (lf 9597722763) (lf 9597722763)) (node (lf 26941189349391) (lf 1008919572671742004) (lf 26941189349391) (lf 26941189349391)) (node (lf 14497235140) (lf 1022435873004388378) (lf 14497235140) (lf 14497235140)) (node (lf 16712130775) (lf 8560009908611962896406) (lf 16712130775) (lf 16712130775))) (node (node (lf 14161240211) (lf 16912449541) (lf 14161240211) (lf 14161240211)) (node (lf 66524279136281) (lf 8265060181606887161914) (lf 66524279136281) (lf 66524279136281)) (node (lf 17114554575) (lf 15235268670) (lf 17114554575) (lf 17114554575)) (node (lf 141304157634784) (lf 7969786161343779700768) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 12819112087) (lf 126450682740764) (lf 12819112087) (lf 12819112087)) (node (lf 11953832472922519257092) (lf 15435956326) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 66527500755045) (lf 7674692288364302270476) (lf 66527500755045) (lf 66527500755045)) (node (lf 3522869) (lf 7969822198936891752496) (lf 3522869) (lf 3522869)))) (node (node (node (lf 106501) (lf 3539313) (lf 106501) (lf 106501)) (node (lf 3959808043) (lf 11677368366) (lf 3959808043) (lf 3959808043)) (node (lf 100949364581849158054887438) (lf 1022398488803180558) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 17114718383) (lf 1153009475469443092) (lf 17114718383) (lf 17114718383))) (node (node (lf 112709673787531) (lf 1116988374025961518) (lf 112709673787531) (lf 112709673787531)) (node (lf 8781505959783715651726) (lf 1135033558256894004) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16577667287) (lf 1022408385884373028) (lf 16577667287) (lf 16577667287)) (node (lf 141303956054201) (lf 101165136543766) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1677910037) (lf 1008923973201428566) (lf 1677910037) (lf 1677910037)) (node (lf 94905178124557991190806554) (lf 9371954898024021098554) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 17248821465) (lf 15571116136) (lf 17248821465) (lf 17248821465)) (node (lf 3260685) (lf 8560172043696106668064) (lf 3260685) (lf 3260685))) (node (node (lf 53328528777241) (lf 917532) (lf 53328528777241) (lf 53328528777241)) (node (lf 8486466154191170060422) (lf 9298167931624653324364) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136904835899593) (lf 6124985643284297842702) (lf 136904835899593) (lf 136904835899593)) (node (lf 3293509) (lf 8560226095687728234544) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1630343) (lf 3391869) (lf 1630343) (lf 1630343)) (node (lf 26941055082509) (lf 139649654702126) (lf 26941055082509) (lf 26941055082509)) (node (lf 62127843434513) (lf 140754333843470) (lf 62127843434513) (lf 62127843434513)) (node (lf 974899) (lf 8560081965106489327636) (lf 974899) (lf 974899))) (node (node (lf 1140973581) (lf 12483338298) (lf 1140973581) (lf 1140973581)) (node (lf 97318457376912) (lf 927853678659469366) (lf 97318457376912) (lf 97318457376912)) (node (lf 15101272279) (lf 1022431475763118118) (lf 15101272279) (lf 15101272279)) (node (lf 14020088513050675347516) (lf 1153009475872096282) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14563877013) (lf 1144037459715145824) (lf 14563877013) (lf 14563877013)) (node (lf 68723570860077) (lf 125358150811726) (lf 68723570860077) (lf 68723570860077)) (node (lf 1892579) (lf 7231790286609372577804) (lf 1892579) (lf 1892579)) (node (lf 3293463) (lf 96768029491236) (lf 3293463) (lf 3293463))) (node (node (lf 55528894275619) (lf 1144031961552699420) (lf 55528894275619) (lf 55528894275619)) (node (lf 14564270279) (lf 981902374027870294) (lf 14564270279) (lf 14564270279)) (node (lf 811051) (lf 7305631307199385174030) (lf 811051) (lf 811051)) (node (lf 3178833) (lf 118759604551736) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1646727) (lf 126452897726469) (lf 1646727) (lf 1646727)) (node (lf 130304007577765) (lf 138546787041332) (lf 130304007577765) (lf 130304007577765)) (node (lf 1008921229187940496) (lf 1022405086409916438) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 8121131061) (lf 8560172037099036901396) (lf 8121131061) (lf 8121131061))) (node (node (lf 14026940557) (lf 15033171973) (lf 14026940557) (lf 14026940557)) (node (lf 93091568025198314593337364) (lf 1135032458745249846) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12765696388194831515674) (lf 1022421581366280248) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 141304358953151) (lf 1153035864151556122) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 120409073868947) (lf 426012) (lf 120409073868947) (lf 120409073868947)) (node (lf 1432213954964701230) (lf 126458467762266) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 1892455) (lf 8560009903114404757516) (lf 1892455) (lf 1892455)) (node (lf 3227943) (lf 96768163708966) (lf 3227943) (lf 3227943))) (node (node (lf 96218610196643) (lf 1144040757645852700) (lf 96218610196643) (lf 96218610196643)) (node (lf 13758980291) (lf 9371972933313251541088) (lf 13758980291) (lf 13758980291)) (node (lf 1941613) (lf 1153022669206519822) (lf 1941613) (lf 1941613)) (node (lf 3490139) (lf 127555966140476) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1335429) (lf 3342697) (lf 127557308317776) (lf 1335429)) (node (lf 11879653543) (lf 119858310889516) (lf 11879653543) (lf 11879653543)) (node (lf 130306155323589) (lf 1022405085738827788) (lf 130306155323589) (lf 130306155323589)) (node (lf 7584211023) (lf 1153003977911222292) (lf 7584211023) (lf 7584211023))) (node (node (lf 10403045515) (lf 918828890909671468) (lf 10403045515) (lf 10403045515)) (node (lf 34637770743823) (lf 119854284357684) (lf 34637770743823) (lf 34637770743823)) (node (lf 14497120404) (lf 1022407286104293408) (lf 14497120404) (lf 14497120404)) (node (lf 2039929) (lf 90170020102166) (lf 2039929) (lf 2039929))) (node (node (lf 83417800140907063963435012) (lf 17046741118) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12416516248) (lf 8043708259921224646714) (lf 12416516248) (lf 12416516248)) (node (lf 1761487) (lf 1022431477910601798) (lf 1761487) (lf 1761487)) (node (lf 3416479) (lf 6936804522011184791584) (lf 3416479) (lf 3416479))) (node (node (lf 1564833) (lf 139646432886812) (lf 1564833) (lf 1564833)) (node (lf 15369543875) (lf 16643981424) (lf 15369543875) (lf 15369543875)) (node (lf 62129454243913) (lf 7674728317161321299980) (lf 62129454243913) (lf 62129454243913)) (node (lf 3309881) (lf 7010609521500759752752) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1155205) (lf 3473779) (lf 1155205) (lf 1155205)) (node (lf 12550774955) (lf 102266258800686) (lf 12550774955) (lf 12550774955)) (node (lf 14027448519) (lf 1022407284896333838) (lf 14027448519) (lf 14027448519)) (node (lf 62129722499121) (lf 7674584206371291693076) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 918813498284261508) (lf 113258757996596) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 62125695688749) (lf 1008908577555300406) (lf 62125695688749) (lf 62125695688749)) (node (lf 14430036119) (lf 1022425978070679588) (lf 14430036119) (lf 14430036119)) (node (lf 1153058410315055288) (lf 7674701301061115166742) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 2214797333) (lf 1117010364258517078) (lf 2214797333) (lf 2214797333)) (node (lf 103916399648923) (lf 117661435084876) (lf 103916399648923) (lf 103916399648923)) (node (lf 17248821409) (lf 140754334580840) (lf 17248821409) (lf 17248821409)) (node (lf 3244303) (lf 8560226086891635212320) (lf 3244303) (lf 3244303))) (node (node (lf 1297089471455625232) (lf 927853678659469340) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 4899528773) (lf 9298185946023162839116) (lf 4899528773) (lf 4899528773)) (node (lf 1049465172316979368) (lf 7305577264003856629774) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3260743) (lf 17181311024) (lf 3260743) (lf 3260743)))) (node (node (node (lf 598023) (lf 3506557) (lf 598023) (lf 598023)) (node (lf 90673421238059478307651620) (lf 8486430111093989425198) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 62128917192777) (lf 1022407285298987028) (lf 62128917192777) (lf 62128917192777)) (node (lf 111830139851395718072385586) (lf 7674674278363839266836) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 2214731789) (lf 13825064965) (lf 2214731789) (lf 2214731789)) (node (lf 3959857203) (lf 1008919572671742006) (lf 3959857203) (lf 3959857203)) (node (lf 136904298930391) (lf 140752723427366) (lf 136904298930391) (lf 136904298930391)) (node (lf 141304224653501) (lf 7010555466210603302938) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1269787) (lf 1135033558861054054) (lf 1269787) (lf 1269787)) (node (lf 68723570810909) (lf 138552290541646) (lf 68723570810909) (lf 68723570810909)) (node (lf 57731139018789) (lf 5903633720499123699724) (lf 57731139018789) (lf 57731139018789)) (node (lf 3391773) (lf 7674674287159932289060) (lf 3391773) (lf 3391773))) (node (node (lf 88255274414891845003001860) (lf 1135026961187029020) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15638012101) (lf 9298167937122211463254) (lf 15638012101) (lf 15638012101)) (node (lf 1941731) (lf 6789140487533087719438) (lf 1941731) (lf 1941731)) (node (lf 3359063) (lf 1153049060304551992) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1646725) (lf 229381) (lf 1646725) (lf 1646725)) (node (lf 103915460010125) (lf 13825065012) (lf 103915460010125) (lf 103915460010125)) (node (lf 6107586579) (lf 1022420479572934678) (lf 6107586579) (lf 6107586579)) (node (lf 8523817079) (lf 8560226080294565445652) (lf 8523817079) (lf 8523817079))) (node (node (lf 1204243) (lf 15301640197) (lf 1204243) (lf 1204243)) (node (lf 31339772698647) (lf 113262180548666) (lf 31339772698647) (lf 31339772698647)) (node (lf 15101288655) (lf 12348842040) (lf 15101288655) (lf 15101288655)) (node (lf 17114783935) (lf 17181130778) (lf 17114783935) (lf 17114783935))) (node (node (lf 18143888236557) (lf 119852807651356) (lf 18143888236557) (lf 18143888236557)) (node (lf 17114325167) (lf 139652607492186) (lf 17114325167) (lf 17114325167)) (node (lf 108203214782563297027211302) (lf 7674584201973245181964) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3440941) (lf 8560118003799113007142) (lf 3440941) (lf 3440941))) (node (node (lf 8486285992611741450374) (lf 1144052852273938460) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14698537163) (lf 1135030259722092640) (lf 14698537163) (lf 14698537163)) (node (lf 7584194605) (lf 104463134605326) (lf 7584194605) (lf 7584194605)) (node (lf 3408225) (lf 108864402407486) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1335431) (lf 3539307) (lf 17181769832) (lf 1335431)) (node (lf 12416524453) (lf 11543642156) (lf 12416524453) (lf 12416524453)) (node (lf 936861435992506508) (lf 1022418279878557708) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7449927727) (lf 1153006176934510612) (lf 7449927727) (lf 7449927727))) (node (node (lf 13624369291) (lf 1116987274514333740) (lf 13624369291) (lf 13624369291)) (node (lf 105015240155303) (lf 1135030259721961524) (lf 105015240155303) (lf 105015240155303)) (node (lf 65426915254343) (lf 1022420480244023328) (lf 65426915254343) (lf 65426915254343)) (node (lf 13872496543863466033208) (lf 91269531746326) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 83572884127876) (lf 963882479369502796) (lf 83572884127876) (lf 83572884127876)) (node (lf 136351858360472) (lf 8265105217603160948794) (lf 136351858360472) (lf 136351858360472)) (node (lf 1843297) (lf 1022435876628267088) (lf 1843297) (lf 1843297)) (node (lf 3211529) (lf 1153022670414479392) (lf 3211529) (lf 3211529))) (node (node (lf 1269903) (lf 1144016568389681180) (lf 1269903) (lf 1269903)) (node (lf 1630279) (lf 139654620758136) (lf 1630279) (lf 1630279)) (node (lf 62129454227529) (lf 1153030365653811212) (lf 62129454227529) (lf 62129454227529)) (node (lf 3473723) (lf 1153024870511509552) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1105927) (lf 3375481) (lf 1105927) (lf 1105927)) (node (lf 11745452171) (lf 117659421818926) (lf 11745452171) (lf 11745452171)) (node (lf 13893197967) (lf 1022420479036063758) (lf 13893197967) (lf 13893197967)) (node (lf 111225344864161882050265136) (lf 6936723450620822208532) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 9961448974183116652550) (lf 139646432870405) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 11215841098488869093392) (lf 14630469686) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1777753) (lf 1044959919126413348) (lf 1777753) (lf 1777753)) (node (lf 1040507) (lf 1153030366324899862) (lf 1040507) (lf 1040507))) (node (node (lf 5972959257) (lf 1035947769988956250) (lf 5972959257) (lf 5972959257)) (node (lf 9224227824150619963546) (lf 126457528238156) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 141302345375905) (lf 7010402336126691033100) (lf 141302345375905) (lf 141302345375905)) (node (lf 3195157) (lf 127554087092256) (lf 3195157) (lf 3195157))) (node (node (lf 11208532131) (lf 1026933971449659420) (lf 11208532131) (lf 11208532131)) (node (lf 5436416069) (lf 8412724217184495861838) (lf 5436416069) (lf 5436416069)) (node (lf 909421) (lf 5903633721598635327502) (lf 909421) (lf 909421)) (node (lf 3440973) (lf 1153024871048380472) (lf 3440973) (lf 3440973)))) (node (node (node (lf 335889) (lf 3408255) (lf 335889) (lf 335889)) (node (lf 97318390292645) (lf 9298167915131978907694) (lf 97318390292645) (lf 97318390292645)) (node (lf 101553901350691461164236816) (lf 1022420479438716948) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2056419) (lf 7010609506107596963860) (lf 2056419) (lf 2056419))) (node (node (lf 5436088337) (lf 14362001413) (lf 5436088337) (lf 5436088337)) (node (lf 102266595197074) (lf 1117010363385823286) (lf 102266595197074) (lf 102266595197074)) (node (lf 15101272217) (lf 1022425978875985968) (lf 15101272217) (lf 15101272217)) (node (lf 139105000063164) (lf 1153022670011826202) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 50031738707987) (lf 1144008871808172060) (lf 50031738707987) (lf 50031738707987)) (node (lf 16912982202) (lf 125358687682646) (lf 16912982202) (lf 16912982202)) (node (lf 107598678076771388835266596) (lf 6936669403027247153164) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3244321) (lf 8560136017098110894116) (lf 3244321) (lf 3244321))) (node (node (lf 1026913085091496068) (lf 1135030259721961500) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1663051) (lf 8412724223781565628506) (lf 1663051) (lf 1663051)) (node (lf 1958115) (lf 7674593210272011567118) (lf 1958115) (lf 1958115)) (node (lf 3178841) (lf 1153025970828460092) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1384601) (lf 112159112134684) (lf 1384601) (lf 1384601)) (node (lf 6936768500368374268044) (lf 15301640244) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1728659) (lf 15234940950) (lf 1728659) (lf 1728659)) (node (lf 8523800679) (lf 1153049057888632852) (lf 8523800679) (lf 8523800679))) (node (node (lf 10134659219) (lf 15435874311) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407855638) (lf 125356808634426) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 17114603735) (lf 1022421581634715708) (lf 17114603735) (lf 17114603735)) (node (lf 141304359002337) (lf 7674584212968361459744) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 33537051025421) (lf 139646432870428) (lf 33537051025421) (lf 33537051025421)) (node (lf 13356277955) (lf 136354475212896) (lf 13356277955) (lf 13356277955)) (node (lf 135805189808295) (lf 7231916387398939181068) (lf 135805189808295) (lf 135805189808295)) (node (lf 3457327) (lf 104464745218086) (lf 3457327) (lf 3457327))) (node (node (lf 1384489) (lf 963864884029063212) (lf 1384489) (lf 1384489)) (node (lf 8043708269824413548682) (lf 9298194966416557129828) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8389501005) (lf 1153035863346249742) (lf 8389501005) (lf 8389501005)) (node (lf 3375461) (lf 118760007204926) (lf 3375461) (lf 3375461)))))) (node (node (node (node (node (lf 155659) (lf 3359079) (lf 17181474884) (lf 155659)) (node (lf 3288670245) (lf 918828887084285996) (lf 3288670245) (lf 3288670245)) (node (lf 12248998395249496195084) (lf 1144040757645934694) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 15906676909) (lf 5903633724897170210836) (lf 15906676909) (lf 15906676909))) (node (node (lf 1006739467) (lf 7516422151) (lf 1006739467) (lf 1006739467)) (node (lf 8707709976289488437388) (lf 17046683700) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14564352149) (lf 1022420479841370138) (lf 14564352149) (lf 14564352149)) (node (lf 7986667575) (lf 6789122477532624715798) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013723795) (lf 1106032) (lf 12013723795) (lf 12013723795)) (node (lf 31339772813337) (lf 139650460008506) (lf 31339772813337) (lf 31339772813337)) (node (lf 14698602703) (lf 140752723607612) (lf 14698602703) (lf 14698602703)) (node (lf 1157564759124410592) (lf 6789194540624220913696) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 10478020865789331144716) (lf 119852807667740) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 8338874188302428700867) (lf 136354743648356) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076870067985174806694) (lf 101164465455116) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3391797) (lf 1153049059096592422) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1597587) (lf 3457393) (lf 1597587) (lf 1597587)) (node (lf 1400875) (lf 8265069181109560524844) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 15234859020) (lf 1695823) (lf 1695823)) (node (lf 16040911055) (lf 7674566191972782178324) (lf 16040911055) (lf 16040911055))) (node (node (lf 81000833945388945089052676) (lf 963865986695086126) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7010555477762724118670) (lf 1144039658134208564) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12618104419007622332438) (lf 15235022880) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 136905775325369) (lf 1153018271696814102) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14429642899) (lf 1135019265209892940) (lf 14429642899) (lf 14429642899)) (node (lf 94905178124558541550665754) (lf 8412724206189379584058) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 193520556703776) (lf 140752723771472) (lf 193520556703776) (lf 193520556703776)) (node (lf 3178765) (lf 1153025968949411872) (lf 3178765) (lf 3178765))) (node (node (lf 1564815) (lf 15033171996) (lf 1564815) (lf 1564815)) (node (lf 98531217821732469624815622) (lf 9150548943038434689100) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108807751456828358694338600) (lf 127552744914956) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3547567) (lf 107763951239216) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1171591) (lf 3187075) (lf 1171591) (lf 1171591)) (node (lf 26941055131661) (lf 11677859886) (lf 26941055131661) (lf 26941055131661)) (node (lf 62127843434573) (lf 15234875406) (lf 62127843434573) (lf 62127843434573)) (node (lf 958515) (lf 7010555462912068419604) (lf 958515) (lf 958515))) (node (node (lf 13892968591) (lf 125353251864630) (lf 13892968591) (lf 13892968591)) (node (lf 97318457409704) (lf 16643981366) (lf 97318457409704) (lf 97318457409704)) (node (lf 12691792317210438467608) (lf 1022424878693253158) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2056411) (lf 6936696432321592819738) (lf 2056411) (lf 2056411))) (node (node (lf 14563877015) (lf 123154228707424) (lf 14563877015) (lf 14563877015)) (node (lf 33539064504349) (lf 117661569302606) (lf 33539064504349) (lf 33539064504349)) (node (lf 811075) (lf 5903624713299868942348) (lf 811075) (lf 811075)) (node (lf 3211543) (lf 6936768495413189017636) (lf 3211543) (lf 3211543))) (node (node (lf 8338730055520019054755) (lf 1035945568885194780) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7047159881) (lf 9150611994532729618510) (lf 7047159881) (lf 7047159881)) (node (lf 909387) (lf 7010456380421731205134) (lf 909387) (lf 909387)) (node (lf 3440975) (lf 114361557975096) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1187975) (lf 1105925) (lf 1187975) (lf 1187975)) (node (lf 103915460059277) (lf 123151745204276) (lf 103915460059277) (lf 103915460059277)) (node (lf 941365585509941392) (lf 1044959918052671508) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1126035161941164210) (lf 104463537258516) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 14026940559) (lf 14630821978) (lf 14026940559) (lf 14026940559)) (node (lf 31339638464533) (lf 1144037459110920246) (lf 31339638464533) (lf 31339638464533)) (node (lf 1558312547387064394) (lf 1044959919931719728) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 1720444884832075838) (lf 1153030366593335322) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 12550627467) (lf 981880382318559260) (lf 12550627467) (lf 12550627467)) (node (lf 69823216705591) (lf 139652339056726) (lf 69823216705591) (lf 69823216705591)) (node (lf 8707908163813707907236) (lf 7305631306099873546252) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3309861) (lf 127554355527716) (lf 3309861) (lf 3309861))) (node (node (lf 88858040197222780681601030) (lf 1144039658134208540) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5302214667) (lf 8486529217773582450784) (lf 5302214667) (lf 5302214667)) (node (lf 2056395) (lf 96766553096206) (lf 2056395) (lf 2056395)) (node (lf 3391835) (lf 114361826410556) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211625) (lf 17181491270) (lf 77978150488493595035746308)) (node (lf 7046832169) (lf 112161729380396) (lf 7046832169) (lf 7046832169)) (node (lf 12249124497688531337228) (lf 1022398488668962828) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1957999) (lf 7674521155976508391444) (lf 1957999) (lf 1957999))) (node (node (lf 10403029131) (lf 783720902088310828) (lf 10403029131) (lf 10403029131)) (node (lf 34637904994343) (lf 113257214492724) (lf 34637904994343) (lf 34637904994343)) (node (lf 14497235092) (lf 15234973722) (lf 14497235092) (lf 14497235092)) (node (lf 17114783975) (lf 1153009475603660822) (lf 17114783975) (lf 17114783975))) (node (node (lf 7748434236364146507923) (lf 16912523388) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11511025036863824265240) (lf 918836586081779770) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1794255) (lf 1044959920871243838) (lf 1794255) (lf 1794255)) (node (lf 3195139) (lf 96767761055776) (lf 3195139) (lf 3195139))) (node (node (lf 1319063) (lf 7516635164) (lf 1319063) (lf 1319063)) (node (lf 11953940559313576148996) (lf 136354877866086) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 57731273498697) (lf 103363488743436) (lf 57731273498697) (lf 57731273498697)) (node (lf 3424567) (lf 101166881374256) (lf 3424567) (lf 3424567)))) (node (node (node (lf 172037) (lf 3359091) (lf 172037) (lf 172037)) (node (lf 3959775243) (lf 11677384750) (lf 3959775243) (lf 3959775243)) (node (lf 12322920481182758551566) (lf 1022399588314824718) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16040714415) (lf 6789140490831622602772) (lf 16040714415) (lf 16040714415))) (node (node (lf 112711552835723) (lf 425989) (lf 112711552835723) (lf 112711552835723)) (node (lf 8781505959783715618958) (lf 1144040757645852724) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14564384919) (lf 1022413883442593828) (lf 14564384919) (lf 14564384919)) (node (lf 136904835801273) (lf 8560117995003019984918) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 2214797335) (lf 1008923973335646294) (lf 2214797335) (lf 2214797335)) (node (lf 105016045559987) (lf 9371972912422530613306) (lf 105016045559987) (lf 105016045559987)) (node (lf 15101272225) (lf 2097379) (lf 15101272225) (lf 15101272225)) (node (lf 3293453) (lf 7674737335355692335136) (lf 3293453) (lf 3293453))) (node (node (lf 53328528777233) (lf 16643981340) (lf 53328528777233) (lf 53328528777233)) (node (lf 8486466157489772093574) (lf 9371954907919625748556) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 136904835899561) (lf 6493920524759159963662) (lf 136904835899561) (lf 136904835899561)) (node (lf 3342661) (lf 1153035865627951152) (lf 3342661) (lf 3342661)))) (node (node (node (lf 139271) (lf 3416479) (lf 139271) (lf 139271)) (node (lf 33538393350157) (lf 7600977388355065577518) (lf 33538393350157) (lf 33538393350157)) (node (lf 62127843418185) (lf 1022399588717477908) (lf 62127843418185) (lf 62127843418185)) (node (lf 811091) (lf 1153018271562596372) (lf 811091) (lf 811091))) (node (node (lf 2214731791) (lf 12483354682) (lf 2214731791) (lf 2214731791)) (node (lf 97318323159184) (lf 1008918473160097846) (lf 97318323159184) (lf 97318323159184)) (node (lf 14564384969) (lf 1022435873809694758) (lf 14564384969) (lf 14564384969)) (node (lf 1711436586065756220) (lf 6936714446720102334490) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 12416458905) (lf 1035953267681312868) (lf 12416458905) (lf 12416458905)) (node (lf 68723570860061) (lf 126457662455886) (lf 68723570860061) (lf 68723570860061)) (node (lf 1859779) (lf 81373255860236) (lf 1859779) (lf 1859779)) (node (lf 3326231) (lf 8560081973902582349860) (lf 3326231) (lf 3326231))) (node (node (lf 55528894341157) (lf 1008926169741606940) (lf 55528894341157) (lf 55528894341157)) (node (lf 15638012103) (lf 9150566962934502342742) (lf 15638012103) (lf 15638012103)) (node (lf 614443) (lf 7674566188674247294990) (lf 614443) (lf 614443)) (node (lf 3211601) (lf 1153040264211398712) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1187973) (lf 9060614149) (lf 1187973) (lf 1187973)) (node (lf 103915728511117) (lf 12482723892) (lf 103915728511117) (lf 103915728511117)) (node (lf 1728595) (lf 1022407285433204758) (lf 1728595) (lf 1728595)) (node (lf 8389566565) (lf 8560181044298291658772) (lf 8389566565) (lf 8389566565))) (node (node (lf 11879587985) (lf 15033475168) (lf 11879587985) (lf 11879587985)) (node (lf 93091568025196665124454420) (lf 1117019159478976566) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14698504347) (lf 1022424879901212728) (lf 14698504347) (lf 14698504347)) (node (lf 17249067247) (lf 118757591285786) (lf 17249067247) (lf 17249067247))) (node (node (lf 120409073868939) (lf 112155286732828) (lf 120409073868939) (lf 120409073868939)) (node (lf 12819325103) (lf 14630649946) (lf 12819325103) (lf 12819325103)) (node (lf 57731273252903) (lf 1153009474932572172) (lf 57731273252903) (lf 57731273252903)) (node (lf 3260711) (lf 8560081975002093977638) (lf 3260711) (lf 3260711))) (node (node (lf 127005338443943) (lf 136347495825436) (lf 127005338443943) (lf 127005338443943)) (node (lf 14698520779) (lf 1035951067114553440) (lf 14698520779) (lf 14698520779)) (node (lf 7584194661) (lf 7674692289463813898254) (lf 7584194661) (lf 7584194661)) (node (lf 3539291) (lf 17181409340) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1597573) (lf 3359083) (lf 17181573200) (lf 1597573)) (node (lf 12416524455) (lf 123156845821996) (lf 12416524455) (lf 12416524455)) (node (lf 114912724033677) (lf 1022407284762116108) (lf 114912724033677) (lf 114912724033677)) (node (lf 7584210991) (lf 5903651739295679725588) (lf 7584210991) (lf 7584210991))) (node (node (lf 11476787339) (lf 963864887183458348) (lf 11476787339) (lf 11476787339)) (node (lf 34637770711055) (lf 1135026961187029044) (lf 34637770711055) (lf 34637770711055)) (node (lf 1761367) (lf 1022408385615937568) (lf 1761367) (lf 1761367)) (node (lf 66527500640313) (lf 8560027923010472411158) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10182728842672787832836) (lf 17046683655) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 16644513960) (lf 8265069188806141919290) (lf 16644513960) (lf 16644513960)) (node (lf 2089175) (lf 1022435875957178438) (lf 2089175) (lf 2089175)) (node (lf 3514795) (lf 7674674284960909033504) (lf 3514795) (lf 3514795))) (node (node (lf 12819062935) (lf 12482723868) (lf 12819062935) (lf 12819062935)) (node (lf 13758963909) (lf 16912449648) (lf 13758963909) (lf 13758963909)) (node (lf 62129454243881) (lf 107761535320076) (lf 62129454243881) (lf 62129454243881)) (node (lf 3359035) (lf 7674692308155511570480) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1220741) (lf 3506547) (lf 1220741) (lf 1220741)) (node (lf 11611234443) (lf 8264979110216524578862) (lf 11611234443) (lf 11611234443)) (node (lf 114912858267791) (lf 1022408384407977998) (lf 114912858267791) (lf 114912858267791)) (node (lf 62129454063665) (lf 90169885884436) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 918828891447050372) (lf 117656670355508) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 62125695688745) (lf 13690830902) (lf 62125695688745) (lf 62125695688745)) (node (lf 16577650839) (lf 1022431475628900388) (lf 16577650839) (lf 16577650839)) (node (lf 1121531562716496056) (lf 1153025968278323222) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 3825410069) (lf 1135024762768031830) (lf 3825410069) (lf 3825410069)) (node (lf 103916399583387) (lf 119860458373196) (lf 103916399583387) (lf 103916399583387)) (node (lf 141302345441489) (lf 5903597691702104670220) (lf 141302345441489) (lf 141302345441489)) (node (lf 3260687) (lf 1153035864554209312) (lf 3260687) (lf 3260687))) (node (node (lf 10625756950164750401552) (lf 1008918473160097820) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 5436416071) (lf 9150621000632472748108) (lf 5436416071) (lf 5436416071)) (node (lf 9150634525732254580904) (lf 81373390077966) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3342663) (lf 7010609525898806263864) (lf 3342663) (lf 3342663)))) (node (node (node (lf 204805) (lf 3539325) (lf 204805) (lf 204805)) (node (lf 90673421238059478307651596) (lf 8265105211006091182126) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 62128917192721) (lf 1022408384810631188) (lf 62128917192721) (lf 62128917192721)) (node (lf 2023651) (lf 101165002326036) (lf 2023651) (lf 2023651))) (node (node (lf 3288473613) (lf 13825515598) (lf 3288473613) (lf 3288473613)) (node (lf 3959873587) (lf 981902372551442486) (lf 3959873587) (lf 3959873587)) (node (lf 136903762043033) (lf 828759095103651888) (lf 136903762043033) (lf 136903762043033)) (node (lf 140754468946156) (lf 96767358402586) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 32437539397651) (lf 138547391594608) (lf 32437539397651) (lf 32437539397651)) (node (lf 68723570745373) (lf 139651802185806) (lf 68723570745373) (lf 68723570745373)) (node (lf 107598678076773038304280644) (lf 82472767504396) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3490077) (lf 8560118002699601379364) (lf 3490077) (lf 3490077))) (node (node (lf 125905692565667) (lf 1026943867054456860) (lf 125905692565667) (lf 125905692565667)) (node (lf 14564335817) (lf 9371954913417183887446) (lf 14564335817) (lf 14564335817)) (node (lf 2056429) (lf 8560027918612425900046) (lf 2056429) (lf 2056429)) (node (lf 3424599) (lf 7231979464182001549372) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1253521) (lf 1089564) (lf 1253521) (lf 1253521)) (node (lf 130304812884133) (lf 14362001460) (lf 130304812884133) (lf 130304812884133)) (node (lf 1761491) (lf 1022425977131155478) (lf 1761491) (lf 1761491)) (node (lf 8121147495) (lf 1153035863748902932) (lf 8121147495) (lf 8121147495))) (node (node (lf 1543675923) (lf 15301910628) (lf 1543675923) (lf 1543675923)) (node (lf 34638307680279) (lf 117660227125306) (lf 34638307680279) (lf 34638307680279)) (node (lf 17114603739) (lf 15235219512) (lf 17114603739) (lf 17114603739)) (node (lf 17114718399) (lf 1153049058291286042) (lf 17114718399) (lf 17114718399))) (node (node (lf 33537319477275) (lf 123151745187868) (lf 33537319477275) (lf 33537319477275)) (node (lf 139650796044462) (lf 125359358771296) (lf 139650796044462) (lf 139650796044462)) (node (lf 131407277777095) (lf 8560027917512914272268) (lf 131407277777095) (lf 131407277777095)) (node (lf 3457325) (lf 1153022670817132582) (lf 3457325) (lf 3457325))) (node (node (lf 1035920284480454790) (lf 95669054717996) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 13893197963) (lf 1144037459111051360) (lf 13893197963) (lf 13893197963)) (node (lf 8389501029) (lf 1153025967741452302) (lf 8389501029) (lf 8389501029)) (node (lf 3473761) (lf 1153030369009254462) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1204363) (lf 3285391) (lf 1204363) (lf 1204363)) (node (lf 15637749925) (lf 136350985551916) (lf 15637749925) (lf 15637749925)) (node (lf 8707800064226900869260) (lf 1022420478901846028) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8523735119) (lf 6051252713483388846100) (lf 8523735119) (lf 8523735119))) (node (node (lf 7453250302387237781643) (lf 11677319173) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318524477583) (lf 1144037459110920244) (lf 97318524477583) (lf 97318524477583)) (node (lf 48934106488855) (lf 1022424878290599968) (lf 48934106488855) (lf 48934106488855)) (node (lf 113643491687329514818043960) (lf 1153012774138593302) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10256632912558071889926) (lf 981896877879017548) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1531963) (lf 8412679170193105797178) (lf 1531963) (lf 1531963)) (node (lf 53332287299617) (lf 13959454800) (lf 53332287299617) (lf 53332287299617)) (node (lf 3227913) (lf 103364830920736) (lf 3227913) (lf 3227913))) (node (node (lf 1564827) (lf 13690830876) (lf 1564827) (lf 1564827)) (node (lf 47834058006599) (lf 139654889193596) (lf 47834058006599) (lf 47834058006599)) (node (lf 62129454227497) (lf 114358605185036) (lf 62129454227497) (lf 62129454227497)) (node (lf 3506491) (lf 7305766433879904206896) (lf 3506491) (lf 3506491)))) (node (node (node (lf 122887) (lf 3408249) (lf 122887) (lf 122887)) (node (lf 12550758563) (lf 119858445107246) (lf 12550758563) (lf 12550758563)) (node (lf 16040714383) (lf 1022425976594284558) (lf 16040714383) (lf 16040714383)) (node (lf 13577312605488510795824) (lf 7010510426915794632724) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 9961593089371192508422) (lf 1089590) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 11216124826914795094032) (lf 15033172022) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 53332287348809) (lf 140752723410980) (lf 53332287348809) (lf 53332287348809)) (node (lf 1007707) (lf 114359276273686) (lf 1007707) (lf 1007707))) (node (node (lf 5973155865) (lf 1117012563281772634) (lf 5973155865) (lf 5973155865)) (node (lf 9224218816401005428890) (lf 13691125836) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1153045214162190496) (lf 7674485122781442850828) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3227925) (lf 17181179936) (lf 3227925) (lf 3227925))) (node (node (lf 11476967587) (lf 1035941170838618140) (lf 11476967587) (lf 11476967587)) (node (lf 5973286981) (lf 1008919573745631310) (lf 5973286981) (lf 5973286981)) (node (lf 893003) (lf 7305586271203111387150) (lf 893003) (lf 893003)) (node (lf 3457357) (lf 7674701319752812838968) (lf 3457357) (lf 3457357)))) (node (node (node (lf 598033) (lf 3441023) (lf 598033) (lf 598033)) (node (lf 103915728511147) (lf 9371954891426951331886) (lf 103915728511147) (lf 103915728511147)) (node (lf 114912858317001) (lf 1022425976996937748) (lf 114912858317001) (lf 114912858317001)) (node (lf 2056371) (lf 7674692292762348781588) (lf 2056371) (lf 2056371))) (node (node (lf 5436219409) (lf 14362386518) (lf 5436219409) (lf 5436219409)) (node (lf 31339638579237) (lf 1026943867054456886) (lf 31339638579237) (lf 31339638579237)) (node (lf 16711885001) (lf 1022431476434206768) (lf 16711885001) (lf 16711885001)) (node (lf 2089087) (lf 103364428267546) (lf 2089087) (lf 2089087))) (node (node (lf 50031738707979) (lf 11677319196) (lf 50031738707979) (lf 50031738707979)) (node (lf 138551150198956) (lf 126458199326806) (lf 138551150198956) (lf 138551150198956)) (node (lf 128108474179749) (lf 84671790792716) (lf 128108474179749) (lf 128108474179749)) (node (lf 3277089) (lf 1153024869706203172) (lf 3277089) (lf 3277089))) (node (node (lf 1026915284114751620) (lf 1144037459110920220) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5302231115) (lf 1008926170815397978) (lf 5302231115) (lf 5302231115)) (node (lf 1958091) (lf 91268994875406) (lf 1958091) (lf 1958091)) (node (lf 3227993) (lf 107764756545596) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1646745) (lf 119852807454725) (lf 1646745) (lf 1646745)) (node (lf 8707709976289488486564) (lf 15435874356) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14430134419) (lf 1044959918186889238) (lf 14430134419) (lf 14430134419)) (node (lf 8523800663) (lf 7674539171474529533974) (lf 8523800663) (lf 8523800663))) (node (node (lf 10403094675) (lf 15436144742) (lf 10403094675) (lf 10403094675)) (node (lf 93696104703966975552176150) (lf 126456320278586) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1843415) (lf 1022425979681292348) (lf 1843415) (lf 1843415)) (node (lf 141304358969569) (lf 8560027928508030550048) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 18143888187405) (lf 102258474139676) (lf 18143888187405) (lf 18143888187405)) (node (lf 13624713411) (lf 138553498501216) (lf 13624713411) (lf 13624713411)) (node (lf 9076870068535266394310) (lf 7674638245168773726220) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3178801) (lf 1153025969352065062) (lf 3178801) (lf 3178801))) (node (node (lf 2751782949) (lf 981879282806980652) (lf 2751782949) (lf 2751782949)) (node (lf 1679437) (lf 9371981942711529554020) (lf 1679437) (lf 1679437)) (node (lf 8389500973) (lf 118756785979406) (lf 8389500973) (lf 8389500973)) (node (lf 3391845) (lf 17181425726) (lf 3391845) (lf 3391845)))))))
set_option maxRecDepth 524288 in
private def p28384 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x20ec3c182bea28f06cc8a387488e7b212439e5093a28a1c72578c75d036d1ce63c287f10e71298e07b81208e53424c3944a3394662bc45315153a2822e7a3c7c8430f1d4546339914f908620ce4198654a29b0bac3c3c84f0f0d452e41d87dea2931d64398c8470e61451e41d875ca28345045824af186ca2bc28a2c8490e51450e0a880ef010545061b38ac894670d9c1b48a32a27f1ca44248746a27b132c390c0650e421f8289cd1390e3d44ee3ef913990761f4289bc047056144d607380828fdb054c04146e98cfe11c427487ed0ff61e7c43183290b921ba2899c38506fa1232898c2db05b20fb287bc6c50c5a43da897c7a10f4e1fba896c6c50d1e189437c51018d820d9c88046d78d8e1b5a887c6c30dad432e88786f88faf210c3eb48178ba218e486588169033185422385d1103210aa3e5c7fb0f9540b6309867f20594196360815b20c944ae3d387a0901b20a440650ad8d820d9c85646e38d7a1b8c3268324a253417c425512788e2139a892c081059d448e3dd9121909e1fd288fc84b0f87216c3e150b58a8a42d288ec67d0c321b8288dc5e30cc213c286bc3a10ae11fe63fc90d6a23318040519056a22f088418e50df87d6106a812c3d50105408e3649023067e409416c82db21bd1d460d981610eb2211c3a851158ebe444e3908064a0471b242f4823f0482408a3c8c83b0f21206640c884f0f891e563f88794894711c425151118e321b82887c65b067142be30986e09037206c2e847158e2a213242cc4470c7d1c6635f885910ba1c6438a884b0fce42bc2df86d0a18b1afc1f185fd2189443638c884b0d99442e11d85eaa2130e6420d51078cca123a882c85b0fc9435e35f84eb09d2171c86b46e78d7a1b9a881c61f0dcd4136364904ca0b341643e151018d021b923fcc6bb10b2217438c871510961f9c88047178e2e1fe2880c4eb09d216fc32286caa1ff184c34086e0a1f317fc87c86e0859711ec23e802a858f0b2c03c82c687ef188435e868106d61b8a1f9c3f707e600aa87ec6bd0cfa186437145758a8a15d287dc3eb219143e685086d0a1ef0dc437c50f58432084c2b250f38a9a15440fa502da05a1b82878c719102e1742877c5d11096216c40b47798f821fec3bc50ed8a9640a483382190ac943ae38b87eca1d317f4873c6bd21c61b2c872c84b0e321f9442c9046a1c70f9430f86bd0c821914370846909cd438642787e6a1bf0fec1fc802a87db0fc41f6802a88d311a43f350dd86b2182c13f50db8b1615ca86cd0b710bd435e32586e0a1ab153c2a8802aa1a719fc37047bf90521efa868c5f5088e0f7c051840aa19f21344278822a19b409c41050cb90b62082864c60d2109431e1f186bd218b217438a87e710b21c6442586cb0c8a139a861c61321831af437150bf8a96180c2b250bd838a07ea85dc0c704760dbc15650b984760ab2850d0a110b142de421880a853308a415a829886330c642e850b5874215d2859c0eb0599427e374909f0531413e82786e8a163056c82850af8d7e139c32286cea15b0b5c19250ab8b82173c31f828d085d42a611682d706591b8635e86e0a14f139c20590a58fca216c3dc50a38fca428642d884a8efb20a43be509f8efa20a4430509d83e618a40fb509b862201943c98721903e1c8284cc37d0755425e01c8213037a0772059c03504de02ca84ac73d212721243ad509181aa06c2081c1030202199a254c4a9095a199a847d08f1e0e0844788508f841a083c78d457b8a9a15ec2f5508b837a076a797c04d07060fac1d44f2d842a084c13f4f2ba1163cb41de8f349e533ca41db83b51e553ca679783bd1e5142368468f31076a3cb2846c3bb07823ca2845c3c507823caa843d08721120ebc1d6843506fa106a844c3c90796106a843c43b2041421636482350bd5420e31383eb0bd541de0259076a103012c10b8082a0ff03fc08e507d81fe052c08e507b846218341f785eaa0f301ec03c806720ef07dc01483aca0eb0f2c21a846aa0e73d0431b8f36a0e309bc167506f8a9a1b143478666a0db09d4834506ba0d202d4306827ea0d300d4059476390921d8a833c213009606f40fb429d853a012c10a81f88f63211c3d846d38d761e5c3cf87190e2e212c3f684e909d619142df86d2a0cb0cac32984eca0c71dd43de903d0b9e1032830c16502d200aa82fc85b0f2d417635e82d70d020cb482186e2a0b74114290505990b61fca234c71510b9118e231807b08d1415e222905587be102a829c4450a4d40f6300903ca0a31af41b48621045a1b9c827d043065140e62a186730bf640e22b1c54b0ac5413619e85db0db9412e3a4883b0e69412623c86c707de13c2823c6bd0c3e0f94370864b09cd411681387f2a07f152c1cc856aa06b19c42ff83530d991e6635e903f0e32212c81a87990e2a217437286e70c8216f43665035864e191c81a504390ba41064278798a07f1af43cb8859064e1934372503d8146096281dc2d5064940e60e7855ca06f1114290503586521704366503387aa16e2818c6bd0fca1f9c38c87151096217436585bd0dc140be35e862104521b8c816c5d110ba0c664278818862f0c6403e8316a0570b5c195502985b207da813c85b10b140962788665067d408e2788481090600aa810c3830761407e1ef83a1085516ce03b807d059d16c62d880810b65) (q (ReplayFast.packedGroup 6 0x479623b848c818708f406182aca3c70e6c24651e1843207ca8efc14b0629477687084e6a3b70d5436651d9871a1e9403251d78cd6155a3fdcd5d0d321fec41e51d58b121a628e9c83110b9474611d82b0a39f43ac40e51cd8c06158a8e5c715107d4726335858d0d35471e40087e8a38b088418a51c3855a0abc11c81f6a38312843eb87e88f0b1e1438e51bf829604728dec103023946ee85186cca37311e48dbc399091946d63a28712a3670fac884c605221146c62fe86caa35f18141cc8562a35b111442351ab8c06443a8d4c669234f17f48b291a5a1461b2a8d1d1290651465e3e487eaa3231824887517f8956138a8b3c7170a414596238912787c6139a87cc21b03c143b611185b4a1af0f9427350cb87c613aa160c71d0f0a0b02863c4c10d3142ae11185b8a1531f1c3eb84a0a14f08a440d509f86fa0eb2843c13b213541c60169164a05b1af4816481987be2062835c6232155419635e909ea0bb1afc853502b8a96464280fc6bb21f13f6e1f190648dd31b043744fd7806a41aa6aec68321ad298e36290ca90b717c4863484f809a421a424c36720b9211e30d901e908715148cb48418d8e45fa41dc6c922cd20e60c08d5c906f1b047ed48358082298a417c6bd1fad135e34684d690531afc8934827809643b214cc6170531207e1b290a8902303ac83843298d820ca22abc5430aad045601781148ae315142b841d38062074a0eac03103a9074601881d0871b00cc1c6438f80660e3a054c02d0151029601680a4814f00b405340ab805a02aa091c041024504860208120824b0104092411f8082047a08cc02f023102f601f80bc817f00fc05f41e9808607a20f5c04303d5079e02181e6823700bc08d4117805e045a403c6c120550e9602283a4874f01141d343a3808a0e8a372c6bd0dc915ce2a285728eab213c3aa47bb909e1eea3ffc84f0ffd1c8e42d87228ff7216c40347d590b61f52388c81f0e211dbe40f876e8ecb207c3b2472d903e1cb23dac81f10211cde40f87368f57207c3da47a790761eaa3b6c83b0ed91d2641d87488e7f20ec39f478d8f4e1e323bdc7a70ef51f6e3fd87da8f831fec3e047578ff61d5a40dc8291035205641488269003210c420478990861e223d7c84310011e963d287ae90271e9440a47e38f4a1f8a3e9c7a50fa51ede3d287b68fe31fc440947858fe21e123b8c7f10ee11d9e3f887668e1f212438747a990921ea23b4c8470ed1195641c8654903b20dc32a4725906a1952391c82f0ca9174640e85d080cb1c94032471d8e46019238dc71d00c91c4e38d8064801f1c4c00747118e22003a387c70f001d413e1b486210d7a056c116904e8f431e843d388652181436e308854521b51f9e42787e709d9440e35e9102864b1b04192432d8d820cb2193c6c1064d0cae360832a8d971aec36546d18d761b42275c6bf09d5139e35f84e689d31afc27444ed8d7e13b22acc5430ab1156e2a1855a8abb150c2ae50bd809642f284ec04b213902ce07580b2a1eb152c87a5099809a426286ec23521b942ee31790baa343187c869508b8426422a83ec03720f941fe01b907e83e7012c0f941f5809607d20fbc04b03ed07ee02581fa875b01341d643b1809a0ec21d5c04d07550ea602683a8875f01341d75021809a408237cc6c50df107e602581f883b700e40ed5029809640a21a0c6c9068113c636384f08db71b0c36d40b7806a02da05ac0350169071e2a881c6870f153c1c3411d806e0472064c0470191161e2a685868253012409440b9806a02e22b2c54b0ac915a62a585688b0b15342c245838a9a160a2c0c54d0b0115fe2a6857e83b300e40ec41e1807207820eec03903b9077e01c81de873700ec1cd43398d920ce219dc6c906750cf6364833c867f1b2419f50358d7640d22b3c54b0acd15ae2a5856a8dbb1b0c36e46d98d861b628bdc03922f5446e363911aa1e7012c879519f813217aa8cecb9714960ad4510519b875a153c1c28666a33317942f1809f21a93f8e7f1856f1ef1465e30c8572a32b195c35851938bf6073c12a51918aa217940ee8280a31f0f7c222842ea31b1a3426886b4a3173644733817f1e4546260a881b8a30f05cc0bf8d5ea30b051c0a286b489af135c25d51838cb6460635886b302a60c528bfc4790ccd45f65c883a116c945ee035801d03b945e60c5853ea2ef137c358516d8f421e9c8b647978d761e5a890d11d204e1ff230ec5450c3a1a148bb484da24221328bbc1e50ae545d609b909aa07700dc01d903a9ea719bc2fb86cd8d761b327a1c68921ed3a4e7a98e9305ea3d0a886c2eb04aa1e2c3bbc8290eed3d7e7af8e6505ce3ef281dc4db09291b3e35d86ce9fb708b481d4fd788e213a2763cec71fb51f2641487c89d8f15547eb4d659aba35940bc8ec69abb05cc0bf8d5c8f2f44343cb51738846234a8b8c2dd0ccd45be360822d06ca0c928b6c86521f945ae1758803900620a43c547759002210c3ba4833908611bc419516983fe334a849d09300c9459e14d82a10681459603290930155458e01b803b09251f963f2885b0fe61482405c80b10861f1a8b0c82910051c7e41d871f00c944e689c8064a2bf200442188508fbf1f4441d87df099545763ee8745908e1d128adc80d0fd520c642788310ca945668ab8a0b069227e28abc34d06a629ba8aac0650e3e) (ReplayFast.packedGroup 6 0x10c6f082171bda0864702807d097a1a5c35c88bb05ce36ec0a1c0fd0239014602880550286051c6e98e01096a132a9bdc0451bf2014402a84970962132470044b988fa04a2259c4b30972199a9bcc75d036941de03f807d20ed4dde10b81f6a56303f40a08128896b01146fc851d0a3e37f41e592b1096a009c094807720e905160a081451b760b9c6f65375837a07622c2c2150446161294ec4712539478616c823f06713b3e2c391e10afd38c62b5821f0ac5293e228844b149d35ce7678d7302f238c29b9c14d20fd4c76335931ca6e303a42105259a4b213b29b7c0ef23114db623884eca6d71a048605315a62a20f29b4c4770ccd4d9e33f8471240946ee8dd9164a6cb47d4370536388e2428a6aec5451ab9428e36590a321ad472e33c84c10d96472c34c47fb8c2a15142c987faa6c3214c40a863895e31c7c578535f87be10aa9aec4430b1218e29adc59b0d31420e2a69082a6b3409c88e535781ae0af40529355a28a1e0298dd31b0d314d4e86085c906494d464008824a69f43c43b9534d90361c929a5c557080a4d263e08804a68f0b4c3915345891a125432c847d237e1ad29a1c65908f61ac41ea839aa68316a435b533f87424684430933d8f9210aa99dc38908094ce686b90eb10aa1b4299bd0a309d14cd60e4856aa667184c2f984510c714cc61158324a65f1624159863aa65b16248d7532b8c2619d42cd93072181482e33292f924160cfa86fc46121bd4ca61f783f907354c9e2f886d0a6334c6443053258ffe208a991d29f10bd4c862cd855926361a6a98fc47709c54c762cd8556a6371ffc41f45ad8c0a106c211856301da16bc2d68082a633205431d53178be21b2a98ad0270dc14c4e33883490d994c460b59048a61f4334370530d8be219c4365530b88a21482984c39909254c1e8668638a60b051435381098252041e08481070ccd4c0e1f5862f259d4c0611c92ff83e24bf631482a8a5f74bc438944258ba6177c20f441d884a176420e52f985b208fc19f52f78f2a1d0a97ac56f03d14bce30385648637051410b831aa5e31d1408f52ef81aa00b402080f70e361cf497452ed8bb617a421052eb82fe02aa974c17f022d4b9e07c8173022d1d3e3db874ea5cb16e4971c07d09c54b86079846ca5bf01dc27152dd81da11aa930c07d24c1003608f800d03cd4b6e0a781b8a5b3088416652d78cb2123a96ac151259a4b4e03d81b8a5a3174c2ef8420a59f183492052cd82a2138a965c08100f211aa964c0ef059a01f40dc52c781d24622962c3bb0e3d4b0e04082cca58317642f4827ea57f182c36e52bd841200c4020813122254aee24286668217042c047833502e14ae60858666a56f03dc08b472f838207720e8c21303e5018e2af85ba80c3018402f806303a21d9c3a1872f022a001c05252b380c2017c004800d25654ad62588128a56702949318116a56310d425a83a8a55f023c05a52ad810e02fc05392aba28a1cca954c6070bd609942b252a7822a49cc09046e38d824a9440d879d10c21b8a952c6490ca2410e8609043064949c610d81dc87e70fcc938502580764092951ca21068a2c12950c0c706ed4a7e400869aa53b19e426084a0a5371c8c41e5299a2be155a94bc0d1019e3c2a94ac14b06394a4e04580bea52303740698dca9c6700bc01980311c654a3e1e18d22a51b345c667856f1a553ec67878fb10a3e3eaa84fc3c9213d4a2e400885ea51306ec0e8528784d6076a942c34b12d94a0e9418345068e256a941ca0b06a2265a011c02320d14a061aa895aa4ff1b9c8228526a4fb2cfc2228b50a4f742849155279846a0cf293bd0a10da149d607480b8a4e71cf43a352718c4e17aa937c6212181211e2229119108e49b63e187b8a4d7082c889526986e208ec87b865b0681499e33486cea4cb0cec19e865b0bc21be2931c72d0e81498603b82cca4bf08ec1a0525d87c6103292bd11324ad496e3108a5aa4b3055419f52578fc2132292ac60b06b21b62929c67f0dc949462fe86d09633192c2e384e6961f2c642228b0ea49f182c36c5201897a4802926c681158941963109064a4970f6c2dd5249839e19cc2ac52478b9e0cb2922c349106d298e53186d8a48708c41565241846217aa91fc1cf05d548f634484db0d6148ee19a8666a47311a427552378b96139a91ac5fd175529863108a608dd3056c37451db8ce2476a8ddc5fd237548ce33890310ff148c686c861ca45f1514342914ea14f188c853522d84820cf2915c3550ce21b3a914c7231095445688a81b0a44f19a48d8522585ae0c9a911c5890ac9298e2e985db14c5488623b848ea43f0e44246521d80ee11b290dc2770bd54866303856aa42f0b5419552158c5e17aa909c235067144e61e282112272116a908c6750cd24812907c5f70cde1b2a906c23f241709041655209812241a28f7c68b23dd481e2d491aea40b40c427385bf0b8e1b2c85086e0a407409c27385c70dc148062c486b0a3ff008416e51fd8b120e742bf51ef8b5247ba8fdc3ef0c0a0e648dc852b083547be2bf85850ba618a487a91ef03e547e625e8698a3ef11e424651f5a1421b328f9c6290afd47c60e081d8a3df06f42b251ed86fa0ea28f5c479237246bc1cc83db09c605342495167a36211148b38854a3d3189434783cd07b615fa8f3c6250d1e161c2bf82190b75))) (q (q (ReplayFast.packedGroup 6 0x4cfa658cc5d196233ac1748c5aa767033c62153b185ca04dc08a53af825a4e7607b811e976f164c5c14aa38b162eda550c54b0a9a2a845528593154545a69ce916919794eb61749288a757444c3a08116983f321c0ba8c1ea7531e4c18952718a96154493853a380fe4b4a558c19305612aae5588aaa98bb4e8c62e82e318a94e8e17282e71965055e30581570db94e761058205195931469ce818102ee31429cecc5d02e6321a9ccc0d501ba308a00cc01900ce02d2796c7811921339e04680c898b33cb40fb49e593ca339c1008cd293cb083c1028cc082b30f344f241578c16443c0ac8c5902ad0c7603f808106394cae31b8ce49c0317bc9954c63825e04d463d814318c53166380831682b3182c0ac910e989b01bc626415982b214d40ab49e38b162e524f0c12122ba131a0acc15919ed24162c58b8e8583164c2cd89e082b3055c121939d04224e8c653813b02b21a5c4f18e05273209d41378e0118aa316463180310a6e31841e28637120a0b02700d3971976339429b82e71c0234820acc1570c16443c38081589563162c55853a3a746329a9d2c0cd22254e8e9ce821102ae147409d8e050e021e049d193a502b14e9e3f084caa74b4e6434b93a50a5a32329d2d07f00d21ed29d1c14302ea31f4613804104ea09bc65d8ce50062036c0ac81b5272e1d74245871f078234423c0c9e30f014e769ce8d2c828705040a153a18e6202f29cfc30913014e760ab854b0a9a381438085b0a72b152c2a69394a737152c2a89076a73306ac4a3939799ee1a5c6945395a72a2f9c2cd8beea72b16342c98be8a7270c2455f53918836007c05a4c9f8aaa327a4f1c54d13c6164c4d5538f825e04829c6c045008231da160c0db05814e2e330848ca71302d49c3c01f02394e0e32b86610a9a153c25d843507554e068c481b9029227a6330848e82af055c34a902b1a5a4e042a5854d171a16345c249e38a9615344f4858d13c54e062a5854d22db164c2cd8b82a1fb15342a881f6a057152c2a685b09c0318dc5404de19a42147c6944c538a96154410f81dc93df11c427449e58a9a153c25583ac90e74514052487190e221cc041494387a20e6a47fc2f518d91ed601b8de082af055c0ac4783997a319c1738cf88f03152c2a6859193ca27bc2c589ea86f7146428b83d725be11aa0acc54d0a9616c45c78b8727022e520abc66122c6182c88786fb02ae0d64700854b0a9a05645c589b317262e642c58d2d20561aa4330878082b338042a5854d02b226ac4d6878313510566700854b0a9a05645c6890512022e143da8d2d0b1e16441bd48fd90ba23e6820832686f7090c65381ad035e0b04672826f06f64e223dac901120a380412185890d5240ac13a826f194e34a465d8ce5035a06bc28f8207058234841d983bf01da11b420b8d1082b338042a5854d02b22bf457f87838bde162c69686a90c26329c694851f260e44720acce010cc205642c486a920561e066538d290a3e348407683d908da105c24641598cae34b40ac89470d6e0dee6538c2702fe05d4632907d191d05661a1854b0a9a090c13a826f02b223d447c8a7d170616542cb8ca719ca06b40d7871f0f060af40e6c36922da20da0acc6610a9a162c2ce859f11fe29fc0ac808f21aa073407f8c530d5a123a0e6c15902aa153447e88fb035a06bc38f878320a20af467241598bc619842a684f116da056c647415786b20d0c2a5854d0c16090c5be87b51c0a250c4d38b7716f22bec5bd858b1c0240ac1378d2d16f629ec4d386610a9615343548157270e16d20abc54d16f2152c5bb88f111da17742f2854103fa08640ab836306d20aa452041578b1617bc30c867d0ce60b5435e90fd10c2217c42e9161102a453c82085570ab218e431d837b106e0c9c0e680df057a05640ab870f0f0140ae2f28d2d0d564e24140821f2055380670093829287152c2a6807500e616d44a153898cae19842a5854d128e1adc876938787aa12329c2cc2702fe31929c1c657189a4e0c0dc8dd90d6d33be658855519dd4e0e6269188928f329c613817f02ea31949b98c8e928b27642c589da9287152c2a689451286251c9c0c58b1a593806700814f00de06e29bcc71f26f14dfe3c282bca6f7054c041822126f54df60f28988a6f70874140530582d2059486a5077843a0772702c60b221d314e64d8c9505ce314a700cc4d25b537e611283149bc303fc04790d49bb3152c2a6807f00fa16d2626c07901de03a481548bb80f206e23dacb8116fa182c390c6fb221d1ae63f7912b064d15f61f284ea896703cc235431b8c2619d48604051808201446e041458e42131a02ac5d30bb60ab2028cc4d189601140218df91bc212cc2bc857d00a21ac435984b1260901466258c4d008637840228df9096615f408380510d723802028c1450aa6010c6f0831b1bda312c62680451bf212cc2be81070af238142b6805500a61a5c2d387b50fc24dec0288128828b010c6f0831b1bda312c62680451bf212cc2be81070af2381484b8dd920ee380434b88bb028a0b9c08e8dbaa56b071416e5077808637846258c4d008a37e4259857d020e1ae26e9d09726ea12d630385628967010c6f080451bf2313462584b503ee00940e284b320ee04a235cc147256912d60218de120ce37640228df9010201f425a8e0109620eb40138128896b) (ReplayFast.packedGroup 6 0xf1438f54bd82f235aaa5dc16b067952e62c483890ac552de11d836f067952d6345857ea967196c35b54b18c46206aa57c1c904a952b6025804d0b0d1dbe2f4828083cf079c3b7874a8533079414c54ab88a6035431f94a98b8e102aa53c0bf229206ca2b3c6050acd524e2a29492a2e3009c0149170a94b08f411c802aa947111ca0d54a18c3643c2a4fc615292d527604c83fca93703748a353218bea073c2cd93210ab219348b554998bde166c31c5497888e18e2a4ad297264b4c9431c4edb82e63b6aa49c683229d5246312868f0b01523e2ec85e90509523611c81f1038d522e01c803504f92ed62f985ef1769522623083eb08411946328881aa90f028c30082569af7391c76a81791af552167308d8f02fe3c7aa41c601103552060c28f1e86ff0dfc1fe547f85a60bb2a3ec3e509d9216630a8858a8f708ec19e4c098b363022a3cce4b1dae05e46c05477882610642f5525f86e2497aa3acedb1e3205d46c353218bde4c82a39c3e309d951c604880b4a8df088c166546d8bde166c94b93250c7551ae07580b8a8d3174c2ef841aa1bf182486f546787124a5aa0bd417067d519630b863aa8c71a2c2c054618b1207242b2545f9e1e392c0b98ed6a8bb395c76d81791b0d516e0769406a8a7422c15482b10436514a5ffc59317fd516607982cea8af028c92250f5a1ea07d2a2ac41d084200ec1f65033a1ea1594819856aa8a703941674e318ad638c40ec4fdb84760dbc1a045d187c6174440d912b0fd63f6a8eed0d308e2477442e5451a1d613aaa27c08f016d4cbe31482a9265e1602a26c5f70cde1562a25c60d084551262cd932306354c6630985ef0636166c98c54478452464aa22c5f90a86073c114835121e21dcc81e543f879e0ea29a7c6730b3650aa922c2b504524d3c12b47ff8bde162c3ff942c90af0d4c11482b5206a464c3bd8856a3eb47d48605129a62644a4922542d8b161872998c2d5068a4cc2a15c3090cf61a6a1f9c54d07e54ef609a93bca7a70ed49e953b980d64ee29a1c48526851fee34187faa553152c954519b809a466a40cc5f3103141761f1905c8f431a043d05403878e50b28a3c0fb228d4fe633a9402a5df04bc977533f8c3e4cfa972c3db25c94a962e192a4a79b0b5ca1f536b8c264daa091c13302454eb609b942aa743034c9fc40a981ae02a29bac0d32799096e099825aa5eb07fc9d64c63827a318a974c13525d14ab606692aca50b081497a5281868a4a1291ec3532501472633b91c88dff1bfc91e426b81d609aa031c21f00c54c761ea9374a51307fc9444c4d8baa313294bc5ef2639357630d8d5ca50f086c943529181a64a5a421c0df252120d633e8842903f04b441a48118d82207a3bfc22110210afe06882bf27421dfaa21c70123214f2604693c8812f039404b4051807e0142673c0e119cd47b61e491eca1330f2484c508b8072422aa20c62f018e0ac23d0c3670f4242b2a1fc22b06ce0c92a1ec15b09d550ee11882a8a87344bc195543788d24302a1ac5bd0b82410a3f6c2210fd9160e314858284d7086c13582cea867088c2dd54318c121b72a17c4890ccd048e24f80fb0245467e0128128a2bb0104099871e80b308142aa81bb03a5015e07280c9012e467a000c00100ae0164264915d024150b6108813f0e3d001601987a70e3e00141c652b381d6501a030d2b300c150ae173811aa85303c40dc5427a3ce16c2a12c5d30bc209faa11c0f12311026e04e809b0bd55086078846c83a306f40e8541f8bfa0f8c202541d8c5a0dd437c541b87be10129fad0cf0c7d48a68ed82d324514b7e1e583aaa5274a4c07d93f4855f01ec96f42a7855e178415354198c061b72a0bc5db0db9505643286e6a82721748209224a82319c49b2540f83ae071aa06d0d506fa199c16c802aa817214c8b0855ca08b42bc8228528a8130d1c1935407811e41a2a02c5f12625500e3349364909308b44245401831613c295cd027234149ce07b9272a56f04b495b410d821a4ae29ffc08727fd40fe302903e917701f445d53ff819a029a9fec2650bd54fee0dd81e6a7f3022c9e653d982ea00b406e812f27b14fde7ca82f31f11041e3508106850f1a5418b427d84fa176c14353f5a096047a9f9c17927dd4fc60ec84b503b94fbe04480a6a28f04bc8a38120a7db11e427853eb8262084408f8311273b1e543a65273825a49cc9ce53e9810e4f9e06680bea7cb054c84053e3811a038405a53e181fa04a27ebc08f1fad4f7e02292c48037004c00d8082a5ef4bdc08d53dd80ee4f6e03c8314a7b3010488a53d786fe0e6a9eac007014d4f4e022837923b14f463138580a5cf04d497353cf821a11e40b840918122024c2f553758abe0e6a109c21326e94f3621480bea7970a4405e53ab805e4eaa9e4c0e120d14f1e01a80e901054f161eb853708d94f0e1da837907460e349e0c7a90f65096e24f812081530934054425384a6170412d406387aa018a9dfc031026601041e3926a83ab07fc0dd81d4892311dc2688490a4e749cc08b429b81b64de204bc097053603229dec1b3212a045a6a2c08b017920e641c8d4502ee352a60fcc1f030605dc60953bb84fe0a1407580b49013127c63f47ff8ab21ffc40452eb81aa4baa4ebcb770b162de24a2c94513ad4ee6023806705620b329dbcafb06ce2afa9dac613088e)) (q (ReplayFast.packedGroup 6 0x7242c490be8b9b074c543860b0dba0d0caad8b990b9a559627c8b748b9b074c4d982d70d8219ec0ad88070b9a55945c5865508e213fc5b355658cda19ec9a78845107e45843c38831252e0bb42379563871255860888492a9b30c5ca6c548181ee4eaa3c6d0bf0426160232ac66d0caa20c43c6883f05d6518434d51fb82fe52028f5d1fb23d5546633f95188aeb19f42ba52418d8649025dac5f1176949262fd9248aabf14ec9b75077838241da97dc04325f548a63389228a81b0134a06555d87c6102a8b5c5fb2492073c8b55467a2c2519a8a6d14d107d30062c68c00813302641bf555b86122a1aa69c68f29a555663f487ef229e44ac2e6832aaa9f01fcaa75557838607eaaaac34912d952ae06d94aa894b011402084a4a99b180ca665123a2461482232c07708c9554e222941aaaa317bc9a8c59b26b64d44aa5554f80ee119aaa6c7f50a41552e30a844b0c7152661c48589239945be16b916ea537150c94d935aa79b2e2c2cd8b98a54f03dc95351c9845a0c9242cc5f310b1440630a844b293138062ec86dc83a7074c880431ba2be1b2a0e9c1d3279a0b5c33d836710be1e3c700885d20824724aa5851d283213e4aa6950f1122285450e831b1431553643a89a5135a0c6c4d4554b8d2a074c36f91c929d14f368e492bf03a5432e0ad90ca83a7074c9e6954986920d3c4b6542b88e22d724bdc23303e50bf61c4848c83a72174820897b10be20043c783670cf60b5c54289b1061219b4a1582fd05f608140e9554786fa0e6a923d04121c2491aaa2c30915092ac60ca8ab0aa87112c31f554188a217cc31f54b98c2618e2512c5f314494d7e30f9482a6ab4d5415e507b8d8e1534314907aa63311149af51f9a35e0e642c491f90919278609989e0a54b11342154e0180860104180474d8c7252e4204431b86ce0c6c42f880110c2458433d82d70d82150c33593192892380494b935b229e037c186830b077e11c40a241d390be200434e8789068e410c17592a505da074c24d874d103d50260ad9408a48f491c276553fa65a1872a9ec155209120ce4008832aa77177c21148338a8619ac4199534aa7319b4a155537889610aaa9ad29726b60e2425e848ca6b719ac9ad4ba1889611445d04a8988a22a22a8bc6c32a2d538e1e98492a9c3538ca8c51c9a9c20d0c1b393cd2392440442e9041244a54b6a9689b0a9c3143c1a1836705ae19eca7093cd286a4724a9a861f2182218442e88630f7e410438b922502aa41244d88b4303d311140f4553586864f348e48b54aa6718bc92141d38376074aa98c4c10a4107a60f49056a9c347241a193cd16fe140ca70552f84860d7aa70d4e106864f348e489b0a9c30d0c8e493cd06ce13e4a70885d20824894a96c15b16e553861b3867b29c154ae89588650f3e43ac23890c12a4f171c27654e1aa322d529e6c67b0cd242b28e4c6950dbe549c28e870b279a5384336836705ae47244fc860b0dad54a62c98d5caa4f5384336836705ae472427c8a7aaa4719b453d54e186860d9c16b867b29c220043c492a508de548c18482ed0d3a044425e848eaa470d9c16b952323930d0c5408a7923920c6aa91d3cd06ce1b7c34a84f914f61c2c8c886d72356182c50c8a1d2a4e283a8e4c96d10ba056c47c41e982ea149a0e9c7710ece07a48e481d2a79b0d0ca9193ccaa4f11447005525a3562e12a39c15b28e5548e8958865220154862e490c0aa3f112c2904a8f8c3e2a3a136c22b04d9546630f90c0a15b0b5c1b394350d9a42b4a8c426d8c261e8212ec25d04da17aa4bdc3672a1e4cc44bd48498c422122a8ec39d08550e4e30283ed00560e4c20d548786a208a415a9486aa370d3c4d35519a86a47d2856c84b0b92417c85655178c5e4902a8ac797064952562cd9494941b283481a8a70a46f48dc98b55139ffe3b0c17c8f84aa23184c30f8bbe8f6f012402381a8801f1edc007550f86964f32a86c22b0f4147f61ef863923fa10aa91bc8511096453c8829236a65f08e4997531b8b364c6c94b550b8d8208aca41c3df2905542633a90aeaa0f20bc23490d2aa0b184c869409b813605c2a72c6bf0dc2217ca72885c8ca30d2c11585f50ca11dd62f782b524921dd48c95503839e492440182eea0870da4310822d2085540631086e085bf156416f869aa9ff453c3f484e6a9fb17a415654fb8c460f7c87854b187ca52c2a7cc5e1050553de30f86e0a9431514a5045758c3215d2a7ac8552455468e8d186cea9e708b41954be78b362f9aa78c5ef10352a365d68bc1088e2fd2545ca8d15152a6e0498d86951b2a6c2238a8c812702dca27809309e153be3488666a9db072417554eba04e1dcaa74c70b0db5539e0b58fdaa9cb453c8709236a54b1af49524481a236120427854e388d2435aa70c79b29c14a969528655229e44aca70c85f26a54a962e692a4a9bf44bc27654dd842a0b12a6dc6c50c5a442aa6cc35d1f79535e0b7816d21a94b0e03d92c2a98b1b14316907aa94b3cfc73d817f1b51120ea6283408903120424194a50bd5535637881a89ab706146ad53478cf64d1aa69c6250afd490630581572481534640a87f6a99f180c2b543218642206aa66c03b007215aaa65c3ef084153263df8404a98f151430d83e51035531611a83608ca3194419554c38b165132997c1f1265d53061b0833ca97f) (ReplayFast.packedGroup 6 0x56ce1109458ab6356ccad855b582ae288aad9c661091a344e3568316997f34cc6898555197d56c66ec854b1a66344c65f85551715568ead18b98ab5f058c0b390d4827304e45ce4dd9844a376418a54d9960e53645cf47118e222b2aad6cb0706ca2b2aaccc54b0aa256622dbc54b0a9a08941ea85b6990b320c642824d182556ae3d7885120690b16039806f058956a66728cbb049a309a663c209041a32ba20bc417073512c62a6854f09620eb264fccad0aaa331a64acc9f19292abe2a5854d154e162c557431b8636155a5e5c6110c2a2f2aad3c0e10105569616a834905d5568e543939b1816152c5c5854d1446073c65e85b10d5632fa995d32b1a5933ee0e78a2299d332fc674824d185531a665f8cfb05ce31a2ad0c54b0a9a567e03d80790b692ffe2a68bfe9817152c2a68b8b0b162e4a602ca4d056a288a5ffcbff0b36162c6054bff8a9615345ff8c04ab3b18dc674559b8cae1acc35b852d0e11566610d81daab2f14ec8c4559599761554688559387a6123a974c00725d1564635a958f87b616d2ac6c3d708d51dd61148774ab170f8c1f28b32a26b0f5c89a55898be2439a2bad11d21b215d2ac3ca3f056a2852ac2cf3f2036147c80b4f659f5e3d941268da28907120c19d558389a21ac2ac0c701221d48462389210aa9b553487087150c8b449c32291b0aaff0f7c99f557d9b463bb40bc8e76a0c7187c831557b8c4a1a3ca56557987ca4772abbc3552ad5529e0bf8087294d502616a9408aa570c5c7e05359a6b2212a3ccc34f0f31491e33891a6865b11c4a959247065a2174a90547d88e251f2abac3cb075955ce32386cca16b1a0c85a557182b6485aa78c54329e143be2a185f721de3d4a3cbc84b0da1103e3cb832a880f103c2df8406aadf15342a585b6aadb0d9c9b5556b8be21b32a1fc8630f3e0b5c9a9c68126a516062c38581070650faab4c15529e5556e10f81da847f0b6411f8340aa4f0e542495515a04e4414238952721a542d630d90b4a4471b54911863aa9db023c01545bd8ca619142e485bd2a2947568ea94d2a9bb166c2c68b8c905b20b431d50c78cf2431aa4bc615292d429e2a190a6a9b30d3c4d954a981ca0a7ca6e413982722b2a58ac36929512b4e56981d3162952a61b58ab2a92f166ca4b528b84b2035c12a5203a20a480a234c46929ed429e2fd90a69f3319d4a84928b26b53de633f89c89be33e646f882911ef13d6611694b09d8f3b1c7ac4ac78d022b1a190c3210fd5513630986e6a86f162c6ae50ad8d0242b29e6d437105d45361f2914ca64719d49919508a53f2dc42cd8b6a9807164c2c58c02a42b0f341d651eb897a46e28d2c5fd0c9619048d29126a2d703bc167515fa4c64ada8a6c61f23b9446630080a320b9432e22585f10a42213436550638cea1b8267ac34328611db694590d2801b1d243b6800c9537021c05e491784de4aca3dec3d30076011c07287ec8cab02dc05c944f28d649d400f8077023a517a206c0eb059d0c2e051860120c504e64d98139173e17345838695081a2dd423c83172ab62a1c169830b06b2288c32a931116891a7e2a591eb095246e232ac3ff01462a6a185d41906162e2a206ca87081a2e2c09c8b9f0cf60b4c184866d0caa50c48d7903f068616240e4914d0d35195634a831706120b4c09c8b9f081a2e2c30186bf13661734583867b168a1a7c5c0941919ea0d0c1ac8655144611bc23880a316ce361c26680b70172123c3cdc01f0f1701dc08e47578146362a34fc51d0d2a04e45cf85cd160e1a7c511875386b253a2388c1e517251a7e5a2866d06120b4c4d985cd160e0d44051869f03920bac3c587bf0eee446481e825316ae08a415990bb14991a7e5a286011366028c336830902722e7c2068b8b0c0619ec85f856b0b120e2492e929f0f7910364d98139173e1734583955b150e0b4c185c66b0aa64f341858a23061b0d6495f430b86a245aa0b0c7110ea6058209cc9b3173217c433481390d95062611d92148273214440081390d3e16248d793cc82732e642f88669168a46c442987bf0eee205409c8b8108a20c2c51183570146102c20781890b9e0e242c493cd207a07242b4430b861a2d1209cc13916890626a548638827314745cc86692362214c40a87770f7e17c448b89130f3606245ab84f516ea0c34511835701461034205838908a6113c09c8589279a18dc2b481c904a504e633491b110aa1d5c42888010cf61a6434d81390616469c0a2430d8cd246c442888010f120c3434fd539150d0c363348589279a181caad8a870aca0b4c1aa94ec83132e648688615088e528c51186390712162425a93cc827319ec186869f027a04e40c4483388e2435a403d44d22be483a2e6c5cd0d2a1c140e98b9f13660d3c18f955b29b117360e989b31066288c2e68b81100e1e743cf87bf21d655a45a2911916ae432c2878b74aad31a54ab3c70b2321448e0ad857c900f074c4198a23045626cc1a585cd1702201c0aa815b16ea4124287850b168a2d5c5b39119088a130489148338c16173434a870b221d1e6e1f183df16ea13d45ab45cd83a62e644d982d70d820c7c33d85cd1446559c3ce879b22c220cc5c5835b2831559e115834b100e056cab245cd83a62e6416b86c10cf6182c36e955b150e0d0c33685cd0f3a1e6c8b08789100220cc17595391716)))) (q (q (q (ReplayFast.packedGroup 6 0x33f435b8d11082e37840a187811552323a3c0c7811e592aa600d8cab1a22105c67e928f1bc2152c2a8919b02ee077c13a8d028f031e0400d8d110a9a31fc5549147092e427a8cdcd2d272e325e6948cbb192e31f28cac6732a0533f62a5854f1a220f541cd83ff0036105c6f0854d1a5204f467e9099213e109c24b8d2122770f0c22c913b098d33f668c8d290772011400d813d1a220f5420b8de118a632ec0188cfd03fa4de28aac0db01aa306a89bccf90e3645140538c26a1e7570468b83c71a3533e609e812f18f533b631b8c3908523372662c04500863322661ccc51a3132ae09e813b19e53156018802d182d2bae06e93b2955700bc0188c54955332446918c7f1012526a550caef0b162baa404cd2b1012346a19cccc3067233b229ec53d0e19278663f83bb18ed05062a68aa1155605042cd8aa88037344400d89e1194d312e179927293c3312c65589e10cc233e2625cc4b1957152c2a7807b21e5312e0a489e18a6a06e2355c0fb13c116de35585b68037006c6258caaa1e70e6c2f185d501e24dc2876c43721312aae2a68aab154137669ca8b7c9897064c6254d338bde52523a4cd230852346a29cc7490cc2123c07885390cc24624247474982921d2267fc43521310e5e2a69099082e0e5a67ec54b0a9a16d25e4c5e30baa10825e3cbc902822f1a67dc12d290133e60a8848e99b7152c2a690ec998b34a424f8c7c8fa319842a5854f2b260e6a00dc01b194d096e39893a08037344412d801a8f9b34ccace8d268037006c3e692d30a6a34ba3e6c5e30a9617542a7839b084203c43e6853923111f36330848f0baa178c2a5854f07363314210401b8a96153c03f807d00ee054400d839a8e9314cca1443978bc6152c2ea854f07920e6c21a842084b734442a6825b2132145484f425b9a32336c68880e904b614bc8c4425b99f203a467e83ff19f6034c1db818f072e06e428e84590fa21f343a4873127424dd46468c6b000e096a1cbc07d003719841cb848f0292006c08e4cfd8cc203a42a5854f073602d4247807f270d33e667c8cfb882e348267cc54d084e42642148d1898b30bcc9f544178a96153c1e884168bef14e4a11431b8cde17dc18d41058092041462c4ceb8d5216c266dc18b194d331663a853d1a5d32ce95580a4993b195c3308049009a12ea64bd3bf274d321e0a683d709c503f607e90d486470c8c17c897e98eb0524a1448bd808e22f2639c54d0a9e55d262ec2f1145d31662a8854f006a53b261ec215053e43ca605c08901ae0292600c83f0d312abe3ad873d27592a9e3308492946b021c05249e381ba06ca388c043040a1c6a342c26f058d02ce04680b28b7b0ac447f82ac85470d9c51a429d96d6073c50a41a1819e036c61c41418b1a278a093c711024e0d8c52681410bba17942a6906724e20aa20a0c1a1192e2b2c09385e50a9617542a6855105460bc414e8cb3198a31640a0429d853a06841ae429d8e220a7452643ad8c76433cab5433985f231ca0d0ca87075a0ce41a181a115950ce609383630bca198c19c8b068a8333e41788cd2875b2b2c0ab8a23150e0d140d0412795961c445268127053b24542c741278a9a2e4c342854b17160a745cf866f0bee1aec1d682b3024e0d0c2a08b0705ae3d4c4298851102a453c2de8b99181618ea47fc54d0aa208540fb458f954e012c2c747df91fe326a2c7c5dd0bca0dbc89b8aa6875b0eb414e85dd0bca163c155818d0fbe04e22c7c3ad2b6e069c2c747df8fbe566a553c6632b7122f601b85510a9e025407f802a8b1f17742f282a9031a343a1d6c71114990afe2ea910e85471f7c67b429d824e0d0c54381a18baa443c2a881570a96077c33082d3171604e451181410ce617ec5cc8c0b197a540c35481978222123a0c6c54d0aa208640fb41278e2256fc600812719f905065438cfb1715049e09381a518e9049e09387df19d6152c2a6855100820bd40988cc503ee07ec151829d03fa086461e8cdb1a0a034445e8aa7155e163c8aa41278fbe33ac2a68551060a049c66281f703f60a8c14e906700fa086461e8cdb196234140a0907f190d05060458c0b057d049e3ef8ceb060e152c2a882f518ea049c0c6807d0282077462e41278fbe33ac2a5854d0aa2153c07e8c5d18a6077468280810ade33fc09383ac831b065c0c681a1190e327461e80cf1a8a1cc43ac81b1023a314264bca87173e0d544d94c018e2229344d985e50cc63004583836f0671300618f834b2b6a53625ffcc7118fe15bc63b48ff91fe325a388c2890a9a15440fd871119a11f7e6ec8c010fbe2ffc26d919497ff2ffc69947df98021474ad893771bb2195c33086630cba152c2a6854f062e1a5435695a307360ffc24795c3084e118427d919b0a6a2e4c947928d180e56ec63180dd0fbe1162ae1cc0109fe15345c98dd90a9a568c2a783ab26ee4a345b395c31a36127c0a18c7eab87152c5c5858b1731568e03f80810629469e33791a6980b30145cc4c019802055cad155bd97da162c5fb52db829e0c5403c92daab7756f468a4c07ab763282600c7091a5d2ffe5ff854b0a9a2e546008c06a51f4a3c1e383c51a394a3e9478d2aab830eec1dc8d2aab7f15345c955bd9a4615bc66655bb992e15bc654540b8bee19bca05920ea6ef15342a89376ab7356bc7ed55b1a73656c2adbcc0b1731) (ReplayFast.packedGroup 6 0x245c054801b09961c446238c8f25ce056439d825b1a311c4600d8d11082e132c575813503fe245c2a8854b250e02a41e98cb71886322c01f815919b63464691820b07760632265c01b026a07fc48b80eb1a22105c23080a907a6122c01d86610cc6011c0468c3d21aa03d408781470962020c6628d1903fa088c26593ab076e0eec69144cb803604d42308d110152011c01d808d21aa03d408b87430f2a1ef42a8854b250e105c06e84cb196e0b9c67841ff81d615442a592871a22105c23080a907a600ec26387110f7a1fb42f185dd009a1104025803d0092006c57581350a9a34640ff8cb71a0231e417492a711720e8445a41ff876e32ec63e8cd103fe33ea388c01b098e04d468880a9091615442a5928715561184658811b0e821d0c3ca84cb0e2232ec67b820902b234640228729876e444a388c01b098e04d42a8854b250e3444054848b1962118408d87430f2a132c3a08aab082e0f4c6788cb70412056466d88ff198a345469183bb2225132e68884170036017406e8aeb19e230f41878ccd05e2069c68544c79a2202a42458c6488c33444054848b00364e1422e891718ca006c0c08d0288bb3444054848b08ba006a22cd39b195d0e5e97480a6842f1c6c8a281b782ea4fba0c6c17301ff03e49d540a98036198422c848f01fe309c0ba8c8f20fa02a407f801b031a06b40d786611a22123c2a6802d02ea34a46968cf7191e0f1c34b8211117a311c01f80872806019439a87e327ce132421390990286330a0c6c0ff0cc2123c00d81b7005a03540ba8d29191e04f445e907d188e33dc01f80a91a5a0f1c34b8211227902a600d80ff0cc2344426383d1091e05d464788bd188e021c83e8cf701aa152c2a7839b07fe336c0c68c5319ca33446638cbb052209349aa80a8836f116461340ff88b2309c00d8459098e34441e880ff19b645540c68217027a152c2a7839b07fe15342da85b103fa087c0db851d259633946688cbb0086093421a9071077234620dbc5e50baa0a0434a802d0036455409e854b0a9e34441e8839b07fe15342658043072e44f44ec83b908c242640db44cb998232b4126895a872f00b400d9155027a152c2a78d1107a20e6c1ff85d50a9a010c89e83b9036e42641cb948926f90e5e2a5854f07a20e6c2ee85e50baa153484c90ed29120aac4b441b799ba32d412681b70e5202aa07fc01b042e04f42a5854f1a22131c1e8839b07fe198424784590a9a15443c0915501fe07dc0fe8c2719ca0e5c9c1909f21e64e343a488bd09950e5e00d8459098e152c2a78d1107a20e6c10b80ff184e15348338c550aa207dc0fe81fb0f02455409e83ff0cc2123c01d80fd010a03140538599072d03fe3c08459184e279400d845922aa085c09e854b0a9e344426383d107360ffc330848f007615342a8802d0e224e0c84f90f3198a1c6c83891450486029c9ff808501121f4c86a80ff03be32123e9c047188d1e0647f84590f02309c47f801b042e04f42a5854f1a22131c1e8839b07fe1984247854d005a03543889383213e43cc662871b228a029c9ff8089188e22f4647471180360354016813d1a2200ec07e8085014e45146968cd1078e1c421cbc39721251e062a5855103fa07748b44749805a152c838871f04860934395908b27de320a2d0c54b0baa1534a4489448b33152c2a6803f11062214624858b110d132e016854b0e3e41c43958243049a4ffc8458c34872f34442a68cff21e5085e2a5854f1a22131c1e8839b07fe198424784590036309406a84cb0e4e1cc410b8cdb19c20e5c62280d5031a333c1488a9a872f131c68883d1042e1984247854b0a9e0e6c1ff8459184a006c06a84cb228a1d6c02380e7072e04ac655822520490e5e848801a842f198468884c707a2123c2a5854f07360ffc22c8c25003603542659145072e00b4695821721e6333c63187108997029c9ff8089188a22f46464217898e1164612839721e634ac68b804500360354016854b0a9e34441e8839b07fe19842478217188a22f461e8c8d19c202241078143226d085e06a802d0a9a15449ff872b03ee07f410b8cab27bd0e5e1cb8d10898f34a400d8d2101ba34442a5854f0baa11642f1842107360f241d987d11bc204f426584c70fc2452c3ae859913c6309c68c802d02ea0114647911320fa084467b45999a22152c2a785d50bc610841cd83d51a59132e00d8d211a22152c2a785d508b2178c210839b07920f541d9808100fe1f4469684cb042233dc2a68551273607dc8b444cb892e16642a585510996077462a4599a7c24e32265c13d01ba378488987e109961a5494a939688b3006c688841708b2037469044598cc21164247445d991e05cc632445999fa344420b801b0bba178c3c088bd020a1ed40268c9d003211041ff8459189220243a4892888b301340828cf9251e378422c88690b321f4c3f1845d1a3a345463c849f098d166601e854b0b4216342cc886b00c9168601e854b0a9a253c43685a100c921a62a5854d0b36164c4a74459809a041467c928f1bc221a43e987e3099634746228d1708521162434c5e30bba0134220804b007a041467c928f1bc2153455489e500ca21a4437886d19da56ea554c10519f2152c2a89287192d1e06688841719fa1e049cd81430036318c9478de11a5a0a1c64b40fd809203f23c0c01b0cae)) (q (ReplayFast.packedGroup 6 0x49408d8c3f003602a408b8c490aa2152c9438c350aaa017c02e8c370ade068414385a7101e1d8cad9824300b106866228c490cae152c2a686b71876050634b8bfa824b033c027811b187e006c0548117189215442a59287186a155401a80cb0a9a0f5c0928c2f11fe30dc2b7894f0fda30ec17a8ae8824b0f5c00d80cf009e046c61f83790152045c62485510a964a1c61a8555006a017c0658049028e1fb40418c3b042a30dc2b781250f5a0e3a092c1bb00be01743b887670fe207ac0ea83090b4d046e21a8124823310dc092404f833a013a07bc68105ae0cb2027c047006a023486a80a9187a045c2a8854b250e013c065866301ee10e406482891076046c09281a301ea006c2f186610a9a31ac6378c7118ee2ffc0dd8379250a2bfc27881190ed504962a6854f25bd046e054808d019610e406482a1051203dc023803521aa03d461e81170aa2152c943805b00ba31fc6698c91197a343c07e8c6702e6046c08a873b0e821da43b293fb2512150412195b28237319c2a8854b250e32f417487830efe341208cc01b0066152c2a681bb0aaa1c3c0af8be4822f0f6466d40f78aa202a42a59287011a011c01a90d501ea02a461e805b00ba032c65d8cd1037610e406482890542343417c80f383ce047a054c0db0342037466f801b0712198424683d7019610e4295846a814f1d14092401b9a22006c05380a922aa105c07940a980363444054848b02324e143e884c7026a029c1ff854b0aa203dc22e81fd022e16640a0825b0e561cfc08d92b7072e07740ff916926ee1e0a0a0c20f0422082c22c8cd8822f02a40538c1b041e050207bc119098e3444054848b0fa20ffc00d80f70b32056461040f780363444054848b02324e1408b87470baa1f442f18421098e0ffc2a6878108c203dc95b8741271e1cb424b93ff213e3082230c0a902b231dc0cc8c8888bb006c68880a9091604649c281170fa2131c09a802f07fe01141ce871b077605042cc825b0e561cfc95b839703fe32440cc89e0872f32040cc8c9284b7006c68880a909161f441ff84c7028216649c280a70a9615449ff92eb04861d0c0ff955b19d107fe2a5854d19d505062a5854d185633ac61441199a2202a4263801b082e04640828c8f25ce1d0422e81170e660f4c2588d19008a051c0248135005e00ec69083b72742444c62381fd2b4d046668884170036131c09a802f014e02a408c87411a42339463e80411a5e056468c83b72226083c1068d2d0b6e33da08cc01b098e04d401780a70152152c6908ce518fa010407b8d2f0232056468c83b70282444c3a593af1a2633dc17382f51976425c66841418a9615440fe820703ba32ea08bcd110152131c00d873d25ce122c3e883ff022e4adc0a08c8f020a31f20a0cc130332304208bd1450e7a0e5a079c0a70036037406d8cde814f3444054848b0fa20f4c01d85e30baa07fc21080f319b6029c633814118be045c108820518b64f9462b414183fe3444054848b014e303c2ea87d10bc6108423083ff0a9a4264876842704b5045e00d80a71a2202a4245814118b604ec0ff8c0f01aa00b41e98cdb18ce045c230804507762bc20a0c01b03fe3444054848b014e303c06a802d07a617543e885e30842336c63380f308c20ffc01d87bd0fda30b4024803d009a4ffc6278c5f0e5604bc96240a7822e344405483d30baa122c3e885e303fe108466d801b0a9a029c06a80cf185230348768c3d0f7a308460c9271183a15bc60b82e71532136c0a040a7803604d468880a907a6175424587d10bc607fc2108cdb01e6118401d80a70e561cfc08d92b724e213743c18c7f00921fb226ec461014e1cac39f801b026a046c2d092710baa3444054848b0fa2178c0ff842101e60f4c235853709ba136c88b8c688b43118468880a9022e122c3e881ff0b41029e08b8d110152122c3e881ff08c215343a480a70f2a30842d090988f2b1d24053801b1a2202a42ea848b0fa2178c0ff842108c20ffc2cc93ff0f0302a4688854d0f0243b40ce8c888f03056461f47499a2202a41e9848b0fa207fc66d846107fe006c614859927fe1d0e648819d1891029e022801b026a00bc2ea8d110152122c3e885e303fe1084079846107fe0f4c01d83bb0e8633ec38d93ab0e7a001c0538c1124e2012460b87ed275a30723a1c5d51a2202a424587d10bc607fc21080f307a600ec108820b040a1d0c60e93e518311d0e68880a907a6122c3e88cdb08c20ffc00d93ff25d6090cacc9169187a30d208bcd1101520f4c2ea848b0fa2178c0ff8421022e147407984cb887211aa08bc01b099607fc68880a909161f441ff81590e92045c6068c310b3303549739263036d045e68885d50152122c3e885e303fe108423083d319b6006c2cc84cb026a03cc1ff803b019e1d0c02481472332020c07a81fd022e4eac3a0872d27fe30a41dd8c208e93132c68880a907a6175424587d10bc607fc2108cdb01e6006c01d815903321d0c6068c49187e30bc1dd92ef0422081461d93e5186d1d0e265851d1a2202a41e985d509161f442f181ff0842336c079846107fe006c0678743255a109c2354743a71a30a46108c11077633ec102871191fe3062265c51d0baa3444054848b0fa2178c0ff842101e611841ff83d3181e11ac213843904b74ab461641ff9a2202a42458c6503fe) (ReplayFast.packedGroup 6 0x226c15a8d808a67240c03784a2886b240c0378435094719bc2c584a320ea15fa251c93326ce24f221ac9030c2624c444d867f04a2407a0a0c037006a00ec24a84a3006e00ec24a84bd028240ec48186130072249433485331f3216242b489208283192c4818613086a050425893170cd240ec49f4141828246c433888b6828b04fc0a2464b9096409c4818613028210d432590d31255192e42590271206184c0f584b1114e0fdc46145f986a617f42a181cf2b5640e481a88530eee206c20082588b4307ac450457985a60f3a29ed0a1262d105e309863a867319bc8dd42f792a2541449841eb83d60bdc2a0841685ef0bdc01d803709220ce401c88c7118640fc46088c90c2612c421a88c4882f07ac481853d082e23da29ec33900760bdc01b849100de01cc12182cf121e15e4ab6853d217623322bcc85d0e2a40d445844178672184c17b803b006e124401c903f0ad6181c44b8895096210d444c43cb808233ea0f5c1eb20760bda0f5c5a105ee0ce401b803b092207ac461867f092611bc23c88c51192541442e90e1224e230420b88cb0cde48120f5c8ef00760bdc01b84910af2217443190e10e2e483c1e58417086a125424984bd11ce11bc01b8035224e21f429281eb02ea05cc6a743cb806e00ec2fc83cb128117e601d82f7006e124449b90e122ca249c01b80350076125420e84bd088614822bcc3390d0215e22dbc66f2361168619c85a10d02212c81385788b430bdc01d80370922212c8138339118654144644579a15e240a2a0d4cd11ed14f646b91a111bd0bde21b8141086a239c2a0853d05ee237c8d4890e8a8300dc01d8495097a533429e88f712063e6419c453d85ee10dc19c80370076050449a8493172a11e449f84dd8c2612c61f191dc85ef10dc01b803500760bdc258892485ef10dc19c803900760bdc26e8921299a15a44938589124619a430985338cea00dc01d8495028212f448e876d0d31137601b8035007612c217bc437006e00d401d82f709631254251c52b08390bde3358543067219d425884bd099a0bdc41e935b12450bde48e83390d7a409c3ea91a1123613d448f847109461b9439182f71181132e18482d305d5131e8509226896300dc01d849488c345948e390c688bb17e4309859b08a24c1ca8444598c9642ba21cd0272a1110de0388037007601d424a931f092510d623c9162882f01bc01a803b00ea182420e81bb8376108a1e7c54322a10ce648a850506710f2e23c849286730f2c0388037007601d428b8338879700dc01d84910d121444a0e85190a0a1bec01c803b11be239c46b88ef1206243c23885f11066428c3f5866f102a23dcaa585890ad10e5e23893388673138c24a432d88a25532191cef905d23c52143c6650925096e01b803b0443196424941ff84160f0497741eb89d213ac23883e31239079e35c84e883ab38a4a5e8ec883770fac23541a39a9638940ba8e18834319a48e5419b810e03346598a9a8323150c87887732325050601b803b099a1252092c04b008e17a42ef82b0823708641e785790b6904661e49546822f058c16d8fda822b00b401f93a4820b0a4415e40fd80f201f49c3906881eb427492181f281671b0c364835c80bf0b9c731405980be0164299805f01964e0202cc0a900be01642ea85e300360e24065939102920472054c01b07122a9a02fc04f194d016602c805f01ae033461c804f0326326202fc0f50152016c639804f0196006c1c4854b0a9a045c02f88ff016631b46528ca9180e328424f8bd927363252059c2210bba179455882cc80bf03d408b80a900b631cc02f8059019a013c47f80b3020a195c35b80fd1935041663a89e881fb15346528ca9180e1a5c57740b391fe195c08b86b700b631cc3ef8115016656640ab853d19020bd466a40b38cae1adc2a5854d01fa31ec63f8bff0166050207ec6570d6e041407e411591fe30ec0c88338820b006c1c4854b05ea33246698c9f093e1a5c5ed405b8cae198402d84ba81fb33cc17a8cce81eb016406680d9009e328c0c98c428153016406c80a91a4e03640278ca301ae557c66f40a98196017c8c480a88167006c1c48555193e33bc17a8c6e81530f5c02f8059019a013c06584cb1865017e02c805d0a5603640278ca30a76349a02ec01b07124e2a02cc0591842006c1c4866102b2123202dc3cb27050166608804f182a032c00d83890bc6175402d849f184a14bc02c8c0d01a6308c1eb842308d9016e02d8c2301a60164606405b809e305400d83791822016c02f8059181a034460d81171852062c60980fb02421d2c3d583a70ade1c4202cc04f03263052027c05f0196006c06a80cf0152013c9cc8c0d022e30f46148c19023230841bc856f00b230440ce8c1301f601741d3874f271d017608c8c21093e309421c852b2b19016602780d5019e068c606404f815203740278aeb0166011c61e8d01199a016407a81a300b903d62a8854b250e32dc3da8c6125ea090c959405d81ba013c63c80a915d630f466680b31a0217943318c8b067e05dc0d383231a15016606e804f0aa202a42a59287196e2bac61e8ccd008e00d404690d501ea02cc02d80cb0bca198c3b087650e82017463c80591a160a840cd80c90a320cfc950405d9a0200d408280fd18a23184174811480b3016c17c92f0809f02a447f80cf009e))) (q (q (ReplayFast.packedGroup 6 0xb4019925c8ab700c4019858b0ab522662288406912f4d2481c48958ca60caa3c5c02d006600bc1cc903f1b2e39ac13a8e31004200943c5906c91271a0c1d0861b07ca11c4854842a8023004489a458f8022163a447c0112b5d0e4e008839291170044830448180221202443c011281922160089304910700449bd487d8022483243bc011241516b600885ac87e700441f948718022450a437c011226121b6008902287db00441f642cb80220b2a435c011210100ae008802a8107004404147d38c421f4a434cd811f56100c7d3480f83ca203a42bc24f049635d204ec09d07f91db6a9c876d107920ee36294ee901f42d486c951890170abc9e241f58c5a18940fa411f8262047a404c133093e10a489d47ed8be652aa3d5c6170f551ca602287288bf31aec2fc47e38d7643ba3efc5ef292d1f4e33f93cc8fa31afc7ac47bd8bf64652216c4470859062636481888f5b0d9ca1f45818bbe16023b5c6712aed1c46335876a81f303e4388473388ee1cca328c6c10ca11eae2fa92448f2b1aec91447858cda4c823c1c61525491e0635e935e8eeb19ac98d47718d7e52c23b6c66d268d1dae33a94488ed300cc9e9476780964ee23b2c5f329451d8e106829a8e53037439441b7880606da1d1c3a306ae0d544fc4761869e468a3a7c71520820b5498985c106491d2634693688e8f181c1cc903f0392075c17795610e8700441cc847d05960fb405784228e7f0044a6b911a8e7b11dc268848e8e6f174c2ec8440820b08043c281048e67013402484d10d1a12ea391c13d02761a7221fd165232e46b221ec43f087a17aa388c17b27611b2e3e5882a8d73093c0be8c0a842f00b410b4697826e05fc5579090874748f44b6400b8e6e1eac05f800b0745192e2f785f115d917461bc83b5071d168606a80dd1b45159e03d80790b7115062b8880b085514ce063862f06de4742254cff51bea10a47fc44a387ae4b820dbc0d5036d12461de83c5200510de2f7867909824d4221ac615102a1f2422391fc885b0f7c30a842a88030a4c1488f7c875b379c6ef828f1be90bde346958284b711448b291050fe654c212cc5f504520ad412a40ff868a08ac16a81cf0ce617ec4298851109645843bb878920be40e412a928b04b25694177832b078208340bc813701fd07ae0ad832a80eb004432f9131221501ce3068237015e0a02038c03124d501be2288447162d00e600880830fda088c359403785e64eba00acff91b22100c7f940138a0a1c32008c01303d600540398401002200e42c4803712ae249c17b89530b1601c44aa40378022234c01b889303d6228445880390b120bdc481885711ed00e648185a1002222c40098617121e234c33885f1006e224c1a982b5075900de0f5806f00e60b34009825b007100d66f48fa3052e3dba008c03711ae168448180350be622c435d86710d96111c2f9862307be01bc03a803707fe119c200801103d6032400a807310a6212c3e488150c7e18e42c48435085a31041ce94fb29a60a2c0fa8ddc886b111c2f981eb002a01cc146829129f607cc6654251856a511a01bc03704a2245216ec5f105930d9489442518a2622c401a86710d76143448188df11ce22fc23882d30d0e48da01cc35d291500d6487801385ba004c0f5806f00e61b6430582c91142224c48182b505ba004c01a80391f3a360c1288f5085bb004c20094cd03d601bc01a803900e61bec166827d00e601d42dd81eb114223dc45888931216240c2cd843480e307cca48403ba21e182c1ad4013802600ec21b401386861004a6680730df61a240099255230216240f588a111ee22c444987751205005e339923e8027100437d868900e601c418a86b52302005400982dd299a01d428c85b508021a2436181eb002a005c03a854d0c4a3b3c25483a880bf017c7dd82e91cb110d60f5806f007201cc12182b5039e0b247a74401806e245201dd03b00750cb60f290b48077150401d94cd03d601c4037807300ea0cb445688710b7610048c888a4880307ac455859b006a443c3058da70146223a196c32d0a862e542f78617006e256427b893f0d7e222c01d9191221e1b6c492860b06860f8ca2b889c865b01cc03a94cd0b7600ec0f5806f12060b342cd910f1f66182c15a8892858b1afc2e8403b806e1bf448a40378b4200dc48186210d7a0b144498229056a533447b81eb00de01cc16680391162073c7a8803b1e8e0d4443b403b86861b5401d42c58b4200dc0f5806f00e60b3431080350072182ca4590dd05020d0c46682270f4222fa0c8c2d5208500eea66824303d600d401c803b058a22c447b85fb039e06446b88f4907ba10048b94037806e243a02fc2e300bd0bde01c803b0acd096e0f5806f006a00e4039860d046a0b341404141a62e19048574037828210dc12d80370076125425e814112061244249847905ee5414496832d12550bde43190c50e2e4c2c49c425b806e00ec12d82f70922124c48e8479123e4d9c33888b285ef050421b425b807600d420e8443007240fc0a089030be200dc21b849105ee52e42c4825a85ef208c4108715204e483c17b425b807600dc2498479028210dc248806f120600d403a841d08d60fac211860d0ba600e481f825b086a128c03781eb00e60b2401c88a911360ad47a6443580de240c0f58073059200d421a85331152) (ReplayFast.packedGroup 6 0x35a40c98d3e918704c4179929291830bd49494857821a215a45fcf1d1f9e147c7e548b98c262a3a45bc22b0f8122d60258219010522ce06391c28ec704ec3b1432982b60d1ca28832883d31efc870871703d122c62389118915b416ca2648ab8382077a454c10d0cce215e8ff81709033215c40c46118c2e18543088a54914f296c2238a529147146c0c98736913b114422289c09137276c4db8447137522561b5895e9007111c5134017802e200c81c4867889625c2426c06f161e2ca2037c06f161a112c584482b9db23bb431b8ef6900f201c7f248199eb609346c642c586960b12403c80710320e8456c836717ad206656a83671785201e570836717e50d964038b2d15ce0d9452f4807900e28dc1b58ab4900f0da41b38a308ffb056ca8342c58456180416247e78af21fa23cfd04121c2056ca1e84e90b9e22523bac38908de12323a7c34703211c8e42e847107ca1f9a0f4c3e30be611440f484ea8cef149c42686d08c9b199c24683890035155e1d0933d0fd5144ea09956c8a1b162c92444fb85b6058c19d44619cba39441788e3c88bf0c2433d869c88bb1a2489695910d65114e03f921c889b14f4a8243bf8982431c2c9864c8717538c247424b84960b8c4fc431b8c32184c53042458466503a118c23112f5048e0208123077246d20f4c52702ea55720d0c545074220620a2c3490e9d04fe2cd85ef0cd6150c451889f03d218540a28a4d0d7a19d40d08a3f07ca53dc4308f992646458440a881b027e155c2ac94b9082e0efc1038245089a4dfa0d0c145149a19d40f48479034228e43ef88250f5e2004a9a41a1863606840a28a4d03d213cc30483ef147a14c48d0841b28ce218218dc145149a07a48c88a392a1243343ef414583421bf427b8145147d07a60d08a3b03d2140452641e99476068428e859b0cd619d430981e9147e0c6c51c90df07121dd4699929728da037c3fe9161204e2114869869b027e44ea18dc1a109ba13ec51e41e989ea0686520859b0bde07a4525831b1476068452686751f3242bc260886110be28f48b0880108ee54d20d0c513034228f218dd10110461c5490741e983d20c6c51d41e994821a541c58a3f028a1c2c0f484c10a2628f21c5c5070a1a28f452684c11f310c6e5209101104a20043d78437147a11dc391953483d329042a9869503d228ec1f286150896440421b95511a66208451e867707121f0c23b8a45085612348f4839d23cd07a634a8a4103d21c342cd85ef0cd6154c2898a3d0cf2118486387751472211441e83890c120fac40a87d508364a74221845f073a18e48f38611148907a62cd85ef0cd6051452581a12196117451e41458aa605148c88a38828b290c2cd85ef0cd6228c44f81e9149646c4403831b10a621441c5881510021f7c51d879f14821404526867509ba52e420b869b26b6114c10381448f3f11440d094b9147a144c52641e994861e7c0f4445d8a2628ea0f4c66b0b3629042308a3d07c617bc22e8a4d0a2628ec8808823105643843dd871712be07a4275479f9486166c2f7866b221e182c4fb82c710ce226c223879f1475226e1f1934b07121234237911912bd219e1f185ef0d7e150c25e852b099a3e6451e8a4d08e214042738a3b0fd6185422394831f56091c82e479f948e1404526861309f613d48c88a3d147e12c451c47238cf628ba326c0dd0d3a1a6439191388b8f185422588668547171c2e194fe81e72c541518a2e801b2cfc15a8a388013193437286e721d62c62003c201001a1cd405e8007001203ca34fc65b0d8e1a7c8d786a52371193643186e510c65134926432982b6218c3cf83270ca6079c194864d2a411d860ad87609133412c9f448678a42534431c47c1a2ca056ca1c478b856a5192390c11d004a07621c3c2cb070d19167f18fec8ab717c493b950487eb1f0447d890907ea2374476889911ca156c486864511a200c4019940b11ea11dc26891b68c8b156c486889b0f721efc88288530c89156e480855b11a215c443387b911ea409c39091aa8ab72404304910f0dba1bec1a18913223a21848b0855b0f1623d244cc3f50a162372390c6fb223a244a1fac8ed07ea23d439088d11202219e2ad93490ae11c8644e890d0c12443c48086fb0ab6448448943f591da0fd4486860310ce1c844894867a83224041a1950510c21efc2b8878b11a115c6016803311310fd6476857111ca22a4489911d10ba1c5445588d507ea219c45388ad11a1229e2fe88a6915721843e4885f235a22ac46848a990ce22a446883ef115b0e648dc84e10b5922ae85b932d1ab922a601985fd0a1a2354aa9926d235915c6455857111a2226c85291648ae31b1434180330036181445491af207e0e642c489010c2217c4368839710a62354406881507d618ac2b886390bd60e742218441083e0234070826520d122ae2388683122618648ee92030b7e212c453c8a90da11f063e088a710ea22ac46885fd11361efc42991db115d22ae44e88f511521e2a44dc5fd113522a643a8355115d229e27c88e4900b0f44233478b806618141cc878b1fbd1f0647d890d12121f043808e0511211f063809443005a00cc48088d10bea46ac47a855b100a1f0445288d509ea4974472455b8bde156a452c02d00660f7c2f98447081122866ae90d92341203e1b5880e913b00c4019940a9137)) (q (ReplayFast.packedGroup 6 0x281e5558e070262388a401c803140d2a2e02280411d752a26545844b15112bc61ed85bb284e01f45d14905920a2edc5c34ae9a596516256dc5b317f52a3e2d8820715523e4439dc20715d10e0e5788d7c81ab036c06a40d781aa037c06b8d6880c32a3c8478ae100c218dc6b48f171d12035c1c185a307951a5e4928e290e763cd478b821115b507fe0ff8e751b421a5c7b14bff805e00c40168d4880c33bfc78d8f111c560b9c0304bfb855e449427141bb87ae06ea5f3ca3916862adc57982c914e50b765f3844715722d5453a82dd15e92a3e8478ae11e162a3c6b14be794722d0c55b8af305ba29ca5edc44b08a22cca4c7c98f1c992e8e1e6917e89230edc24841b18b3a168c2ca8bfa800b06c43ae9115000a00fc6d9418d9f5a402c73a8eeb1e6a036c10380451556063258ccb171f7e3ad417a8f7a962f2c5c75582f11d352c5e17982f91ee52c5617982f91e012c3e28c8ce6961b153c8b849058b36241215dc2bb057227da584c0e1011a03241ba943a8ebf3c3c31b8f3c8e5303740d9875d0ebe1c7c3948490956301045584a3781b628da557c0df155d2b865708e26927f24fc51b4a61826a29824e0c389003609d413d82670aca4f5c2f549518c6e254249fc0df1381081e1078207041a2bac7ab4873810e424449f875b056a21ca578cd990c6e3652574caeb15d125464a883b71e612a3e22180d9151d2bbe45581df15db15443334aeb83fa374c1004ae9841208447a74ae19c4218dc71547a39c8618dc72c47919e0e18dc78d431384120c4a1c1d08f1c4e3bf4189c2e7062507fe7558e551f923f0c7aa81ff1b090db61c183a8862304ec179836d06221e443d14adb9e560f2c7444ab1808a010c74c474180822ac210ac04b042a020a038c0711cae037471b803105c6382c2308041210d01c653080dd00e2395a191c32305ca0b9c77d444f889e39641058e2e889f08241088e38878b113c1e284491b724ab46a8472d9cae38dc1718e6080e338dc70892bd2751014e0298455078a112403882e71b12529c6f540719aee529c6eb405395b6014c57080711d5e082c7484071a56e1d043968deb00e23752396c72d1b0d2b861048211060a49cc74b4adb87962b6c1738eac95b70f2c74a473b888624947458f3d0e763c6256ac19909752ac601f8dbc955f115c06e8a2f1e21289e5138a2f945e2df2555c137026a04b47434aa98b4a167c2cb8bfa946b368c51a8dfc918f011c4634aa78a321c2254dca9b20320eec8064a9b878a0edc808473b878a08441e5472d8e761d04398872d27d2111c9ff40d59536035406e8d7e9537358c06c8f0a93d327a46e580cd1ac524964928a9b01b2034c69b4a9b9ad203346e7492581aa03740678d3e918324944604a999d023b046e093a11d792a3e7858f111d0a0f141e54a61827604bc7044a4f808e03840414a37a522210c6f24a2f8b262f9a513c9350b362e824f4c0d5019e34ea1eace3b1c86391c1ea8c5c8bcf0f6c27143d59c760a5c6d743ab87aa0df408c85a9075506ee0dd846c8baf175c2f3842093cb3d4c337929893c70ad452449e19006283a189c13725ee0c4a4ecc4471695229e52788a714a127060688dce91cf0f2c7448e7f026a239a006c00d141e111c508400d856a00342238a3a9377113c22a8b38936f04d40d8498f81b6384c71c8e6d1cde04bc1038768931300fc6df40619ada035c030497b81a2035c69b40619dfe3a346b68207049a01841e54971838e0b2a1c2d1ed07520e14249496b94320ad452149698d8a041e083812892cf285c15a8a4092cb45b41894963851e0a4c6d6496181da11b24acc1470251255e35b84e109a204a24aac37d0055254e0798a4c92a338ac1e58e8c929f051c27149458d8a1b0c3844201928a253c10782011ee9253e4a28f6b040a3e424a2c203042208347b749419e0a080c78c493f8362452405e493d842252fa187c12d05e600dc9ce830e927313ec0c58937a45a00aa41cc1a3030620e249acb9508a2112c5d14933a50625b2498c17b02fa351a0d1cd650345001e1488006925b34ec6d781791b8902968af80a48497395472f8e3504963922495d0171b52100c80349298df61a2488785d3124f065437c49259b7610a473848c19cb636ec70e8e151c8204c446047e589821f944194923934645944d24921872200aa190c6c1134226b44d189a50c2a17c423883e526c64ce41908832923f1a544d089ad134e268c48f8437235e26a2190c6430641247e4d689af134e268c4d2825b133d24764c18989131e26144c3898d0896224a48dc96712d225844b18965087e25aa48ac129035117fe23891c110650c961a6822b0bfe55cc19249138b1e0622487c5f3102a1efc20294990c71242e1f690c880eb198c03a48f1a0be409c16b836726a503fe81a88f110a6458407f9248920748c41fb4011808e0042167c21b04d20b3a480c3c30d5523fe332848c8883178c2ee844087b30f6423548f787360ffc2cc48f5853e015a477c447223122ce31788b2905f056c195912f105d23b60e281f691cf3a8c75d8eb91c1e036c02283b5031915567fd8f610aaa3fc246fc47923ee124c46bc4e123791f0611687c091a71b5c2ec93ec91a31a0433e867f15b523360d480c70a35232e22891189193136c9a2480388a2200a463c0e50105231606b80db01a2) (ReplayFast.packedGroup 6 0x9dc5fd4037883a534c1a186c529aa027401b8bcb03fd00de11b802f01aa2b8484787410d2e42347998e8b2226462c3c8874b006d07fe20e81ff140e2a24339864b152655ac16986bb10a20f3c917868716bd07fe0ff8bd90672162c3398b3d169e2e448b38b788ecf118c96e860d0846178c8de4591936a2b3a0dfd2cb08c64b74306827d050606fc0ee4279815209e413285eb01224f5c60142858d8a0dcc5fe4273940e01bc453822d0fc62a4a130c89d28be18dc2c8421580061a8435486c5042a121c245826104361bb2130c0032abe1bc4377821509c2137c13980eb04c21d9c04182c3050a1ed451742858d4225ba139c0030d521a8410a8273050a000c350821509c225be36291bc84e7122c26d84df09661384362826904de46f420e8aa084bb41fc4b942158dde1bc400184db09be12ccaaf86fb09c21a8435686a90d8a12f40548975042a086c12e826b12de0a1c420827292df1cbc95d42738926107423d83fd0042077210ac38529a61bbc37884b30d8a0854288896e842b02a4075826104e6024410a87670bd64eec209828712e2124a4b7c23112dd25d605484db09be12cc138825f04de17ac3b38979050e21044ba4979a5764f5c437835c92eb0a1c249841d08f602744b9c48306b90a162ea85e5050925bea478a6d113a0b94548896f12f225d48d38972955b02a427089689543118c6968d212b2a281a001c0030a5a4afc3864a8f8a962b3a517c11d0286007c4fec0c929a926de55689b713fa2ab44db8a2f21962f1a014d491075200a40f94a6984621074530c89d16322472513c9b7144e2c645504a0797422ef45d08447175126d62ea85e50505254679e8fed030239e248fc5d329f120c61658a68853f19b44188c00846308c4a4281830302353a118ce2923f635aa0c6c59b0b262ec2001c6c50a5a1bac001814d023a040c0ab870c800714b4157958d0dde1b14054823104de09ec1338275012202d41ff903f28ee2bc4719836d079a06c414f8493231211f44ac8317151e247c160818d1f662abc4a88003131d247e4828f3d1de605cc73c429f846209ec05486ef0dd60a7c607436da3d20db214fc30d013508de5308a06846302a429682af2b1a1bbc3758c0f061a182c8c489b50136247c8f484e3070a01f4a6991e70b0e0a7c11b806304610a7e48f86eb0dde303c8f483850b0e14b4054830d0c16026c4da82af23122b3414f94d4923f1bac37780a9181e0c34305809b136a14b415791890d8a4b9448f91cd217e46bc13180998bd653542888098846f182c05486ef0d8a1074249847b08f25354606860b0ede0a0492082370191247e607830d0c1614b497286eb0dde02a404d82af231214444828591123e26ba501cf25162a3a3204dc6c5021a144404d49b581521bac36281470211227644d889d089626d22c8ca031c5635b40bc8eca85830b042c84c0f8a5a1c32118c60704620a02606c26317f752742f543cd879a0eba5e5c26324352b7e95d841c959f05348de44b9828e138c25c838a959b498496184e2956b023c9e74aa584ce51dc4e0436d8d8a5244a69836d0af529b630684209407461c73c49ff8c6e517a19cca7d067229ca4fec66f0ce22a9209fc13f1485278e4f18a1e93f727f450189ff112627ea535c613179508f615382ad009617a411c823d070d29a6a93802a94132a240378a09126b24d44f04a09a2b20d1451049e19e8e3e241738e44814b37ec7398d9f1dd23afc04580a493af2adc56485f31556532442948f3956e2afc55c85f30b8d192e55b8451157d17e61a1832f050e40a458c83890c9629b45358bfb14d10d4e5a7844716790aee54488a70c2e17e400682bb15260d4c4f042e39f2a3b1c4b5405f80be0b8c15d915913ae112c5aa42bba7ee3a8202fc967057618dc22a805e86270c4c8ac92a286273a4c230831310073aa47db82f91ee103fe5f280ff08962ae207fcadf156a282407f8ae48bf3200c2fc844b08a22b322fccadf15ca17e456748db91b6112c4794c0b84f24ff2604cac3157a2aec4498ab8980f378c7cf93a11da91dbe2ec876e98070ff423d849286732a1453b833914f12ff62428b0d07350b7616e88a697f7162c4f24be594ea112c53d43cb8be217bc5c442e39e9e3e6c1718f9080bf017c71c83cb1d2d24d631b8bfa877736347f48fb91fc2397c6f7802d019a0eec8ba47af926a2df22aec6730aba1ebc41288510c722aac2c58b9097b32e0c5ae8b4d11262daa1c3c38700552f161e083bb200126de556859b0b2617c43348bd917ca4d8c5e247a38d52179a002c003000a04ec3d14003826a000c22588d922290a368be8b54848f091c146819a86470c8c70f8e2305c63892174c9b7212a4b9a172c2e505d2397c1738f5a8e533f247b182e71ce9000e09a93bd00061ca254bca971c4d0b9617482e505c638d25fdc05f1eb92ede7248f8b05ce3d2a512c5f10bea2892576c5f126c22aaa556cc0318122ff254bcf1705ce3bf2549cb4308a22dfa548ca91155a2a5c4498a92955719c4ab542e99eaa39541748fb8807f0114021803f1bb5202e3018e30805f00bc019802d1a991bb69f8872f15d90b3e29b880a81af0e2400d86c5059e09a410d80e50426076416391f1047218b495d86ed0561035606a80d6836306c4248900b076a4012104cf1704123bf24c4c0451311))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b141af8acf0bca530445e829704c2348214bc5e50b790986163932a8497256c15a895e83570b1c453800d075a061614b8f6c806f136c37d8003097a06140c58361006d061628880030df60d8426d84bd030a557c118889d0009061600186a90df60d8426d84bd030a01e48c4823104c200120c2c0030d521ab435086fb0de2136c0c2836109be0e14a6986ef097a0aec0f086c501520d8426f838529a6136c23184e1097a092c2ed82bb042607642b082a9233e29a40d58a2508c62f9c434919d001a259c8ac86768577118c50482e513f62a4440c91571f2d092e2b1856523e24aea0c2c36109be0e14a6984db08c612f48f0947b067a13ec241895703f6089c1208a610462462403c806723e220c415d824b1b3e06147f3417b82f63b22183c6690ff50bae17a800684fb05fc44e420b808226220fac033005a0e0a014d1e90052534a0dec1bd03e906ee0dd841c840f1cec1038f4504163e4213cd1871c3605d46a741a39072068c4988d5b1c2d020604092e284c70f2c131427794fa29e45378a850cde1d82139c223118d09ae172896c84cb26bc9cf896c84c726c44cb896d2252257a10ac1831abd07b66b5817d1d91044e05484b503ae20c41ae82db2575041e60f8ca681af10041d640bf82a60c7427140858596124a001c519000500fe0ac8440806b0faca254005934a269c4d8954d133d000e36284bd00061a5435484db0d5a1a8437d80050aa6152c25a92f30c0e46bc1c4848b23da0e5495d81d708c6534c16880d70de21bbc08391890316063c03380cb01c603a4288924321ea29840898a89006a24e416e4035a486229c01f820103920d0c13185eb07ba0dfc04289bb07ea2a4c32586bb0be219c4555885310a2212c406878905d60c1c38f871d0e6a1fc401a86370c3a0d4a01ac92d006a301c05f85a7052a5282089c463031e298401f8201163207b449c8113077507b61a1826303da17aa083c6ef01ae000c35080050a961b1435484b525760e5424591af0df6137c26d8215113a09941188107255213bc04e426593820d7419a8260842b1bbc37880030d52001425a91ed29a6136c8d784630d42152c36292bb0916181c37d84e109be12f4017821504624aa4048851106fd085635484b50712181c979854b0df61ab436283431382098c1ae8969231617ac4138b1703db0f744eb8a648227044c0dfc34706aa2c12089ca91069e29ba06bc00309b61aa400284b509164bcc37d84bd2abe035c1358037846200be4d389a1136225b433890ca800b000c37d84e10d421ab426f84db0d521b1410a86f10dde00148c4818b0bee063c03c806701c603a4288802f189a46f2017d2430d8a02a41c294d303f200bc95d80370e5e09f201bc0a925760e2425e897914da2ed41a1835d006e2a245038a931556279442986370b1620545a78859167900de39781f9163217e401b8728805f02a492184bd050e124c20e802f10ee0b7458c9015006f2f642c58ac2805f00bc20e92430c220d0c1318277068217ac1ee827316322f64561858b11e500be4b9827c800b1bbc378821500061bec27086a10d5a137c26d86a90d8a0014017848b0ecd00be26d846309c24b2c008924309be12f405481bf005e1044864835c805f0e14a698611068602a4231860d07fe11ac065806725ba110c34a82430dbe0a1c2498423108211f43b783ed039206f41ae8aeb233e0c7c11b83cb17b207b4339855d0ed200bc4af891d0ffe26aa017c237007e00bc01b908d1e1e37340828f02806f462c08980371b6a38347298293062100de0bf8d9a800b085400186a10d8a001401b848b0b2202bc2ea85e3083600649f187b502865352057c6c5011b1a8446b4037800a085400186fb0d421ab426f84db0d521a5436284bd015200dc04692bb061e09e4288838529a602a437786c504ca1bbc37886c525820ce4057860d01624324967809b13f90ce69f1889d1512490c4a890bd0c6e044e08983d484f3000c362808d097a136c35686fb000a00dc35484df070a534c37783cb0a2202a40ff826584ca51dc13c430f955a000a0ffc2e517b207b65488a7514ee29e43379362811b12f400184db0df608543788005006e137c37784e1050e124c23d847d0252484c55a87b729aa2c3c527808d161207b4015410793fe254201bc231134e26844d889a90cde432a002c6f100061bec27086a10d8a00148de866304b9001637786f1042a000c37d84e10d421ab426f84db0d521a5436284bd01520e14a69803704f6099c13a8aa50bd6024471982870926210423d835d07fa041c1a083ff016208dc0ce8005211e24fc3a0908d22261e4c3af908f1e6a3c5c54b8964800b08dc7198a3703fe12445f288db010607f4002830f0c6e263c7b382e71fa10c3e725811382263e847c78fb318b23a920ffce3317b215547d582071516405475f8fc7178a0bcc84d40378006137c1c280a90dde1bc410a86fb09c21a8435684db0d521b1425e8037257625a40ff826304ee17ac8bd897883ff534c288876f14da08dc1a1835d066a09840ff8ae1211e3c5c7448a97061e3c820ffca8b17fe2f6419c8729176e167c2ce858b05362cf45c8954d16d900de00186a909be0e14a6980a906861bbc37882150df6138435086ad09b61b1425e828709261074420846f08f611f40948037033a098479981ff04c6) (ReplayFast.packedGroup 6 0x9c425a941d0c5a0dd48878657256246240fb88f5144e3e1c77b8ec51b5640647ea8f4104064f62171c50505c50b966c18dab0c6e368a171c003010a0354052814d059f179c14b425f80da01a427141f781022b6c566827104be18b41ba82b106da06a40fb8147233d029628280850006029416780d50a3209e40ea823c859f14bc167862d159902962828003014a021406a91ab15e20a5a167c2cf07a6088449342cf8a5e4b3206ac3d70a5602d622984e2814b141404282af00060b3c37b826b01521b1428c8195034a069c1b9835f0486029405a827b012102960dd80d501490b3e157826b000644b49728296857704bc6d488731c050216042868900061b141434297a02e3ed431b901c850f053469791bc803303ac00c803884f309bca35426b87ae11b2130c54d0a96563c3e642418bbe13c211ec89d202d075613c81d4842b3ba473981731e65082679b8e7702e63bb20ddc2791e7d061673d8f3f02e63bd2060c93f1e52389c10488e6810b021406040d781ae0eb40c28fa0818303041b9835a8183000c34486f90ba61784887809fa9820d7a042c6890006507428c84e109be027c0238ce7034e1be42e985e1010a020c01c88830502087c35940858006146489686890df217842e9941d19ce011c270807901ca030414081bb2b3e157c0eb808483770c54359409f813e136c0019189037606aa0ffc89d00a5077e8398f1283571a2427086c50df206a42ee8108813f044cad08003013e06ac0ddc3731c0a0d720d5c4e10d121b14098c1090351044e00181078d1201e48c040a5913a029204fc06700f2138426f86890d8a4f1c4938871125206542e985e10bbe1894140809f020e16d42af828712e5041e359811320ee25ca001c519000503fe1f58609084100de75f8fc71f0637ec006c13105d500160d5800d1f41000e2968005006e000c37882af20d2007ca0393c9231225640d4409d813a363c0ba8ede813b05dc10a40959cf205fc6d34037806e122c002809d083a025204ec537190d025600282cf006e121c0a6811d020241bc24580030d8a14b437580810f462b3c3908569012a251c44e82c11a4502668f6839923cd00de002803700061b1404c86fd28621824157835b037656341e9842109c601a443786eb01cd0266002809d006e000c25e83610e1a14dc26c841d046247b41cc91e70131027629d92d4806f14b401b4099936226bc4d089a3060e26aa04ac00525a900de00282af231202fc3868081059e000c01b8231283222740f0826a806f001438680a9055e462437786eb0de2000c362835b0daa00dc1e992bb09c60cd41998147013100de0548287092611ec23c8037047e0d043db8241059500de19b809d0bd5001636284db09be1a8400280370916025496e80af959e026e2ea85e3083502560028037091602bc030c5d50bc6108a029c9ab134a268444989a2806f001437d86a109be000c36286f10dde00dc1b08053280e019c0308ab50152124c20c809a80c3023c8f080a9070a043402f405380061aa435686a10df6001437886ef006e0d8426d818b235e1a54029806115d243e4118826a80c31a5426d84df06c2014c0cc91af0d8a12f403086c5235e02540c5869501520e14118809b29a6067402a826b2596105446f896d03f2098204ac1df15de00849e74061831647840ef80a9070a08c4086826b2b1a019c0b3805f87da24841c34053831606648d78061033a43e404a805f0646110c492823700a61cb204ac18b046101c64d3844b13410186221818b235e1b14030841d090a08c407f40618886062c0cc91af23c2077c20e844301aa08dc362838923da0e4400d823125da534c086805f00c201c40238095005501c6156805303f60f14227807081cf02a456f40378d42000c0838297020e00dc00186a90d5a1bec1b08005235e136c0d180e715d243e413540e7820e000c35486ad0df61bc41b081a3000a412437791af09be136c1c281ff050e124c20e848308fa563496581e11266039c11e82e312da27848ce8321132d07fe35484df070a534c054810700061ab435086fb06c200dc0029049235e138426d848500061b1425e8aef03fe5634073810929a907fe1e581fe8553478427d8936820f00dc26d800500061aa435686a10df61bc426f91890bee063c03c80e90d8a0d848d780a9083a0e1424292bb29a62bbc47682e51632299201bc6a1000600dc0838297a792535427086c501520422083c0370d8a000c35486ad0d421bec37883610346110c26d800520921bbc8d784e109be1a5425e80a9083a4bb41c284852982534c08382c728a6017c08494d529520986189891c820f1aa400291af0d421ab426d80030d8a03fe5778933126a017e4338976806f136c8c480e900f200140c7955f01c6110c36280030d521ab435086fb0de20d8437791af09be02a420e92ed070a4aeca6082ad29a623b410091f101fe00dc02f896c806f23b48f880ff17ca4a0c2308d7305ce200a002c003000a02dc00f92752792513c37884e1122900be7998fe70306367a002c03709c241fc00186a909b61a8437d80370de21bbc13084bd000a00bc26d84630551001626d803700061aa435086fb0de21bbc13080050d8a22740838ace800b118c37d86a10d521b1425e955f0a220a5c00282a99dd23f9c0be8d9e852f4cac567426188c6)) (q (ReplayFast.packedGroup 6 0x459450a409d97b602720ffc51b2092118a0e2c1ff1e65017e02581c500bd07fe739817f1b3d078630988d103bf4c3c31f41c38bde17d450c41c1933e11444d341bd9b6e35040bc8dc883573cfc6d481751de9054e5518bb2826f0f6c855413583ae15aa098c0db05d1025604a8f3c816b0f5c05a410d85ce2a2201dc03b06b9008e01189e881ab0aec76140af826a04bc70a4085888e2682029cef51cf605e46d4401188c604da002c34b069e2882001c00326e60012001c003000a0214008819f0a0a44b49724011810a00140018519033e062c288850506f603540089191235e02140018005015e02a4157912d011e12f4834810d136e2544029410d87a61b140858aa50de64aea06ac0850a0a001415792af015f02bc042850506f6000c00281990a32067c0c5912d25ca46bc1e692e5203a2aa406a40af8a0a02ba06acda91e7e3b0c73d8a9b25dd02be0018005010a14640c580d5026d021626d808507ae02bc28c92dc815f043435780850d1200140018519033e118c96586f908ba0e64057410d80060214344851925964602042c0050262054c0cf8003010a513c34486f90bbe44b4884959f280d02162708689000600140cf86f90bba174c28c912d079a04c43578199283a14440a983db0d8a12f4042810d2576443c00881c1284a484c10f81bd05ba06aa0e0d2af04ea4864acf410d8d121b1437c85dd021a177c896808f0216509410f81bd038211740d5855f11b60e1a0d5cb191811054e3448003000a067c0c585190df24b4409b414782ae0432098c131000600140cf8689283a14440a3800300220f4c34486f90bba178436291af09c24aec3598085021641dc9ed8fd6828f04c40028003033e1a240ff41318262000c344941d22ee138404282028263000c28c8131026f3cfc6d4901704fa39ea098c18b000b1414002412d8ec63f4a070cdab1e8239f447b8ef68133070c0f940718c1a099c2f54029825a04dc758402381b625ea008d46904421be2002c011004600141ba8acc800b004428c80052092000c8c884bd225a4b948d789b72039008e0018011004605341bd82ce8047000c008808106f6098407082af0a32001482486c502621bd437b819506ea01c48f4809900522bc481f860503a2161c2c083a9083e302c0114071897a4b94038413181c200441bd80810a3200148248003097a44b497281310c5a470c0c980708263000c896813081c3001407086f50cb6000c8c889728263004400192e506f620ac00291af055e0ffc8c481df02622c3c17281750b320b0473e4131897206a2070c003000a4644070801125aa00140088003225a4b9428c83cd0df250741bd808107fe2b3454d81df105604c4095814702a606a458781f90b420b945588201042d04c62ee86c509c60f4c2128b0f0261068e097813b1d6103a63068233050102be2e9953a80231a2426f8519000a1b14008846b01d2122c0574107946e24fa074c107002203a40018689283a138426f8519000a412425e81a306c61bdc0d281a706e606aca37820909c2137c45a86af08d61a24824800323220e142c381e10b5e087c1314209a092000c8c8860d09c2137c45a86af08d61a2400183850b0e07842d7821f04fe089c25e805304ee08241918f5f1086060446041e189be11ac27084bd0106014c46d8214835711ac34486b310d6524496c8070834711ac0018689097a44b43db86f924ca00e404181a3043e509414241a388d601c2083c519002203a4001800523220384083411380d6017a083c689283a138426f91910d8a1edc37c8039010617842ee8107043e027c03980c90261041e34486f90bc2138426f87b7010600e4a0e91910d6608740d5809f00e60322008c4e10d121b1408995a10212044c0748107000600140088689283a14640d4836306e6568434486c5159e1abc03c80032322068c05880ed05c6481c0f0826384c608545f292831ebd0b8e07680b1000612f4824828580a608545f292831fdd068e8248003232212f40d18053240e098a038c2eb00a701c4029410789c21a2400186c5020e56840848003000a00448c881a901c30dcc1ae401180f213843448011034e03840ffd2d10df103a60018689000a249c8c480f101d24b420f6c2f905ea3f02060ceb71d3e0bc4758409d93b22ce2042c0eb216601ac01c40058a0a001415791890a32035404280031e7e3fbc77a901702ee2272037cf3f00333fbc0bb8ef4800b138426f84db0d1202140018519283a118c0028019259208f401bc09d03da3c7a002c68909c21b1406080050a9a46f2002c00301824ac404285110a320b8c35784db0d1212f400281ff0db6136c28c84630d12507435784df0d8a3cfc04e93e3035228dc1b98a8f0b6a086401b88a700de37c41a78a928183000c26d851908c61a24a0e82e30d5e138426f8385060e44b4312957b0b56161c2d48195034a069c04181d1030a032c142889d018239cc1748ee8860f14440428003097a00140c281fe800b118ca0e9189031e064c0ca8927258e01e4065891f03f2001401bc0371f550b8e00184e105c61a248e286b285d7077c415817702e63992171c00309b6080e28c8463052d02960528ef283ef0474080825c814b05d46d3408585c6021406a80a50a321444282814d09c647a41d985e701020abc24580030d8a2b6c566929504de) (ReplayFast.packedGroup 6 0x2efc52d8385095206f41499478819b033494940f981f23f2a236c09d24f91196165848e88c321f41a0445d920a2e14a6e8b94882b2d8420a8b96889f198c330864c884b2d0c5b9916516c9106603f807708d5088e11186b6882b2cfc540924716dd0d265b28af7069229da07ccda31f5e39dc7f58eed01f2498c35c44018dba1c221c8c5f1246900b6016839111f5047e179811e87fb0b2c90f802a803b0e64302801c87eb544437043db97c22f545958ae501ef056c07b41358c0e04d21c0c38112850f4e1e98dfe87ab406c761849f201d0f4e6fd851f1ba10e466b083911ad90f1632c848c877704f488a43b79c024fb21d9c4792092024a10fc589043d060679f81811cf50eb630494ca875319fc3408984874711e424741e1838607821c8c56f1acd0e1e46886e4870707c4155437b8dc2447430f862114a90db67fe8ff90a3e3c8a1abc675262a1a6a1a9c67f0d022b621a6cb5b16d22bec5c08b77142e2ce45bd83e30a8608ac816432186422a0487588632a090cf650c835113510ce63099506865f09b455d4325a5064a044fc4323868e29d2190ca7922ca29ca18ec19f20910c4e1b3898086232dfc4d3835514f50c3e1d189b114420d445424005861e0014505835716090c3e4cb895b069a26c2183c07f08c90bd63838fee85e32dfc50b8357134d0bbe871936685d719bc9b242e987ba13b2173d14101ee2b22171c68115750b3e5bf951b15f5086e10d8b2a85872e54562830915010a3e59685cd15cd0a1e09c8af9157a074c5b841799cce3b8c0bc8d908437086c5fc428597ee2ca40e98ae284330a1410c828f052634e210cc2191a790a161428179050e0a3c1498dc2850f371c1488ed0850b258c71f82911b6109ce42f878910c245840e790392ac60bba0a2c6e510ba410438a8273050a05141928a00850b2a749988a2a84e7283459542718456103a133c01b07820ed468d426396021734562423d95720c2453a421b83a62b920e6d12b282906ce37d8f42826f0dbc163412186ce2b12073c6bd0cfa474c88e40e5965629744248ae481630d9c55c40afa1c6439436740aba04e411a04bc6032669008e0e68a5c802317048ed400b8022002c2a684d1026e152c2a689051a59002e28a8517095612b400586c305c6004425e84cf09a22b3c9b7870b2356443c8c894330ba609e404b857f0045025e3d780631f32281a02bc2851cb5011e4958b3880734edc5c04023a032368c79b8e7702fe0b02005c515095612b400884d10e1a134c26785170016011c0728097034e067413988c7013e086c161858504e200e2005c4ab095a12bc00884d10e1a0b8c24b800b015634c45678262801700449b784d10e1a0b8c0cf80570016008a02bc26f0d0a0dbc1af400b87fe067c25584ad095e00449b784d10e1a0b8c24b81ab0bae2b3c073800b065e54ba01cc0390c62015a005c925047a02bc09082670e4e06cc005828680c70b3c031844b174902ae48b92c70161002e51a80ab076e112c6a98d590016350a131ce03201e405c214826285cb134438542e380220f5c28a84b285bb17c49fa9326807334d401c856512090b3e2288062857b0b641ad42bb9cd2364c0bc8ee4824302bc39887451532048440f80fb1c3903ce07995ad12a50a1e7738e7127e63672142c17f1b15099e3ac875b0e8a451414293ff04ce3702142cd53103e356213fc7b1074d08f67168d6f1d9a08f4747400b903e002c3a542678eb21d6c3a2914527aa048211ec81f227e4fca110c0fb271d07365fc8b2b153a07345f8421f8afe0b0210bc6bf298d05c606f88c4826317d43c541138be2552a085c537094504162f9874c8087010c08240e18cd64a6a048c61b0a8101c6364888680c72f0c2238bae803b16b400e8e3080a702440384023835608f2008c4d1062e12b400881711a620a1a008c011258e014c0b880231e7e085c06d80dd1f55014e00883d70a2a4b72008c01102e234c469780d4802300440b8802300c6133ca10851500a5018e008817109a211dc9848063231201e4925829680c717dc008c5150046133c2688171022600440ea847707fe10748c893090722042c098863701c2018c1b041138a2e008c089851508c5044e0ea84d108ee12f498489af136604367cc89a882173c4c6c18e4f0b323b62029d01700a62272078c0f108d502c625781a8804706742858171004602c48c8910f04f6513a058c51509a641fc267802325ba05c4058944f04ea39ec7e98f69021a405a058c4cf00464b74011808f0216134426784d302e212ac1b0835d04ea099c058816302260a5a06ac4ad159d008e269817120fe062c0cf80230332529410f80d5044109f639c82bc84c736a473d8e031d86226440f41478d860d640a3417189a2098a0a3c14702e1081e575820684ef1b2491d42638a2e1c2a130c6c9066a223c333424d9aaa0934741423385e60bc474e42219c5a3c747478c4b1e4d087e7c98e4f1f4a312c7534219852235e2098cf371cee04c477642179cf63cfc0c282e91de901c603890688413197c3318ace838f53f42404113a07e22d492581c7022506369928558819316ec2d8807904324bf40644153831a054a101d0c3219a105a0bdc7911e2d018e306841d25da018c140417382e605ec71481771c3505ee0b9818102f505ce7308f1f02e63b7a100ca0f1426))) (q (q (ReplayFast.packedGroup 6 0x17bc286863b178228ac15980c72a6503e60b4820881cb0e843848ff6811b00540468b29163a2caca82885d0e2a03e49078b26811b00540468bf515c60d3c856866f01f22fa2046c3530d16005430986e110c2217482080f904f22b945f5836705ae543c2f783db1456143c5e0808d01ca29740aa904902f90236314907b011909e61a982098c261b8442e8715069e4c9a07cc68b01d716a405ac7090d61023621a8bac808f1a2c9a0401581f2005200cc117023900564d38019011a0abc00a804701d6464405a40eb80321c2a05ac1ab221e182c05c4047803202341578015008e1c2c8c880b5255e146c0ce910f294a1cdc0a68ba2808f023400c82af002a143cac6870b2322011a046c01916fa02344ef89db13ba184c2f8831127f10236188801500320abc381808d0d92020407581851a5e321c0a69295159e179c32d8fdb059a3f4c14b82c281d7005400c8b7d04be0abc381808d01d605ac39f8208811b0064381808c81d7055413c82bb17aa03ac5fa42bb8cea19a4933903110961fe4813950917bd09e65eb8bf917c6499c2389336808f4abc0234209835608249f6401981f200644d341f79e663ba40ba8d9e803300645c041bd96d206f45ad41698cfe19f45e8408d859e0d747f7405592ce2dea00cc08d003201541a1943116f604b6309805080ab0064046851b09c209e402a83eb0c120c3400e8913021309745bd8b5b1482259c50b8a7b16ee434c11494eb2325015613c8019011a138402a810906de04b2084c6c3002a04b47ed858f119a196c084412d84ba014206bc35924f101465b48b5b09622ce200cc3110e12023428d84e100aa005406b8fef04f21b2400c8b7f07d601441b1836f04ba1b9c0b481f680a30d8436482350c1a120c32d8663021210f40d4401989be00640d58d2f030a3ed479f93e312c2122c5678051202e401c3538033077a04b213cc08d030107de42e87190e2a07da046c4df00aa0054363904908f2023446983b70d521a8488d93ed159e177c0ea849313820eca046c0550a1e412404683110a1e54441b186e710ba1c545bf9049048102360468b7f04f20d0c93c82f084f309e45ad408d96b62dfc04682798cfe0fd442e871504810976309925a82fb218442e87bf208247240be834f17ea2f045d68a8d0be64152120c3910da1015602a89a684332dfc046c34f15f501565bd8b8116b601543098155011907de7a98bdc82d30e642d640eb8cfe184ca8386e1019a2f8202acb7b02d62bec0fb850f09be005402a82b3096603ac1d6816900c64dcc0e2416986a60fd4430881502cb2d2c42c8b3880ab07dc02f8b8100aa2d6a02fc34306964afc50b40558cfe143c0b481650d8e137c0ce819f02aa0fd4828885d2082290402a82a70dae012c35486a1110a210456782d1070a0cac02f91f30b9e02745bc933f169507de0b58afb16fe05ac0aa8b8100721e62075c91701d650c4957401983563cfc13c8018808f52942458046838f023c0a39406837b2ce44588a1683032d6c5c08b6915f600e4374417983023fba0a8d0c326d619fc56c40e581ca2fe2061c545229e524c33e8bd6802b4b549b785f7002a1abc35680c28197199423040c3852e2dea00ac19500290036068800c81334274061408daa0e2da200ac5f701f2462404c81510f460054065808d0316064c0c7851b0db6109c1888fdd1f7a3b8475988c31be5026604c80f980062dea04cc18f0326062c046936f231201e406582af002a146c04c8aa7209a50c436e92bf283217b41a640998d66196c345833b116607e41b28fa51d6e37dc7e0800d1efd00568c482af258e4dbc046818b03260544288850f002a1e8c352904923124b1c9b781512b42026436391bc813303e404e8b7a802b0edc38483b7209211e4359865b0d160f340bc848b013200520bcc33b01f2226c42682cf100e0aea087d5bd17e502362fb808c81af24ec4a5892f1292253438c9504819b17c493b409f97c6056c596408d837a4dbc0c58193011a027c28d84790131027e0c990bb0c5e490c1ad4099854e012c02a86c70482071a046c193031606f40668099013e565c15789450119033688d803f0a35027e9638099091610740de936f0316054425e809f0a361b1c88d8acf090e13c42ec801516fa179c2b1892b175e2eac7cc8ba8802b1074352829717ee296c5d58ae306d6005204fc09902a207dc8c482af032600fc28781bd26de1b0c8878acf11461a2c3529079052e0d7a04cd2c7037a4dbc0c58193031e054404f95970f4601ec03c82af0d4202a404c851b070a4fb4824847910820f742ef83f9092615fc1cd8709134e07e485f91f106b20d946bd821914ae294c52f8a5914b64ed452840998d42251455386d5013207e44d3817901ae51741198a3081334f4431394b5087602642bd409fa58e06f40c5818f019a146c9b7918900f601e403382af27da412423c88d30bb217a41fd83f90926027c994828103ae4c740159183021d0336963818b0326063c2138e7b1c0636a47618fd31dea3ffc01482f30199082636385d90bbe0fbca3841bda58e144428c8003097a06f424281512b2e1bac1578209125209721afc0d714b506f628885190006062c0c984bd090a557cacb86ef037a0abc85c924312520d7a242d12d17a62f7c5df8bef0d0612061d085fe837b000cacb807b13b6) (ReplayFast.packedGroup 6 0x3dc3704227870a184c11343918e8e2d721c2d1a101ef217487080f7050d0e0e3098b5315a6056c23890d310ba438482084ed14ea173c90b42c58c9219d45e78ba7058a28a21bac447121d0d9633a868115b90d7ea43877921a1043e33c810e86a708b41b486e2869b1c04075423984720e0a19dca33173e54b45b28a4b0fa62dca188c50300450bfe33f874e80bf008c281805e819b2d040668b7085e319d433f8b2285cf19fc3418b9285bf11c433f94e0859f0fc416542cda07e47e40eb81bc85931d3c8278a7885772b244078b90855f418c8509266853f42241d7405f8046141402f42178742186c341854508e20f9407b87eb0fd21f2440687d7086610ac3c18d5d0942129c31984490b2e45743e882170e6a08bc05e429785aa0a7a142c1210dd1089e3fe8b4880bf008c02f84f916ce2d941138bcd16422eec1a780ae844f17c41138b1b21ce2c4a0e9c1d315ad089e1a78285015e2b5c3408226850b0d3c5688bb906ce1a040ad8284851f42b455d405f8046017c5cf94d917322d5c2f884f9072e2dd202fc02300be2c1427c952d05ce2dca02fc02300be13e4580861321a621748708af510662be2142c5f10c26430c8fa885d0c8e23e202fc0230cfe017c113c36705ae0d3c47894350f2d017e27c805f1579043e238815b021e03da10dc49b05fd06f63068742813b200433685ef0b360b7c1e7405f8cfe056c3fe92331171015603b88048047269c00ac0230a32089c5be80230a2200545b486bf16f62d6c5bc8a7b08e215142c9876d157d0056011821b00be089c02a851116fa0054186809c81f355ec347854d0d8a182407c94da813b55ec347854d0d8a2dec55f8a7b142e0c241a8878516ee180ca6d80f9013a06f202ac0230436017c288822716d22d6c5be867908e21afc5bd8b4b157e290430a83e5061a01541638a17062e29ec2fa82290cda0c241698cd72699089e011821b00be0dcc37d86890df2174c887405f80be1464011405f96b62bec011821b00be089c5b4828516fa2dec0ad847116f22d2c1f2828e850b1bec344941d05090a3e276915b2a51017e5ad80230a32008c288805f06ea0a1202fc0230436144489686fb00be2df207cc54d0b020fc40f883ed0206119202fc67915f62da45a58abf02b611c41f282d709da017ca9180f8850b2bec5b48b4b157e29040ad847107ca537c408427981861faa0a8c47102a2435a12ec60500a1086e5bd8b7f062217c401185190a22086a120c6cd109644140ad84eb09d2173c329840e844f1444011421b96b62da41cb8b4a843314cc0f883f28413189ca31418181f213b2011c023134d0596343879482a343aca7a402380462e02096c5450f2904261ac943080a30e64718402396b62dec028802302a205940c086c9002a04b4a1883430212163c1b78fdb0cb6441c0a191bd02922332084c67f00aa285c5208abf021217d41b591af0b12080a028c15102ca184c0288155004605440b286130cfe082410c86090dc221748708b6908e213b41ee83e512262d2a10cc165025908261a1815502ca0604096805516d2285c52081092a2a17d4114903f0ee652ba0f5c59b24910606011815106b2184c0b28051a86201420b2cb7b004619fc0a8818102c906ee1fd83f903750596309816b0a1e41249f683fb07f21b84430881502ca045c1b7823f03770494015416580aa05920c0c16b06b20eda0bec67126cd05460a8835306222dfc5b48b7b0e3242ba0a8c02302d60c44824850f06a605420b4c6b50d6208948ef8df9230a053c0d493e303750546a888b7f14f60e44a0840c38be610d2048c3a10121008e57d81510046030a0a8c02316fa074c55f414582b620bc2e49506821f0b5433680f98d82556207bc15b28f9033623894728047008c02f80cc81d700ec36d40cd970200e40668b5b157e03dc5b440cd8046033401c83530d860054287951123ee0e8c860838923da218442e801b0f9241040758b7b16b62afc5a58b79244a0e840aa842d20922ce2075c68b0c52210408192b50b0d033601c835304ba430442e9041019a2902072c657089d03368b7883714cd008e5c0802306c603345948b1d1656184c33f90c110ba1c543b58a70819b2dfc5bd834f00460d8c0668150811b0e243b24023811a008c061c28f16f902360118b7d050a008c5be808d1656027e334853d2a1102360118b7d0436184c0118b7d0be20d3c9fc4023802a008c5eb8b2d17f22fdc360834f011a2fcc57382d7013e06045fc850f23722f0c5d783a1264e447c216409f97e62f5c0878bed0cde3d4c4298851101a030c6ae84711786143c5f1408d8d16008c5968bf9069e2fdc2f88bd7002a2a7c16a8aab10a6212c40a905f011a2b9c1648a5f265e027c0758bec813f2a7c5fc85f1165a2b9c1648a5f0c521a1c1a78aab10a2214c16a868b0d8225341e7846f08e22f8c363850f161a2f0c445843520922eba046cb2d0b9218541958bc30a1e027a011c02316522c74a82885d0e2a08649938b2a804702340b4801500462fd45c6834f0c324474888885d17be1c547a98be923720902011c08d01f22fc45ea81690c261b844308815101a45841678a9d00460b540be8beb03d61624572836707b6051428784b5178247b407241eb8dc221748208861101a22842b98bc103c6143ca208be1044e07aa0bec58b286e)) (q (ReplayFast.packedGroup 6 0x20d453f8a1b171a2e3c0f58b8280d3029424889e310c2458424a838907324a5c09f82b5143101460e9843500461c041b2831700be009419b83350662059c0b18155062213e436a830d0d92014404a858f015a41fc9b9801900fe01f40348f8f0586121c30986e110ba438407e83fd25fe1a4c2dc942f235e107422181e0815b163c3808365062e0cdc198816302aa1b540bf82c3090e184c3708531033a217487080fd08424b441ee812507da0ac427681f108de1a4c13b4095886a008c380831702aa0b1c2988f8f0586121c248885d21c203f421083dd09d501460e9843500461c041b2805f004a0cdc19a833102ce058c0aa831109f21b5418686c9056601440a1907f26e6039403f807d00d201dc0958095015a0b0c24386130dc2217487080fd07fa4bfc3498277285e11bc174842281fb562c27540ad8daa01441598701062e03f423380ad16a2187c25540fd87fa4bfc2dc91af08ba3f42056c0e505661c0418b819d06960a9c34983b10b72084ca17820b02f6081c0fa90bf03620a6a04ac1550a620254052cb6116de291c56282df16a10256ac386130922278c430885d22c2438404a8421083a0f741c4839909da4a5ca154095899e128a028c2b30e020c5c0aa817f05860144298819d038a0d2c15386370426025481985b080a31c0418b817f090e0b0c24889e310ba08f487083e509da14b426f402d8252128a012c1d30046017c21a831109f21b541a18701061a0c5c1b280ad028603f41618019005a02849e481a906c60dbc296853121860854083886110be0ffc8b08801014a01ec10580c9027606d43ae8123026e41a403b811d004a014209bc02104b9048e8618861102a1ddc309813f0386095c31f8203112224f2064c1071e163a147868dcb10123c2203dd1ed08360fc4797807b20d102964f180c920d201dc08e802508fa014405240c987e2106c8848489014b54d44b5402d803204dc01684d280330b1c2d98018805b0d9416186130dc221848b085310a5a1edc11f8487062e08340b8802d0972045ca2a402d8566050c0d487b7047e1b2425082b50946163c11d81171fb60314015811d226601fc03e812b11fe07641bf83950bd60324152862908ba02945018ecb1e62093479d802d024504de24382c306ca0d8c1b78137218621848b084650972134e7878ed702ea360225cc9e30a6210741c49297073225aa232c6130946562c25084cf0bea338c81740fd82860c34a3a93c901fa06a4206836306de14c43728861042a3e3c35e8701097241a403b811d004a014423244b98d7a1c041f8910908cb12e45b78b51148e2e1450e83e5214d085625186550253188426940ad886a008c38086d500be07549e484e1047e1edc1a681a90a5a04a4056846482530d9418b84d90586184c370886122c208fc9e486c9241241a41a0801f07e2198c09485eb00fa16cc84e945f054e08544f144e1886a008c380831709b2121c161805f06de04dca2f849113c6217411e90e107ca14b427384df88de123a10ac0b920d200841f88531042a106c31b86350712475c12e896a89b33c6476d8e5683a7008c0e9843482ff395c78c817f1b0d134e25584cfab0e0ad425044ab96c212ac5b744b993c61c444b544ab89622cfa254c6810d7e27e45098a0f14320b4c23885430ce6473c89344a7968a0dac55b44a3949a291c51e8a3f09ba28e2250ca23142612c4507449b972e2b245c48b91285a292a248d505081d122e33f90c30875121e53c8485957a0c245b843658cfe0d92234c43314ed11861b082c7180a3e72219c67124564d9c219444f96de10f621e8b60825b2e4c0968a8688934d9c9088382887b4d9c3388a8088772b141fb8a46886b0c440a844339096409c207cabb07ee28f21fdc6870af10fbe565868707dd0fe61aa8a8687df2a1c2bc8b8a82a3008c2828150876344cc1d843838ce22a0a0a8c151173e05445b2838302a20fba1facac90af22e221f9ca4b06d62b221dec4690af905461c1815107060ef45a380af07b70d5453b43bda29a4d9c3388a748707008c1de83832aca008a1c1c02309f22d641c184f907b629e48d0885d0e2a2aac5b743efa29a2d520bec17d02a32d5c543815116cd05f60578a7502fa2d1a1edc35509f229e21dec4f916e50ebe31494b4870b48ac9938a94870713e45a4434d816e02e49e4801f00ee24521a5c62905590b7e1b582de85e32c0457c84dd15e5017e011850300bd0b1650a834b2a1a2af209fc13f149103de1a192bf06490276a5293730355017e011850501ee2c04011805f01ee2bd4162834d07062c1c07b8af701ee0bc430a86e110be21848b0805f28621afc2388b03013a0d6a12bc5f5056a08a412b409d8c1220044678a6f0cda027457e903f23f2075c3a1438387ca18541c18b3116222c9422388330fd6205448787df165d0e0e30a82f10dc221841c1881507ca18545858b23088e1f7c4878b1e87070bc430a86e110ba4384238912715e50b1627c8af881ef008c28280f684c723f4a8c410f868e043a113d50916c5039e2a280e681ef008c02f80f7069a098c5ca40f78046017c07b80eb03a71c0409c40f780be03ac011805f09f2184c38080f706b650c411382c516b22d1c370815b07ca218442e90410ca2284a07bc0f7168e2d8c0e9950902b60f9491c40f7a57e0d0c309867f0706) (ReplayFast.packedGroup 6 0x49457b4035806a0c44008850f012e05dc30483eb01fe244c09840ff81fe04c61ad943081ff19fc35e80ff16de2a0452384710c421b84430885f101a50c40568ac5171a15e430e932d170903fe309950510c21ddc40a813113f228b42fa82b50c7e110c07f8cf504ad03fe05080fe8263541442e90e110be218440a877d0eee458433f813108e220a42df94310c260d0c056817f02f6290c4fb850d148905ee0bd8a0504a22b020bdc6bd06d615e40bd417fa35e4d748d9417b94320a645c140ad8c121b0c2a686270d1652b40564131942a28fc1a8825102624cb45b541778a3a1c241878361027e2dcc5cb833902aa05dc0ad94b7160905de163919d1f3904fe2ad844e806b0044287809702ee042467a83eb2a2e19fc09f80351502291c0c88b00806b19fc23886bd0c2654143fe885f14de50c401a8afd0af22aca01ac399207e09d401a4177812e183418880110cfe143c1f583ff0a3a1c240bd834302fe2dcc5428b971222243423881bf0c26541419c92030d9208d448991dd10c2217c0aa81770fe6420c52583e9101a1e3c97c833f0a4e14945c883f31592126c0fd82d108ae115426181e505f60c141cc91d91f0105fe30683eb06aa0d3c53c8a8114de4d9ca8286c9046a244c3378861210628b453e880d14fe54fc532417b8622147438480110cfe143c04b817f06ba34246839303027e11c4901884b02f60cec582417f8c1a19fc1f586c9046a244c841831b0dc2218442e880d0e2a05ec5258b91159254fc24d417b8ab610f41c24171a4ea01ec0c2413f95f20b2451f4137a89e49d41a6412d837e29bc1a78a84812f0044188850f012e2d6459a8b61025243fc55d412990c221740f48862812f143c00883110642025c0948123a50604b45808b6f143a048c59f412d8c260bc43fe82c48253090c0938b0116de0d1c14241278cfe184ca8282f110c2218c3a787fd102a1c5c47288e9166e4cccaa084510193083c2908527097e130c0d7937e812f0044064850f0642049c016c02d16de287459f835122ca180405183e30fd61efc3bb925d0712025c52390bb0a660acc1098253039e533c5c2409786a21af43108229288a40f404b8b84805b0c44309950510c221743bb881521c208042fa8351005a105caa08589166e47742e782552326072485f8b3a805b0acc85d802c824f1b0c11a860b024e241c25586210c32291c5c681170431049e1ac81570c160c4433f86132a0a217c42e878f21c2049ca8391dd22ca05542e783dd156e035ca5b908505a60d8c2518627167a079448185750602419424f86371159049ea8288630e2e218440a880d0f7e184c1ac82350c16090c33f88e511d22cdc55e84510be64cccaa085210a4e1624159820f097e130c0d790bb21ba0a0c9bf806503a202843d282090816101c5b683e103ca436c1c74125868e42c2091c2d5116d032628780110192041e5ac8b65166a2d8407ec85b234a42ba064c50f0022031e19084152a0a217487087150ed61092008c31116ce143c5ba84710022288c5cc88cb168a0154a188a2316ce11c45cc88cb168a182436183eb0bea2a1c1a88919024e0d6c0c48a4d058e30141148617015a2e4c4278fa9018e072410982551eda1dec2b7882c818f40fc7a681cf171502b63459083066621f4333405594462e642fa8a8706a214741b08b9f0e124c9c3388461109609048828b0713de0554a5b401180aa00445838a8705aa0d1c3608b670d86049c1888b990a1e2dd4238815b03ce1e7c4f7836310461fac3f487ef0f7e44ac19594f30b8217242e78a4d018e4c0ca998b4505661144202863d0712162425a83ee8023015400840a58bde063204ac67104810046a6c8b9f160e2a1c5b382d50a1e2dd40ad89ef0da643ac195885500210156186805500ff0fe45cf40558a1e08d43648b9f150e2d9c5ba867108e246ec5a2860d21062e6417385f1025a2b2a028c435004a46ac188805f004613e418680512322443c2f6805500fe02548d580ad06ca46ac35e8107014a2a045b0952501fa2b12052c8ef21a211c43dc843916c502565a88b4709ba2cca03fcb4914f22dbc5b8929f00fe2dac14e861f0cda063202ac4350046443c2f69191235613e41a188c909b60e248f69343091e050c03d8095014a02b4064917900aa41fa064c107014603246d28d9b1aae127c5b041078d7a29cc59a8b3b156e19fc07ec4710fce20ca064c0a311de357c6d28d9b1aae11c41dc86aa815b12a450240a58d7a2d1c53a8b3314222d3455c867f08e2073c2bc830a812b2d2450a8a7916de2cdc03f8b6b01460f7c44b840880ff2d242238b3680a32d5c5b38a2316ea11c48c88b4511de2e62012c02300be10d4188802500fe13e4380813928320554028861306ca1b8442f885d10024384a1880fd14f22dc455e929f2a7101fe29a830d296e13e41638701027250c4016821509a500960118535004901ee05b879b017101a6a82822680a32d845b78b510e464682012c05f004a0cdc19881d3004610d418884f90daa0d0c380830d062e0d9402880a127924acca27945b280e0ffc03d810700ee41fc0cc8237041614b403f80a500d2184c37088610eee20547c780c9036a1d7404a89f9143e0c2450240958c2617d412b863f082e227c49e407f86960ab415385670c1e078c10990bf0dc211744309161101a)))) (q (q (q (ReplayFast.packedGroup 6 0xd4032802500a21b6a032c505004500d6032803514ed02562c99317219e044a01ac065150a00440a880f300ca147401a8a7f0742186c04a8a7910660f943f587c908562f945404035802205440798065006a144453c88330fd643ac3e4885507ca483c53e80ff150619a498b8a8081ff16a454094d30c2a112ca8e40f38022019453a40ad82b6448c89794f280cb00440328b4716ca19c41aa80ad16c6499c428884b0f122004882809516b2435c23786531576117c18484bd032e0bb2056c06516ca00440a888e111ba2d1c34a8b6106aa19c430a85f10896432c16e8aed0cee0f1c10781af035a495a04bd4d32ae216242e0954a80ff08b4ab8406580ca00440a8807f006a14445b988330fd61fa488287c90fe6025c5cd87e508962e5a04bc51116e60f9423886bf172e1854225842b0a420e748be849d23de0fd204ac5110069019603f801102a248ac4259105106600d42888b6f2456214442591051066144447488e510aa1c5c3c78853102a0d5433880030c2a17c42258113219654c433b82dd0b120f1c2618b71035e083c34480650e261adc40987310606025c04a86871579025e40687c9074242d4215843107ce4f2a04ac51116e20f1c2c48b6d0b4e1894a318543157a078c0b282d3043501fe0088b55002200d4915884b220a14445a48471105216fc2e58165157100d601a8a77006a2a1401a801102a201fc5438a751502468442e8715241e29f4431871705de29e48f5951e80ff00440a88035150e29d453991a10bfa218442e88630f7e1c5438b905724a2060c829406386d207348e44035806a004409c8063168e2d945b183db055d018e01a8139002205440318b551736468433684c110be200422f8ac880c719c491588511096200481391a116a6130422f8ab8806b00440318035037e0d7404b8095015a218442e880d0e2a48ac5aa8b9100fe2282056d11d23422d3a04ac097037e2d5c5cf8b932456214c4068d5d00ff42d42c481e30c8a0f341d8403580c606fc01a8b6716ca2bdc338828e806b004403f80350c52018c0df835d012a02b45aa91a110c203cc5a1831d22a63f62079c68b01862e5a056c67f2456212c81391a10dca02c457a4095802201fc34580350c52018c0df8b57173e2c1c91582d510a6212c82f80ad02aa0cac1158a2320f60252056c01116ae1a2c3149049012b2d140618b9880c700d41b7823b0022054403f94e702d652ec031865b0686025c04a80ad051a03fa056c6712456113442592b916a1025628e870916ae2e7c5c98b990ce2186c22590cb24022bb203fc07f012a2d645b283db02f9025604a8b55229a2dca04ac67124564d9c42592b9169101fe03f8b7480c71a2c314836f022e08ec2c786c90a3a539c0b594bb05b253040dd92cf210a11b4231827b0e1255f446b8168806b00440a88063012e0b9c04a81bf01e605f49158035109602b4813837b16ae031e1d08b92812f2d9c5b28b5f26b248aa04ac011012a00d403f8433018d01fe03f817d173d0256008815102d60b9c04b80952456214c425880d204e0dec5ab8acb149a0cb45c94097812e0e1c42e87152456031e5aa82bb1495025e5ab8b9f172648ac1d080c680c7018c1ae809681e72e7c52582ff160902b6429884b0f92409c82f8107149a2c1c05682d52ad1025e0df837701e63f62031c01102a2147404b851b02d6042409283552456048c429884b0f92205481380630ab610ea031c6bb0a362d5c5268b99209207fc03185f1094e41ac69294fa824b14745aa8b9f1496187c35e91a110c21f2440a904908da118c5a18b9720d634941ef85f31035048e35d86712456214442580c7204e0e748f7848b16ae0fbc5cc84992195042628e8708820f19fc8d086e10c4228ea07fcb55173e187c8d088610f924c648248b42818f214c42587c9204e494c056cb57149a188c98c90491689025e5b38b6524f6103a04ac3f3173d00d65ba803516e50156ad186b680231464008402da5060c94537401180220c4428e870b00aa46440164069ab0e2dba016c50f00220c4405680690a1e0c4400880ad00aa0254190802d0245015618880950a1e01540bb80fe80ab2d9c02a8b74812b031c04a801106221474ab34095820e143c04b80c70022025409281bf027e2e5c5828b732a5a0ce2083c50f012e031c30683eb00220c4421386c9046a244c8418107012b2d6404a8b60820f0c6c1ff867f0dc2217c43188010e2e041c2608525024a0424290412594f2112454241098cfe00d43368911121a0efc5c84107973611245b840c78486004418880970a1e0424063860b0a3a041c1a1812500d32d8459a8b59025201a2092c2f10642049c16a814516dd031e04b850f018d042628e8753018d041e38586d8818f031c08340ad973a2d9c5ba8b4504b62e6204bc011027100d633f922b0ce2212c9b390272a0228fa008c0350a1e025c1f5801116c22d6453b809514260d4405680ff0c12244c1978af681ff2d845098a7706a2184c5b282e3203d02b601a8a770022025c5b0850f16b20c4404a8a1306a214741638a3d056a03fc05690b115ed02b63048095142617d453b861307fe109ca1880ad16be213c88e8fa910c24f0c8b08815207205fc5ae40ff8e120d847ce409594ee0fac30680ff2a2e244c5b28af7069217c404a40ff94ee28f42348b650212) (ReplayFast.packedGroup 6 0xf94194404389a211dc3468ad502ce01c201dc517002100d65818309156500be11e8b52804b05248de401d8316065406b40158896149c3fa87f321c202aa008c025006a00740178b6316c200445a3801516b229dc01d86fb0d12507451e804314260d7c8c88b34808749549278af706860b54056403b8022005428e851a805f0094008801d168e00545ac8b6114ee00d428e844b0a36010c8c88b3508c600bc57b83730076298a021c01d16c2004401a80150a3a2d645a3851b0006238c36180430832118c304943100a2039437786eb237a123c24a887d082217aa028c34314ee19b44718af706b60b54891879f0fd2208c3c491010721010e00e8b6100221a545a3844b14ee0c5c55d83091f8d00ee59a8359142604dc028402f8c2a0f941a391230f3e1fac411837522022d7200ac0150086007401a801116c600bc01d86fb006a004400a802f00760d0c00e8b4716c2112c0218a7716ce01a4824931102aa2bdc1ad9051048628f483d8b5f0cfa4474430885d10c61f2440a90410eaa1c5c05e80a1035e14a2034cb67168e2d842258b6308f214743618b3508c617cc690806923ee123c809838923da050caa990091d7e1ee41dc8133204e132487f80a70fb901a625e86a1206e2b3c04687f6802b13e400a40438d2a147401a8011005e00ec288870a8077234c0b5803a803b009400e8035008601a403f8a7907ca20cc3f587e9220a1f243c787f301261bec344941d145a188c540844b000610ac35a839d07420c0c53f8625225a161c1b1837314ca078c537868705ae0bea049ca8301462a02034c043004a007401a801100fe01a437d91910d121bec28e80b106e6495437c912d08da183c049847107ca20cc2ab809681631a2437d941d0a3a11b405886bf08e220cc3f587e90fde203489580c9097a1ac42c48d5d018e44b42d4836328122acc1fd8afc819320cc88287f30fde44ac3f587bf07ca224c29180c7225a0d8c0cf940915e62c042f9840b000605d477840c795fe2cf4522834705aa1f02058c68915f22dbc59b8a3f0d820d1c30a800307be08b435881a116da16a48968b6b06c653c43ce88368147112ca98406980fe010c012801d0a3a00d4008806908da028c5a08b9516e210fc41980c9171d028e26080c70a41025e59e8a1b088a4462034c09700fe010c012801d006a50c41ac8069172a2dc450f861508960f9441985f50fd61f2440a842b2a960e741d0858929a62e3a034c043006a025c03f8025003a004426086790cda028c03488330fca17fc3f4844b073a20048ea8b8c80d350c41ac8b6f16da000c07c8317090a01a41638f8c812f01fc0218025003a147401a8011012e11b405880c70a4213045818b41172a2e3c06680c98c4a1a3c13c40c78fee1fd4870883316e22dbc59b84370c2a0f7c1ba8b6a812f1b0ca18834306b6055c05880c707ca20cc3f587ef220a1f2440a912b0fe6032430a844b2a6210ac5818b8f073a025a064cb01021e2e52063cb7111d62dbc5b68437000618945b5903f07322f2c0eb82cf091902c605184c1160624245ca821716e1028e1d086830bfe2dc45b7866d0ff501fe2888043803a028c0638a870c3e010cabc8a788087028c0638a87003a009401a801100fe29bc33f851d01ee2a04017844b215e0d6c4318717008629cc23180b1206d010e33f8a81215e21743aa824310c2112c4579049014205548229051035a06bc516804320f629fa051c0250a3a00d405194e90e1600ea063c0250a3a004428d80a3006a009400e8011005e0d0c06391a110ba1d5406480a101e502f630f82d520860cac2e085cf045e52e431f842f041e09f405e40f3a09205548d088630e2e0d0ca8f8b0105aa048413140a1a092055428e84bd0746044483f8419075a02840c340c9803a468443187170022009428e846d0a42009428e801108c611b405840c7806a028c0088025005e0d6c0ab80eb068600743618b0717320b5430a844b019241240aa80f3018e1482021c3a10c2a1f244068815085610c46ae90b50b7e1654021863e818f1fdc3fa87c920820caca7985cf149a10ac83d80c681e7147482484bd074641fc20c80b081932e6422584790a3a2d1423180b10a42404c3fb86a1159e02363df808d092502c625e91f7074647b40a19009093e3afa051c01d004a147401a801100fe146a049cb37142a211c5b6407f8a3a05ac9888479061a4fb4049846d08c60f7403f861f2342218443187c90e2e10ac29084bd093e0e8c0a18ebe80ff2d140288a2280cb19cc139401d804a0044032801d16a613045a88003062e08f47e64065803a004453a8025006a1a2437d941d147614445a4847123222ccc8b287ef2256019457a832300fd019637d92551422232c5a8401d802229d40128b570cfe01945a48471003a2d4c33684c1240620f411e869c803b00440328b4916ae009401a84710cfe1af453a851d16a2184ca8287fd0962477442f8af516660f7455c830d0af22d348848419003901960088025006a0194017c51d28620edc95f818b08da118ca27802e80cb00445ab802514ea19fc01a806515ea1d3c16a80f716a2541442e904106b6090c051904902aa02c419340a396a25414431871710c2205430988d911aa1474599846d2a82032499940658a3a05ac988830d07662ccc2368463142201460518d9e804b)) (q (ReplayFast.packedGroup 6 0xdc3864039800225b201bc0670a72017401d803700ce195c359853b258e2f242a684d1000217742f186610bca565c9b788bb01c6500487e803f055601a448d403780760174356805700ce00e4963936f006d01ae2f2854b0baa0a04ad48a1880d333946688291188d019e2a6854f00ba134490a8001003600cc6538d19009e01141da8d2f0d5a1aa467b8d2d042204ec88a405b800626b201bc5e50baa0a0400d83890a9600da02bc01b0712195c330865d0a96087437640538e361ea42e8403b80ba1aa469740398cba136c0724005a862001201bccbf19d2286201ac06d00d655ba017c669012900a606082f3005d007e1798ec2803b3dfc0f68eb6803346448d591e2802301e403e93888017002c00140078552059c015400180020044003907d0141004618b80068003004427f800725b600440038001030a0c5c0a58df905ed003601b8138800f004427f8001000e463400f8195031e064c0c58019003a00a4006402f85f23dda014c8bb22d5003645d823f007207cc006401f8002001c00c9255002200bc28a84ff0a16145c09c8037006a055400f803b2322014c50b87571671007e00f80288077055409c803700ee41fc8c88307003e22fa01ac001035600be0038001005e495401a9191289d00d60008007005e495402d8184805f004428a850b0a2e00bc000818500220004003851509fe142c28b8073006a019a017c155050e04e4038803707790066003800101d5001e00380010022145c25784b700321ad40464019800e063c0cc814302e5001e00380110686145c28a850b000246340344007802213fc28a80070002125c00c92c901de4e8c0c58193032a0a240dc84b300f605247328eb31be63fac770881f01a6023a00cc00102f2004428b84ff0a2a001c0008fd3005e00649b9907f231a1064ac28052805f0004008918d005d006600c8235296e0cfc93082db023900be1ae812d05e9001e00884ff000d00a602b8f1c800f0004008918d00de4e8c45d80010022145c28585150316064c0c7819501e200ec1a180b306ba0d8411f8483005e03d432d86631f263ac46f68f77004a03440f68e5b0052001a01dc00100f63b847598df31f7a3e747ee803b01f60a4c08f808fa0963512037c0110a2e01bc28a850b027200dc0aa8001003e3f4a037c0010022145c037808d80220d0c000850b0a2a01a60178fd280cf00047e58edd0022125c0a18eb100ce3f3c45f8900805f04e40178487015e2e6caa2806880f704b493c830e80ef1b0c15f80d480e746442314067800200442568d2f1a622b3c0c2400d9d863e147e98fb5001a380a02dd19100f500d609c80370069015623b849280a72df49c98a7a806b121c00f815b006a29ba028c477097500ee06880df1bdd0006008850b0076004400080a300a213fc384870b08021b0c34685d500490146051800102920474080801108ee00ec059808d0e161a34268864c80733f6c11d82a7069623b201bc675158d007e2438139077a00ba000c03b00220004028808d00a6015401b801f09a201dc381401f80aa03b40a1851520ea106408e801f08fe41a401c84ba80ab0b940a1805b0a2a1064059870b0d1a46f2029c08d00760044172808d000201440ea803b00221454385868d01da4b741ec805480a3000401d8011011a1c2438586c30d1a0144200808f0baa1824118845323790146008803b011a1c2c34687090d86000426880a30286016c23b82771151011e134948c80731a3495f8702800300ec04680010072029c01b40398002014c046803b00221c243858401011e1b0c34685d50c1608c42d991bc8003014c046803b0022125c38486c30e161a5434684d100e6024c0ea814308ee039424684bb0a2a46f484c812b029616cc93080470d6e0c3408d800106c60a840fb803900ce0f4c28f83c31ad6250426481150fc10006008808d00a600ec385868d09a201cc04981f701260234029803b0e121c2c008868d09a201cc0ea86c301ca46f428a85b3061a00041b6803996f601445f24001802200ec04680530e161c24361868d09a201cc04981d501ca050c23b84bb237a052c28a848d2132011c35b811b0b660c34a3a812b0d2a125c01c80670466147c1e18ec91d1635ac782894101f6000406c92fa81270044046803b0e16134434687090d8611dc39980e501561932039c26f0efe088c2064053811a00ec008805300e608c40a1803726e641f483f809308ee135c3468515091a1adc1d594310e1101ce046803b00220b940518011012e1a3423b848d0712006c03991bf0166040a039c097002211dc24683890036028c0a1868d0976145484c873300a6023401d86b7008e0eac2d585d70206199c39780730e120af436a94548157098442b40679dde36940ba8f3880a7023401d805300ce029e0b9870900ef50c495f807a80a7023401d801105ca023401d801101661c2438586d50d1a028c0a1847701ca123425d8515237a0f241be909900ee052c02386b7073615dc2098052814700ec046870b01431cf40084067811a00ec033808f8e12100403fc60b0c12513a033c011012e1a34047808d00761c2403f81c700ce11dc1304097811a024e01d870a811b13fc008407f828e0d6a039c76f0c1a01cc0748955083d01c657a8b530b9a2ae2034cac9157a2ae40578aca80a32e045a58b6915f6) (ReplayFast.packedGroup 6 0x26a04fc5f3013e1624aa588210173409c048409f86860f7c2f9850b134619fcabf80d5007a0ebc4d5403d8496257c186803d132d02261ef86150be61efc3e488151036102c8c78247018d00fe835895e8017182c4ad89a10c0626a42a1800b1366022404f822b132e1b0c05c851b00ee1344008803f11fd02e6305895b1342180c4d48543001626cc04f822b132e17640b593ec813f1e0404dc861012343fc4c0408981221c0400586031352150c305895b134218541ff84ff09b6040c29f81490111024600586030c16256c4d0861507fe553c26d870107fe040c27f89a90a86022627c89b31346269423880892a3202441898996812341fc0084089934a0f7c430885d2a1643844cb84ed02aa0042005c3ff0df624a4005809b017a030429f82252a9e0c52005c3ff08c6269c37d892901de002cac240738e2a2aaa033c6fd136501962cd81cf0149015e3158072800f13ec00340418c260102015c09f08a217cc30987f310421484293863f0c720f1c09e80db041e495a010c9a1074226aa00bd1dd134500460048001002e413405b80010022005e1b989b28023000400889b31fb6000431681b30a0a49a428b89a70daa01d40594011802e00044af82290c2e0d6412582c70bea0d0c18f8021002226cc015805712da26044d2887510f226844d782d301721afc1f2866d0cf6443466b8ed30f56206c39281cb011203da02bc0a3018100ae18b95a327ba041c2354021800214644d94011819600043618fb50042269c4d9800b091e3ec4375801080431c0437e8138802f00041ac895a80130004004835912b6000405b8057022e0dbc0658fdb0cb60b4411f835906861b0c4b68981134a1a040108065134e016c38080f9091a02e40a180110712005c0d489a9018a00aa032c96d0c261b8443080651352202c1cc80f3133d008600089810d0226942fa81170cb60b441b78613232200844cf83e300ce269c0e08109056602ac85d890f08c622ac7b24067a32225b402d910f235603e424685d3135204448df81190f7a1ad410f4057816e0d64000895f058e092c4ad896d130217d430983431f6a0fdc4308777102a094412c80911351002600089ad296e00044af800100120dac4c04009a96e000400480e328621b6c95f805b0e02092c4cf848d00ae1b74a0c94170be604642e9865b043e080a004d431134e002443088150f7e267c30984512a824ccc2b888ad24fe0ae415b8879078e0eea004c00900cd042622880d4820f1bf4a2185010136030405e95a327ba37e4233814f0a7d040e24793430929040622291ad20b2148207fc6690982459a073c47101cd03e602d848e81ef11cc23a816081eb0f74a8b958a81e70f8c228890e81df1bec36d402b872a00aa06ec68d01dd01ae06e806a81e3114417e840481df4634026873c81af035c166400781ae001a065c0d7019501ee06b807a81db035c0de407581ae01d2074c0d70e8d039606b839281c7035c43b40df81ae21b206ec0d707d9036606b82ca805700ac06bc00110f5035630981de81a7416c37040cd8d06130424040c982261b2c21640c78c2a550a060c6890df61ad205ec6890df61ac205cc9af061225b205bc001135902ce4cf89af1346096c4d240b180022602056c5fd0c3e1aec8d8885310961efc3e4902720ae463c88186e103360a5432494fa81571fac430845909cd02a65c38a7d06122b02053c7eb10c2411a051c4d10005028600089b2813b55544d8409b89aa000a03cc47700f1026628b8022812f033c06e842e812b1bec92a40938a86166c40b407fa3722a3c984405b80b614b4887919100fe14bc04e407f8c1601fc0b8405b899a016c4d984db0a5a46ac25e89ad021a26ba021c043139a19e44f940918392488a047c00112bd018e4d98063134902363418090804b0f7c3df933a802300440124083802209da03ec011159d01ee008890a80f3004441d407780221d22039c01121f501c600894c480df0044981406d802246f2035c011259d01a62f894b880cf0fdc4c34063935a56244d04061912a260202ec379074d0166370911d0cfe271a02bc6750d022642027c9af132e17344c04007a3c2001a026c011029646f2010c0b928d601e4010404b841e4dfa024d20f1351010e33a8f7880434f8c05b80b9054e008404c404187521b8201fc163008500f63108352807718840314037a0420a7a01ac47b243d00ce3148238803753942e282a28023017401f80571a5a34bc008955f007600442a5855102ae22ec96381db00d100466538011006e00fc32e80e504be125c01b8035009a099c0248059009600f400d803318fa334468c8d2d025e08141bc856f04fe1c4a008c05d007e00dc00d80330712329c02780a9029a015c69683c10022026c03083d7190e03b43da84970106323c0fe84af18fa010409791b50441004602e80a9029a019c1eb806d002201aa036c10b1a5d01ae033805d00ae34b401f806900d601e4135406b8a9615440ee401181da0044041406980360e24aca806a80cf017469080571a5a329c01f80370036152c2a6806702b2346403484450806309c9f18001088226fc4e1858d137901a600d83791a4234b41e0804f006e152c2a68153071a1ea43d387cf0e56116c2148c47033a4f8c64781b7184d019e69680371bb1015e01b902a807f01742968d2e8077))) (q (q (ReplayFast.packedGroup 6 0x440aa9431066a01e44d1867909824db48e380448007000400689a7000200b428c804f016e000c4d1866d134213043fd89aa8007006c05b85f5009e00b41218519068a08ac16a86c10cda00342b686250d1e14440018b5b11ba23845a38b590c2a112c1f28065010e2d743c685892a96208c410904106321f0c19585470a9210ac0af815d001e0e9a001c00d005a02dc2888001134e00cc2608679005a1a3c312856d009e000c00d85f5048614641a282d50d8219b4238802901c2172c2a385490b8606040af815d00b64a74252839d29a6161c2c48213218e32e44228031102a1c3caa586390f6611541d2405b8fb21f543e4883d0d3216242bf878d073a54dc5a6402988e2130433c82d50d8219b440e87db253a0e74a6985890051006e000800d134e013c000895b134626b4260867905aa0c7c000866d00b626840208437008a26a400d883f0f0e03a202dc5190059013e28b802d814219d4000866d0d2a00344d38265005a54244d64045a6b61a6499689a8805b217c3c488010d3a12f426094e90686268c9108981022251fa00cc3e501190036006910f0c161b6c1ad8019009e1394006805b22f2004200cc00d232200b402d8019008a123a00cc05b001a464400c85032a9d017e02089ac809f13e4019c001134900b600691aa80370d0c95f802c801b02dc05887010a0a003409c86130036180ca0c83430dc2217c01c8001135e20043c4953928c200ca00dc701016213fc0278505001a04e4034886110be019c8b0878910022e1c0548a7d16ba018434e84bd061a006c5b591f707460e24088805e80370b4c238801a80d3141438081390c260034370406781621c0442f8801000225b49a789ae80bf017c53e92971505017e02f8b872072287a02fc2d300c20c2494b833d05d9013e27f87010a0a147402f804e8027004c38240618cd619b453e405d80020992029c62d2171014603089b2808b0e0424a40418016267a015d0f7005500164ad89a509f226942888055209205544d68051286200147f78703262201044f38999007a262a020c5f50d8e010403b80530752184c02e8045132501062fa82d1008227d44ce866f04e10106168805d12fe08ac195912b0a162194020405d8c261a04136804513350016988800480ab11e4363869f00fd01464d689a5262201444d2405393ea279c4ca899d0cde0b5c13840518686144401f89b2808b17ec1754027a0c6433488040198d8601b400c83d10789006608e802708fa006201fc98104da265a015c2c700563ed201ec3670a2500ce33684ca805f141404c40298d820a5a00fcfff003e3f4a00ec029003900ae12589ac804b162416091af1371002e00589b1004a26bc01584c720c62682015c02f1365009601789b3001626c44d0802521d213e44d24025805e268430a80850066009425e84d10056008c069864122cd00ae35d83df0c2a17cc4ef89cd020201148b385210b8e27b41ce86430fee162434591f310361f2440a803e804b00cc017800b1342021401589df008a0e7401e89cd0d1a01442f9897d02864c3424a802510a501161ef86150be610ac06487c50f8616243dd871510421d9420585b70da218fc1c489e7049e12d44ae403d873a0e844f6803d10a616dc8f789e6807b1a2c30a85f3102a18e42c480b4805700cc4d080850056125c01185f30cfe03548d08861102a01a410783df0c2a1f2421780d108560e7c02287bf114a217438a80d30b6e1d9426180528057268c01984770a16268487483df0be6220443f89cf01e200ac3df902710a60502019c00b005e0ffc23189a107be02144fa89a70d7a347c0448861015654144ea850b139500be019802f0146268404285f300aa1bfc2c4949f104643843dd803c80ab144404289a107fe118c28b86bb1a3e026404487eb124500f61ef84f7134a507c3ba84e6805f00bc4468889001627c44d083df0c2a02142f9805512be145c4e4803d0f8a1f243e190e10f761c543fb882122ca18e431f89d309ee2df429085270da2102c3f684c3097e093c025403d8c5a0f7c30a842b074227ac347803c80ab015428b89c880ab1aec1ef86150be601544f581a1074210ac3e387c3216e208485a828b0c7d01563478625007b030c3f591650a22274a017c00b136226841ef8615010a17cc334803d01fe489c8b3802f10a613143df87c9102a506c215910100ba4f042e8403d810a26844d383df0c2a17cc27b84fd244e214c42587c9102a44142158639073a16242c994d3138e45944e840339362002e04d89a1010a00f400580670c2a34cc1c486c300661a448f2807d00a900ce01e800b0136268401989a700ce10dc4d140678dba180c4d440338dfa1b6a005c00b135e00f400589a1010a027c03386bd28324afc1ef86150be626a4019895b0cd6166c04982490149019e03386da813f002c01e94e88137002c4d740878c2a168c262954b104a208c40083190c921a6201ec00b1342021401e834300660ffc28289a70a2e02ca01ec0851342002c1a18511006726bc4d9867507be18542f9906301aa2184159803d0f7e1f2440a8289085e10ac3ef94b901760e744d485890b26169430190bf020a26ac043858300664d5c0f7824303b1002e4d08615010a0ffc005910f0dba560437d8463134e26cc35e809b26320e7404f89a5014e347c044409b8f92) (ReplayFast.packedGroup 5 0x244d7866d004a4c8a008c11706de4c04314807b0081003e28e802e800f001c28c805d062e00c47e94007800a090c4d0805d134e00ac4d78139000e187c056906306ae267c42e85890e2a46bc024400d8002265c00185170a2a142c4d089a5005626ccaa480ae800f19a41c14005807200340078005033a0132002c00d06e2001c008800d001e001405b8371000e0d0c022805704d24bcc01d8517000200ac4d089a5072e268a007c23b0c5a0dc492f80330c1a01d2002c00d0b120dc40038343008a08ec316801d016e0554041846f033a0ac4029850503e2146428b8099009e003c00d8019000a00a2029c16701b1013e2f8932710a6212c40a910509d22da4aa58b48801b0034047404586e201c40088007801a001c316808e806b478490982db00f5001e00e86f9002600e405b80a3006a001a01cc0010089003605b85050a32144404c8001007200ac4d28671001a2682026c37100a5012e031802a802b0d0c00a40039346000c4d9802b132e26b4a82885d0e2a50144b640258b260092022c51900bd000e28c89a10056265c4d685f10a2226940018396804714144d9401f873204d4076848c803b14143488023003a011434786890a2214640008987130626340668990803b1a2437586f50d22196c00e925f009a02fc0cc801e803b1a2437586f50d1e1a4432d801d0682555c0259512803b1a2437586f50d1e1a4402680bf0102066400e404d8dd601143478691078a4b5c84f92b107a9012e32c92b125ae0e2c4a740458d2200044d1403f802200f47f7401d83f20072001c003013900f6001830e8077000c1e5403380065302009c003002500c60018702805b000c384402b800626c2014c0031721006e0018b548033000c5b240178d8e1a8c356804d07450056001809d061e49e44cb401180060d82007c00316e5003698b8853102a1f242f8844b214641ac32787708007000c01c4009938a27b41d089cc800b112c00c40038012143c00089ad008200242728003061a0012001c009286200044d680032a7a0042004c001000626cc4d2800f0012000400189b3135a265c16a800d12b64a0c01f400d9366184c95f83430076257c006804101ea145400b400d92be090c00689a71366184c43a88790d8601bc4c089a111e21e843d6868107ca005422588210b821f2c06980970c7e18e4215813d0772012a007c001134a000c0aa800e80230d0c4d98997007a2602007c9b3135a0ce44d18515134215f487588630121000e007800300221bec0754011800226ba007c003000226bc34486fb012a00aa001c00d0cda00040168003013226b44cb85110a3226944d0804107ca)) (q (ReplayFast.packedGroup 4 0x49bc42e871500564c344b640098056001c0018005134626cc309867f12da0024370816b10ba00540394009800e000c4b68671134600144d993671349001e00385170a2a012a003c0090a0e13cc4d386c7000e01044d080551352037401389ae801314244d94007800e003400280230059001e4b6800700562aac05c884a800f002c0048023000e00aa004c0090019002e006800509fe00b2003c00d000a00b4005800709ea4c440204007934619fc006803d046a001c30986bd06861b244b689a50dc2136c07e847110be21744cf90e10c1a007c84189a913420f3c1f282d124b1002e4b689a30cfe00f40068005000e00b433886131356002c4d286e109b603f40738861133e0b848b0801f298626a2005c9ab000a00b41a184f5002e037c02089a1004214c4296816f02da22842ba85890b16078ca5989a9048a0392003c00d000e004c01f4009800a00b2003c001000e147418f805d062e003c009800900a254ac0cf8195034a069c76e8f1d1d6237b407d81a30116033c3a84009800e017418b800f0026140c27f896d06de045c05b800b0012010431486c90c1a00d40358075008d00260218a6b0082183401b8fc5001226bc02c866d2646217c160880101ad002e003805d062e003c0098503016e002c27f896d0022010430680371f8a) (ReplayFast.packedGroup 0 0x202dc0038003000a26cc003800300120d8c1b7895f0752))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28384 : (runProg 6 (evenMask 217) (s28384,get4 s28384 0) p28384).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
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
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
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
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 38] [2] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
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
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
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
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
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
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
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
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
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
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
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
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 43] [48] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h32 h46 h64 h78 h79 h90 h91 h96 h106 h110 h111 h120 h122
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u42 := (R u106 Z2136 106)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s28384 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3778,Z7797,(R u1 Z5 1)⟩,⟨(R u4 Z976 4),(R Z5081 u90 90),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1931,(R Z5859 u120 120),Z1931,Z1931⟩,⟨(R u53 Z2763 53),(R Z7030 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z173 68),(R Z4019 u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1125,(R (R (R (R Z5348 u32 32) u90 90) u96 96) u120 120),Z1125,Z1125⟩,⟨(R u121 Z2126 121),(R Z6230 u64 64),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3012 57),(R Z7187 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4453 u32 32) u96 96) u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1367,(R (R (R Z5517 u32 32) u96 96) u120 120),Z1367,Z1367⟩,⟨(R u111 Z2435 111),Z6546,(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨Z3302,Z7412,Z3302,Z3302⟩⟩,⟨⟨Z664,(R (R (R (R Z4800 u32 32) u78 78) u91 91) u96 96),Z664,Z664⟩,⟨(R u65 Z1694 65),(R (R Z5637 u32 32) u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2661,(R (R Z6825 u46 46) u110 110),Z2661,Z2661⟩,⟨Z3546,(R Z7611 u64 64),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3826,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1013 68),(R (R Z5125 u32 32) u96 96),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1974 u110 110),Z6002,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u53 Z2821 53),Z7070,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z228,(R (R Z4202 u32 32) u96 96),Z228,Z228⟩,⟨Z1163,(R Z5403 u90 90),Z1163,Z1163⟩,⟨(R Z2210 u47 47),Z6322,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3084,Z7228,Z3084,Z3084⟩⟩,⟨⟨(R Z515 u15 15),Z4490,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1449,(R Z5555 u120 120),Z1449,Z1449⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R Z6658 u46 46) u110 110),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3355,Z7455,Z3355,Z3355⟩⟩,⟨⟨(R u79 Z748 79),(R (R (R Z4827 u32 32) u78 78) u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1782,Z5657,Z1782,Z1782⟩,⟨Z2681,Z6872,Z2681,Z2681⟩,⟨Z3596,(R (R Z7656 u46 46) u110 110),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3860,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1069 117),(R (R Z5240 u32 32) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2026,Z6077,Z2026,Z2026⟩,⟨(R u57 Z2914 57),(R Z7106 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u79 Z309 79),(R Z4322 u91 91),(R u79 Z309 79),(R u79 Z309 79)⟩,⟨(R Z1208 u32 32),(R (R (R Z5437 u32 32) u91 91) u96 96),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2248,Z6402,Z2248,Z2248⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7282 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4642,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1499,(R (R Z5595 u32 32) u96 96),Z1499,Z1499⟩,⟨Z2507,(R (R Z6727 u46 46) u110 110),Z2507,Z2507⟩,⟨Z3417,(R Z7488 u64 64),Z3417,Z3417⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4855 u78 78) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1834 4),Z5736,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2725 53),(R Z6916 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3677,(R Z7704 u64 64),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3884,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1105,(R Z5303 u120 120),Z1105,Z1105⟩,⟨Z2058,Z6146,Z2058,Z2058⟩,⟨(R u121 Z2942 121),(R (R Z7133 u46 46) u110 110),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4435 u32 32) u96 96),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1293,(R Z5489 u91 91),Z1293,Z1293⟩,⟨(R u106 Z2284 106),Z6474,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7361 u64 64),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R Z620 u15 15),(R Z4772 u78 78),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R (R (R Z1552 u78 78) u90 90) u96 96),(R (R (R Z5621 u32 32) u96 96) u120 120),(R (R (R Z1552 u78 78) u90 90) u96 96),(R (R (R Z1552 u78 78) u90 90) u96 96)⟩,⟨Z2605,Z6780,Z2605,Z2605⟩,⟨Z3488,Z7533,Z3488,Z3488⟩⟩,⟨⟨(R Z916 u90 90),(R Z4889 u78 78),(R Z916 u90 90),(R Z916 u90 90)⟩,⟨(R u53 Z1877 53),Z5821,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u117 Z2745 117),(R Z6970 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3729,Z7748,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3786,(R (R Z7819 u46 46) u110 110),(R u1 Z13 1)⟩,⟨(R u4 Z984 4),(R Z5095 u91 91),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1947,Z5866,Z1947,Z1947⟩,⟨(R u117 Z2787 117),Z7042,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4037 u78 78),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1129,(R Z5352 u90 90),Z1129,Z1129⟩,⟨(R u106 Z2171 106),Z6266,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u121 Z3026 121),Z7196,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4457 u32 32) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1398,Z5521,Z1398,Z1398⟩,⟨(R u111 Z2439 111),(R Z6568 u64 64),(R u111 Z2439 111),(R u111 Z2439 111)⟩,⟨(R (R Z3314 u96 96) u120 120),Z7427,(R (R Z3314 u96 96) u120 120),(R (R Z3314 u96 96) u120 120)⟩⟩,⟨⟨(R Z678 u46 46),(R (R Z4806 u78 78) u91 91),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1712,(R (R Z5641 u32 32) u96 96),Z1712,Z1712⟩,⟨Z2666,Z6837,Z2666,Z2666⟩,⟨Z3566,Z7633,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3830,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u53 Z1027 53),Z5162,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1984,Z6022,Z1984,Z1984⟩,⟨(R u117 Z2845 117),(R (R Z7078 u46 46) u110 110),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z251,Z4230,Z251,Z251⟩,⟨Z1177,(R (R Z5408 u90 90) u120 120),Z1177,Z1177⟩,⟨(R u111 Z2216 111),Z6342,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨Z3095,Z7238,Z3095,Z3095⟩⟩,⟨⟨(R Z543 u91 91),Z4520,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1471,(R Z5568 u120 120),Z1471,Z1471⟩,⟨(R (R Z2479 u47 47) u64 64),(R (R Z6674 u46 46) u110 110),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3373,Z7461,Z3373,Z3373⟩⟩,⟨⟨(R u79 Z752 79),(R (R (R Z4832 u32 32) u78 78) u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1813,Z5687,Z1813,Z1813⟩,⟨Z2694,(R (R (R Z6880 u46 46) u64 64) u110 110),Z2694,Z2694⟩,⟨Z3633,(R (R Z7669 u46 46) u110 110),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3868,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1081,(R (R Z5244 u32 32) u96 96),Z1081,Z1081⟩,⟨Z2036,Z6094,Z2036,Z2036⟩,⟨(R u57 Z2920 57),Z7112,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z330,(R (R Z4354 u91 91) u120 120),Z330,Z330⟩,⟨(R Z1231 u120 120),(R (R (R Z5441 u32 32) u91 91) u96 96),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R Z2266 u42 42),Z6422,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7303 u46 46) u110 110),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4660 u120 120),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1507,(R (R Z5600 u32 32) u96 96),Z1507,Z1507⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6734,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3425,Z7504,Z3425,Z3425⟩⟩,⟨⟨Z864,(R Z4873 u78 78),Z864,Z864⟩,⟨(R u68 Z1848 68),Z5744,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2729 53),(R (R Z6928 u46 46) u110 110),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3684,Z7721,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3930,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1113,(R (R Z5321 u90 90) u91 91),Z1113,Z1113⟩,⟨(R Z2080 u120 120),(R Z6166 u64 64),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 Z2947 57),(R Z7144 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4439 u32 32) u96 96),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1305,(R Z5494 u91 91),Z1305,Z1305⟩,⟨(R (R Z2318 u46 46) u47 47),(R Z6490 u64 64),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨(R Z3237 u47 47),(R (R Z7384 u46 46) u110 110),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u79 Z640 79),(R Z4777 u78 78),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨Z1568,(R (R Z5625 u32 32) u96 96),Z1568,Z1568⟩,⟨(R Z2610 u122 122),Z6787,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3498,(R (R (R Z7563 u46 46) u64 64) u110 110),Z3498,Z3498⟩⟩,⟨⟨Z940,(R (R Z4894 u78 78) u120 120),Z940,Z940⟩,⟨(R u53 Z1888 53),(R Z5839 u120 120),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2751 117),Z6980,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3737,Z7757,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3797,(R Z7832 u64 64),(R u65 Z20 65)⟩,⟨(R u4 Z990 4),(R (R Z5116 u32 32) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1951,Z5962,Z1951,Z1951⟩,⟨(R u53 Z2807 53),(R (R Z7049 u46 46) u110 110),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4137 u32 32) u96 96),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1135,(R Z5371 u90 90),Z1135,Z1135⟩,⟨(R (R u106 Z2186 106) u122 122),Z6286,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨(R u121 Z3037 121),Z7204,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z440,(R (R Z4463 u32 32) u96 96),Z440,Z440⟩,⟨(R Z1419 u32 32),Z5531,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u111 (R u79 Z2443 79) 111),(R (R Z6614 u46 46) u110 110),(R u111 (R u79 Z2443 79) 111),(R u111 (R u79 Z2443 79) 111)⟩,⟨Z3323,Z7432,Z3323,Z3323⟩⟩,⟨⟨(R u79 Z739 79),(R (R Z4810 u78 78) u91 91),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R u106 Z1743 106),(R (R Z5645 u32 32) u96 96),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2670,(R (R Z6852 u46 46) u110 110),Z2670,Z2670⟩,⟨Z3583,Z7641,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3835,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1053 117),(R Z5215 u91 91),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z2002 u47 47),Z6038,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R Z2857 u120 120),Z7085,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z270,(R (R (R Z4262 u32 32) u90 90) u96 96),Z270,Z270⟩,⟨Z1181,(R (R Z5412 u90 90) u120 120),Z1181,Z1181⟩,⟨Z2224,Z6358,Z2224,Z2224⟩,⟨(R Z3099 u122 122),(R Z7247 u64 64),(R Z3099 u122 122),(R Z3099 u122 122)⟩⟩,⟨⟨(R u4 Z554 4),Z4598,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1476,Z5585,Z1476,Z1476⟩,⟨(R u111 Z2488 111),(R (R (R Z6700 u46 46) u64 64) u110 110),(R u111 Z2488 111),(R u111 Z2488 111)⟩,⟨Z3382,Z7472,Z3382,Z3382⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R (R (R Z4836 u32 32) u78 78) u96 96),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨Z1817,Z5693,Z1817,Z1817⟩,⟨(R Z2713 u120 120),Z6892,(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3642,(R (R Z7678 u46 46) u110 110),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3876,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1093,Z5251,Z1093,Z1093⟩,⟨Z2044,Z6106,Z2044,Z2044⟩,⟨(R u57 Z2927 57),Z7118,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4421 u32 32) u96 96),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1235,(R Z5455 u91 91),Z1235,Z1235⟩,⟨(R u106 Z2271 106),(R (R Z6434 u46 46) u110 110),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R (R Z3182 u46 46) u64 64),Z7323,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4678 u120 120),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1517,(R (R (R Z5604 u32 32) u96 96) u120 120),Z1517,Z1517⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6746,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3441,(R Z7511 u64 64),Z3441,Z3441⟩⟩,⟨⟨Z885,(R Z4878 u78 78),Z885,Z885⟩,⟨(R u68 Z1857 68),Z5797,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2736 53),(R (R Z6942 u46 46) u110 110),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3691,(R (R Z7728 u46 46) u110 110),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z3982 u78 78),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1117,(R Z5333 u90 90),Z1117,Z1117⟩,⟨(R u57 Z2095 57),Z6182,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2953 57),(R Z7157 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4443 u32 32) u96 96),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1346,(R Z5508 u91 91),Z1346,Z1346⟩,⟨(R Z2346 u110 110),Z6510,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R u111 Z3247 111),(R Z7391 u64 64),(R u111 Z3247 111),(R u111 Z3247 111)⟩⟩,⟨⟨(R Z650 u78 78),(R (R Z4788 u78 78) u90 90),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1594,(R (R Z5629 u32 32) u96 96),Z1594,Z1594⟩,⟨Z2634,Z6794,Z2634,Z2634⟩,⟨Z3505,Z7578,Z3505,Z3505⟩⟩,⟨⟨Z956,(R Z4901 u78 78),Z956,Z956⟩,⟨(R u117 Z1907 117),Z5845,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2755 53),(R (R Z6997 u46 46) u110 110),(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3756,Z7770,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3803,(R Z7842 u64 64),(R u65 Z24 65)⟩,⟨(R u68 Z1006 68),(R (R Z5121 u32 32) u96 96),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1969,Z5978,Z1969,Z1969⟩,⟨(R u53 Z2817 53),Z7058,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z214 65),Z4158,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1151,(R Z5398 u90 90),Z1151,Z1151⟩,⟨Z2191,Z6302,Z2191,Z2191⟩,⟨(R Z3073 u64 64),Z7220,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z464 u42 42),(R (R Z4468 u32 32) u96 96),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R (R (R Z1443 u90 90) u91 91) u96 96),(R Z5538 u120 120),(R (R (R Z1443 u90 90) u91 91) u96 96),(R (R (R Z1443 u90 90) u91 91) u96 96)⟩,⟨(R u111 (R u79 Z2447 79) 111),(R (R Z6638 u46 46) u110 110),(R u111 (R u79 Z2447 79) 111),(R u111 (R u79 Z2447 79) 111)⟩,⟨Z3341,(R (R Z7440 u46 46) u110 110),Z3341,Z3341⟩⟩,⟨⟨(R u111 (R u79 Z744 79) 111),(R Z4820 u78 78),(R u111 (R u79 Z744 79) 111),(R u111 (R u79 Z744 79) 111)⟩,⟨(R u106 Z1755 106),(R (R (R Z5649 u32 32) u96 96) u120 120),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2675,Z6861,Z2675,Z2675⟩,⟨Z3591,(R (R Z7648 u46 46) u110 110),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3841,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1062 117),(R (R Z5235 u32 32) u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u111 Z2012 111),Z6054,(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R Z2880 u64 64),Z7093,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R Z280 u78 78),(R Z4296 u90 90),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1192,(R (R (R Z5432 u32 32) u91 91) u96 96),Z1192,Z1192⟩,⟨Z2235,Z6381,Z2235,Z2235⟩,⟨(R Z3104 u122 122),Z7266,(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨(R u4 Z561 4),Z4622,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1495,(R (R Z5591 u32 32) u96 96),Z1495,Z1495⟩,⟨Z2498,Z6718,Z2498,Z2498⟩,⟨Z3388,(R (R Z7479 u46 46) u110 110),Z3388,Z3388⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z4844 u78 78),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R u4 Z1827 4),Z5717,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2717 u120 120),Z6899,(R Z2717 u120 120),(R Z2717 u120 120)⟩,⟨Z3671,Z7691,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3880,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z1101,Z5293,Z1101,Z1101⟩,⟨Z2052,Z6122,Z2052,Z2052⟩,⟨(R u121 Z2937 121),Z7126,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4427 u32 32) u96 96),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 Z1279 121),(R Z5474 u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 Z2279 106),Z6450,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R Z3206 u122 122),(R Z7342 u64 64),(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨Z607,Z4726,Z607,Z607⟩,⟨Z1535,(R (R Z5617 u32 32) u96 96),Z1535,Z1535⟩,⟨Z2582,(R Z6763 u64 64),Z2582,Z2582⟩,⟨Z3469,Z7522,Z3469,Z3469⟩⟩,⟨⟨(R Z911 u90 90),(R Z4884 u78 78),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R u68 Z1863 68),Z5802,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2740 117),(R Z6958 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3721,(R (R Z7737 u46 46) u110 110),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R (R Z3999 u32 32) u78 78) u96 96),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1121,(R (R (R Z5344 u32 32) u90 90) u96 96),Z1121,Z1121⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6210,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u57 Z3002 57),(R (R Z7168 u46 46) u110 110),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4447 u32 32) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1358,(R (R Z5513 u32 32) u96 96),Z1358,Z1358⟩,⟨(R u111 (R u79 Z2431 79) 111),Z6526,(R u111 (R u79 Z2431 79) 111),(R u111 (R u79 Z2431 79) 111)⟩,⟨Z3259,Z7400,Z3259,Z3259⟩⟩,⟨⟨Z657,(R (R Z4793 u78 78) u90 90),Z657,Z657⟩,⟨(R u1 Z1663 1),(R (R Z5633 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2649,Z6809,Z2649,Z2649⟩,⟨Z3533,(R (R Z7593 u46 46) u110 110),Z3533,Z3533⟩⟩,⟨⟨(R Z968 u91 91),(R (R (R Z5075 u32 32) u90 90) u96 96),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u117 Z1914 117),Z5852,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2759 53),(R Z7021 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3762,(R (R Z7783 u46 46) u110 110),Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3780,Z7801,(R u1 Z9 1)⟩,⟨(R u4 Z978 4),(R Z5083 u90 90),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1937,Z5860,Z1937,Z1937⟩,⟨(R u117 Z2784 117),(R (R (R Z7033 u46 46) u64 64) u110 110),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4027 u78 78),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1126,(R (R (R Z5349 u32 32) u90 90) u96 96),Z1126,Z1126⟩,⟨(R u121 Z2128 121),Z6238,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3013 57),Z7188,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4454 u32 32) u96 96) u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1394,(R (R Z5518 u32 32) u96 96),Z1394,Z1394⟩,⟨(R u111 (R u79 Z2436 79) 111),(R (R Z6554 u46 46) u110 110),(R u111 (R u79 Z2436 79) 111),(R u111 (R u79 Z2436 79) 111)⟩,⟨(R Z3311 u120 120),Z7416,(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩,⟨⟨Z666,(R (R Z4802 u78 78) u91 91),Z666,Z666⟩,⟨(R u65 Z1698 65),(R (R Z5638 u32 32) u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2662,(R Z6828 u64 64),Z2662,Z2662⟩,⟨Z3547,(R (R Z7619 u46 46) u110 110),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3827,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1015 68),(R (R Z5126 u32 32) u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1975 u110 110),Z6006,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u53 Z2822 53),Z7071,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z248,(R (R Z4203 u32 32) u96 96),Z248,Z248⟩,⟨Z1172,(R (R Z5404 u90 90) u120 120),Z1172,Z1172⟩,⟨(R Z2212 u47 47),Z6326,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3085,Z7232,Z3085,Z3085⟩⟩,⟨⟨Z517,(R Z4498 u120 120),Z517,Z517⟩,⟨Z1450,Z5556,Z1450,Z1450⟩,⟨(R (R Z2476 u46 46) u47 47),Z6666,(R (R Z2476 u46 46) u47 47),(R (R Z2476 u46 46) u47 47)⟩,⟨Z3357,(R (R Z7457 u46 46) u110 110),Z3357,Z3357⟩⟩,⟨⟨(R u111 (R u79 Z749 79) 111),(R (R (R Z4829 u32 32) u78 78) u96 96),(R u111 (R u79 Z749 79) 111),(R u111 (R u79 Z749 79) 111)⟩,⟨Z1787,Z5660,Z1787,Z1787⟩,⟨Z2683,(R Z6873 u64 64),Z2683,Z2683⟩,⟨Z3609,Z7658,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3861,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1076,(R (R Z5241 u32 32) u96 96),Z1076,Z1076⟩,⟨Z2030,Z6078,Z2030,Z2030⟩,⟨(R u57 Z2916 57),Z7107,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z310,(R Z4334 u91 91),Z310,Z310⟩,⟨Z1209,(R (R (R Z5438 u32 32) u91 91) u96 96),Z1209,Z1209⟩,⟨Z2249,Z6406,Z2249,Z2249⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R (R Z7289 u46 46) u64 64) u110 110),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4650,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1500,(R (R Z5596 u32 32) u96 96),Z1500,Z1500⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6730 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3418,Z7491,Z3418,Z3418⟩⟩,⟨⟨(R u65 Z849 65),(R Z4856 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1836 4),Z5737,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2726 53),Z6919,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3680,Z7706,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3885,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1107,Z5312,Z1107,Z1107⟩,⟨(R Z2077 u120 120),Z6150,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u121 Z2943 121),Z7135,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4436 u32 32) u96 96),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1299,(R (R Z5490 u91 91) u120 120),Z1299,Z1299⟩,⟨Z2293,(R (R Z6477 u46 46) u110 110),Z2293,Z2293⟩,⟨(R Z3233 u64 64),(R (R Z7366 u46 46) u110 110),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u79 Z637 79),(R Z4773 u78 78),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1553,(R (R Z5622 u32 32) u96 96),Z1553,Z1553⟩,⟨(R Z2607 u122 122),Z6781,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3489,Z7555,Z3489,Z3489⟩⟩,⟨⟨Z917,(R (R Z4890 u78 78) u120 120),Z917,Z917⟩,⟨(R u53 Z1879 53),Z5822,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2747 117),Z6973,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3732,(R (R Z7750 u46 46) u110 110),Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3787,Z7821,(R u1 Z14 1)⟩,⟨(R u4 Z986 4),(R (R Z5102 u32 32) u96 96),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1948 u46 46),Z5867,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2788 117),Z7043,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4038 u78 78),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1130,(R Z5356 u90 90),Z1130,Z1130⟩,⟨(R u106 Z2177 106),Z6270,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 Z3027 121),(R (R Z7198 u46 46) u110 110),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4458 u32 32) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1403,Z5523,Z1403,Z1403⟩,⟨(R u111 (R u79 Z2440 79) 111),Z6578,(R u111 (R u79 Z2440 79) 111),(R u111 (R u79 Z2440 79) 111)⟩,⟨(R (R Z3315 u96 96) u120 120),Z7428,(R (R Z3315 u96 96) u120 120),(R (R Z3315 u96 96) u120 120)⟩⟩,⟨⟨(R u111 (R u79 Z735 79) 111),(R (R Z4807 u78 78) u91 91),(R u111 (R u79 Z735 79) 111),(R u111 (R u79 Z735 79) 111)⟩,⟨Z1724,(R (R Z5642 u32 32) u96 96),Z1724,Z1724⟩,⟨Z2667,(R Z6838 u64 64),Z2667,Z2667⟩,⟨Z3568,Z7637,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3831,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u53 Z1032 53),Z5176,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z1998 u47 47),(R Z6026 u64 64),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2846 117),Z7080,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z254,(R Z4238 u120 120),Z254,Z254⟩,⟨Z1178,(R Z5409 u90 90),Z1178,Z1178⟩,⟨(R u111 Z2220 111),(R Z6346 u64 64),(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨Z3096,Z7242,Z3096,Z3096⟩⟩,⟨⟨Z546,Z4590,Z546,Z546⟩,⟨Z1472,Z5570,Z1472,Z1472⟩,⟨(R u111 Z2485 111),Z6682,(R u111 Z2485 111),(R u111 Z2485 111)⟩,⟨Z3375,Z7462,Z3375,Z3375⟩⟩,⟨⟨Z758,(R (R (R Z4833 u32 32) u78 78) u96 96),Z758,Z758⟩,⟨Z1814,(R Z5689 u120 120),Z1814,Z1814⟩,⟨Z2701,(R Z6883 u64 64),Z2701,Z2701⟩,⟨Z3635,(R (R Z7674 u46 46) u110 110),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3873,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1087,(R (R Z5245 u32 32) u96 96),Z1087,Z1087⟩,⟨Z2038,(R Z6098 u64 64),Z2038,Z2038⟩,⟨(R u57 Z2921 57),(R (R Z7114 u46 46) u110 110),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z334,(R Z4362 u91 91),Z334,Z334⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R (R Z5442 u32 32) u91 91) u96 96),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R Z2268 u42 42),Z6425,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R (R Z3179 u46 46) u64 64),Z7305,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z586 68),Z4668,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1508,(R (R Z5601 u32 32) u96 96),Z1508,Z1508⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6738,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3427,Z7506,Z3427,Z3427⟩⟩,⟨⟨Z869,(R Z4874 u78 78),Z869,Z869⟩,⟨(R u68 Z1851 68),Z5746,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2731 53),Z6934,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3686,(R Z7722 u64 64),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3950,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1114,(R (R Z5322 u90 90) u91 91),Z1114,Z1114⟩,⟨(R Z2081 u120 120),Z6170,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u57 Z2948 57),(R (R Z7148 u46 46) u110 110),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4440 u32 32) u96 96),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1310,(R Z5496 u91 91),Z1310,Z1310⟩,⟨(R (R Z2319 u46 46) u47 47),Z6494,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨(R u111 Z3243 111),Z7386,(R u111 Z3243 111),(R u111 Z3243 111)⟩⟩,⟨⟨(R u79 Z641 79),(R Z4779 u78 78),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1571,(R (R Z5626 u32 32) u96 96),Z1571,Z1571⟩,⟨(R Z2611 u122 122),(R (R Z6789 u46 46) u110 110),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3500,Z7567,Z3500,Z3500⟩⟩,⟨⟨Z941,(R Z4895 u78 78),Z941,Z941⟩,⟨(R u117 Z1900 117),Z5841,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2752 117),Z6990,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3738,(R Z7758 u64 64),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3799,(R (R Z7833 u46 46) u110 110),(R u65 Z21 65)⟩,⟨(R u68 Z999 68),(R (R Z5118 u32 32) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1957,Z5966,Z1957,Z1957⟩,⟨(R u53 Z2808 53),Z7051,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4138 u32 32) u96 96),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1137,(R Z5388 u90 90),Z1137,Z1137⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z6290 u64 64),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨(R Z3050 u91 91),Z7205,(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨Z446,(R (R Z4465 u32 32) u96 96),Z446,Z446⟩,⟨(R Z1420 u32 32),Z5533,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u111 Z2444 111),(R Z6626 u64 64),(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨Z3327,(R Z7433 u64 64),Z3327,Z3327⟩⟩,⟨⟨(R u111 (R u79 Z740 79) 111),(R (R Z4811 u78 78) u91 91),(R u111 (R u79 Z740 79) 111),(R u111 (R u79 Z740 79) 111)⟩,⟨Z1744,(R (R Z5646 u32 32) u96 96),Z1744,Z1744⟩,⟨Z2671,(R Z6855 u64 64),Z2671,Z2671⟩,⟨Z3585,(R Z7642 u64 64),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3837,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1056 117),(R Z5220 u91 91),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z2003 u47 47),Z6042,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨Z2871,Z7087,Z2871,Z2871⟩⟩,⟨⟨(R Z275 u78 78),(R Z4266 u90 90),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1182,(R (R (R Z5418 u32 32) u91 91) u96 96),Z1182,Z1182⟩,⟨Z2230,Z6362,Z2230,Z2230⟩,⟨(R Z3100 u122 122),(R Z7256 u64 64),(R Z3100 u122 122),(R Z3100 u122 122)⟩⟩,⟨⟨(R u4 Z555 4),Z4602,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1478,(R (R Z5587 u32 32) u96 96),Z1478,Z1478⟩,⟨(R u111 Z2489 111),(R Z6710 u64 64),(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨Z3384,(R (R Z7475 u46 46) u110 110),Z3384,Z3384⟩⟩,⟨⟨(R Z780 u15 15),(R (R (R Z4837 u32 32) u78 78) u96 96),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1818,Z5695,Z1818,Z1818⟩,⟨(R Z2714 u120 120),Z6893,(R Z2714 u120 120),(R Z2714 u120 120)⟩,⟨Z3644,(R (R Z7683 u46 46) u110 110),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3877,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1097,Z5261,Z1097,Z1097⟩,⟨Z2046,Z6110,Z2046,Z2046⟩,⟨(R u57 Z2928 57),Z7121,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4422 u32 32) u96 96),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u57 Z1239 57),(R Z5456 u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u106 Z2272 106),Z6442,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R Z3183 u46 46),Z7332,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u68 Z592 68),Z4686,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1518,(R (R Z5605 u32 32) u96 96),Z1518,Z1518⟩,⟨Z2560,(R Z6747 u64 64),Z2560,Z2560⟩,⟨Z3446,Z7512,Z3446,Z3446⟩⟩,⟨⟨Z887,(R Z4880 u78 78),Z887,Z887⟩,⟨(R u68 Z1859 68),(R Z5798 u120 120),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2737 117),(R Z6945 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3696,(R (R (R Z7729 u46 46) u64 64) u110 110),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z3984 u78 78),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1118,(R (R (R Z5340 u32 32) u90 90) u96 96),Z1118,Z1118⟩,⟨(R u57 Z2100 57),Z6190,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2955 57),(R (R Z7159 u46 46) u110 110),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4444 u32 32) u96 96),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1347,(R (R Z5509 u32 32) u96 96),Z1347,Z1347⟩,⟨(R u111 Z2428 111),Z6514,(R u111 Z2428 111),(R u111 Z2428 111)⟩,⟨(R u111 Z3254 111),(R (R Z7393 u46 46) u110 110),(R u111 Z3254 111),(R u111 Z3254 111)⟩⟩,⟨⟨Z653,(R (R Z4790 u78 78) u90 90),Z653,Z653⟩,⟨(R u79 Z1595 79),(R (R Z5630 u32 32) u96 96),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2635,Z6796,Z2635,Z2635⟩,⟨Z3527,Z7582,Z3527,Z3527⟩⟩,⟨⟨(R Z964 u91 91),(R Z4902 u78 78),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u117 Z1909 117),Z5846,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2756 53),(R Z7000 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3758,(R (R Z7772 u46 46) u110 110),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3806,(R (R (R Z7845 u46 46) u64 64) u110 110),(R u65 Z25 65)⟩,⟨(R u68 Z1008 68),(R (R Z5122 u32 32) u96 96),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1971 u110 110),Z5982,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u53 Z2818 53),(R (R Z7064 u46 46) u110 110),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z218 65),Z4166,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1158,(R (R Z5399 u90 90) u120 120),Z1158,Z1158⟩,⟨Z2193,Z6306,Z2193,Z2193⟩,⟨(R Z3074 u64 64),Z7221,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z466 u42 42),Z4470,(R Z466 u42 42),(R Z466 u42 42)⟩,⟨(R (R Z1444 u90 90) u91 91),Z5551,(R (R Z1444 u90 90) u91 91),(R (R Z1444 u90 90) u91 91)⟩,⟨(R u111 Z2448 111),Z6646,(R u111 Z2448 111),(R u111 Z2448 111)⟩,⟨Z3351,Z7442,Z3351,Z3351⟩⟩,⟨⟨(R u79 Z745 79),(R Z4824 u78 78),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1761,(R (R Z5650 u32 32) u96 96),Z1761,Z1761⟩,⟨Z2677,(R (R Z6865 u46 46) u110 110),Z2677,Z2677⟩,⟨Z3593,Z7650,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3854,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1064 117),(R (R Z5236 u32 32) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u111 Z2014 111),Z6058,(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R Z2881 u64 64),Z7095,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z281,(R Z4303 u90 90),Z281,Z281⟩,⟨Z1198,(R (R (R Z5434 u32 32) u91 91) u96 96),Z1198,Z1198⟩,⟨Z2239,(R (R Z6386 u46 46) u110 110),Z2239,Z2239⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7272,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4624,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1496,(R (R Z5592 u32 32) u96 96),Z1496,Z1496⟩,⟨Z2499,Z6719,Z2499,Z2499⟩,⟨Z3412,Z7481,Z3412,Z3412⟩⟩,⟨⟨(R u1 Z814 1),(R Z4852 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1828 4),(R Z5721 u120 120),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2718 u120 120),(R Z6900 u64 64),(R Z2718 u120 120),(R Z2718 u120 120)⟩,⟨Z3672,Z7695,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3881,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1102,(R Z5294 u120 120),Z1102,Z1102⟩,⟨Z2053,Z6126,Z2053,Z2053⟩,⟨(R u121 Z2938 121),(R Z7127 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4428 u32 32) u96 96),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 Z1280 121),(R Z5476 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 Z2280 106),Z6454,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R (R Z3207 u110 110) u122 122),(R (R Z7349 u46 46) u110 110),(R (R Z3207 u110 110) u122 122),(R (R Z3207 u110 110) u122 122)⟩⟩,⟨⟨Z609,(R (R (R Z4755 u32 32) u78 78) u96 96),Z609,Z609⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R Z5618 u32 32) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨Z2583,Z6764,Z2583,Z2583⟩,⟨Z3470,Z7525,Z3470,Z3470⟩⟩,⟨⟨Z913,(R (R Z4885 u78 78) u120 120),Z913,Z913⟩,⟨(R u68 Z1864 68),Z5804,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2741 117),Z6964,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3722,Z7739,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R (R Z4000 u32 32) u78 78) u96 96),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1122,(R (R (R Z5345 u32 32) u90 90) u96 96),Z1122,Z1122⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6214,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z3003 57),(R (R (R Z7169 u46 46) u64 64) u110 110),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4449 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1363,(R (R Z5514 u32 32) u96 96),Z1363,Z1363⟩,⟨(R u111 Z2432 111),(R Z6530 u64 64),(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨Z3291,Z7401,Z3291,Z3291⟩⟩,⟨⟨Z658,(R (R Z4797 u78 78) u90 90),Z658,Z658⟩,⟨(R u1 Z1668 1),(R (R (R Z5634 u32 32) u96 96) u120 120),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2658,Z6820,Z2658,Z2658⟩,⟨Z3534,Z7599,Z3534,Z3534⟩⟩,⟨⟨(R Z969 u91 91),(R Z5077 u90 90),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u117 Z1917 117),Z5854,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2760 53),(R (R Z7023 u46 46) u110 110),(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3763,Z7785,Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3782,Z7806,(R u1 Z11 1)⟩,⟨(R u4 Z980 4),(R (R (R Z5089 u32 32) u91 91) u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1945 u46 46),Z5861,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2785 117),(R Z7036 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z175,(R Z4031 u78 78),Z175,Z175⟩,⟨Z1127,(R (R (R Z5350 u32 32) u90 90) u96 96),Z1127,Z1127⟩,⟨(R u106 Z2164 106),Z6246,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z3014 57),Z7190,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4455 u32 32) u96 96) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1396,(R (R Z5519 u32 32) u96 96),Z1396,Z1396⟩,⟨(R u111 (R u79 Z2437 79) 111),Z6562,(R u111 (R u79 Z2437 79) 111),(R u111 (R u79 Z2437 79) 111)⟩,⟨(R (R Z3312 u96 96) u120 120),(R (R Z7419 u46 46) u110 110),(R (R Z3312 u96 96) u120 120),(R (R Z3312 u96 96) u120 120)⟩⟩,⟨⟨Z669,(R (R Z4804 u78 78) u91 91),Z669,Z669⟩,⟨(R u65 Z1700 65),(R (R (R Z5639 u32 32) u96 96) u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2663,Z6833,Z2663,Z2663⟩,⟨Z3550,(R (R (R Z7629 u46 46) u64 64) u110 110),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3828,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1016 68),Z5136,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1976 u110 110),Z6010,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u117 Z2843 117),Z7072,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z249,Z4206,Z249,Z249⟩,⟨Z1174,(R Z5405 u90 90),Z1174,Z1174⟩,⟨Z2213,Z6330,Z2213,Z2213⟩,⟨Z3086,(R (R Z7234 u46 46) u110 110),Z3086,Z3086⟩⟩,⟨⟨(R Z518 u15 15),Z4502,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1469,Z5558,Z1469,Z1469⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R Z6669 u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3359,Z7459,Z3359,Z3359⟩⟩,⟨⟨(R u111 (R u79 Z750 79) 111),(R (R (R Z4830 u32 32) u78 78) u96 96),(R u111 (R u79 Z750 79) 111),(R u111 (R u79 Z750 79) 111)⟩,⟨Z1788,Z5662,Z1788,Z1788⟩,⟨Z2684,(R (R Z6874 u46 46) u110 110),Z2684,Z2684⟩,⟨Z3613,(R Z7659 u64 64),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3862,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1077,(R (R Z5242 u32 32) u96 96),Z1077,Z1077⟩,⟨Z2032,Z6082,Z2032,Z2032⟩,⟨(R u57 Z2917 57),Z7108,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u79 Z321 79),(R Z4338 u91 91),(R u79 Z321 79),(R u79 Z321 79)⟩,⟨(R Z1229 u96 96),(R (R (R (R Z5439 u32 32) u91 91) u96 96) u120 120),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2259,Z6410,Z2259,Z2259⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7292 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4654,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1505,(R (R Z5597 u32 32) u96 96),Z1505,Z1505⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6732,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3422,Z7501,Z3422,Z3422⟩⟩,⟨⟨(R u65 Z851 65),(R Z4858 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1837 4),Z5738,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2727 53),Z6920,(R u53 Z2727 53),(R u53 Z2727 53)⟩,⟨Z3682,(R Z7717 u64 64),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3886,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1108,(R (R (R (R Z5314 u32 32) u90 90) u91 91) u96 96),Z1108,Z1108⟩,⟨Z2078,(R (R Z6154 u46 46) u110 110),Z2078,Z2078⟩,⟨(R u121 Z2944 121),(R Z7136 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4437 u32 32) u96 96),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1300,(R Z5492 u91 91),Z1300,Z1300⟩,⟨Z2295,(R (R Z6478 u46 46) u110 110),Z2295,Z2295⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7369 u64 64),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u79 Z638 79),(R Z4775 u78 78),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1564,(R (R Z5623 u32 32) u96 96),Z1564,Z1564⟩,⟨(R Z2608 u122 122),Z6783,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3493,(R Z7556 u64 64),Z3493,Z3493⟩⟩,⟨⟨Z935,(R Z4891 u78 78),Z935,Z935⟩,⟨(R u53 Z1885 53),Z5823,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2748 117),Z6976,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3733,(R Z7753 u64 64),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3789,(R Z7822 u64 64),(R u1 Z15 1)⟩,⟨(R u4 Z987 4),Z5108,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1949 u46 46),Z5954,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2789 117),Z7046,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4039 u78 78),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1132,(R Z5366 u90 90),Z1132,Z1132⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),Z6274,(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,⟨(R u121 Z3028 121),Z7200,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4461 u32 32) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1404,Z5525,Z1404,Z1404⟩,⟨(R u111 Z2441 111),(R (R Z6586 u46 46) u110 110),(R u111 Z2441 111),(R u111 Z2441 111)⟩,⟨(R (R Z3316 u96 96) u120 120),Z7429,(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨(R u79 Z737 79),(R (R Z4808 u78 78) u91 91),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R Z1734 u42 42),(R (R (R Z5643 u32 32) u96 96) u120 120),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2668,Z6842,Z2668,Z2668⟩,⟨Z3570,Z7638,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3832,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1038 53),(R (R (R Z5195 u32 32) u90 90) u96 96),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2000,Z6030,Z2000,Z2000⟩,⟨(R u117 Z2847 117),(R Z7081 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z258,Z4242,Z258,Z258⟩,⟨Z1179,(R Z5410 u90 90),Z1179,Z1179⟩,⟨(R u111 Z2221 111),Z6350,(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨Z3097,(R (R Z7244 u46 46) u110 110),Z3097,Z3097⟩⟩,⟨⟨(R u4 Z548 4),Z4594,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1473,Z5571,Z1473,Z1473⟩,⟨(R u111 Z2486 111),(R (R Z6694 u46 46) u110 110),(R u111 Z2486 111),(R u111 Z2486 111)⟩,⟨Z3376,Z7466,Z3376,Z3376⟩⟩,⟨⟨Z771,(R (R (R (R Z4834 u32 32) u78 78) u96 96) u120 120),Z771,Z771⟩,⟨Z1815,Z5691,Z1815,Z1815⟩,⟨Z2706,Z6888,Z2706,Z2706⟩,⟨Z3639,Z7676,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3874,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1088,(R (R Z5246 u32 32) u96 96),Z1088,Z1088⟩,⟨Z2040,(R Z6100 u64 64),Z2040,Z2040⟩,⟨(R u57 Z2922 57),Z7116,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4370 u32 32) u96 96),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z5443 u91 91),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R u106 Z2269 106),Z6426,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R Z3180 u64 64),(R Z7306 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u68 Z587 68),Z4672,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1509,(R (R Z5602 u32 32) u96 96),Z1509,Z1509⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6740,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3428,(R (R Z7508 u46 46) u110 110),Z3428,Z3428⟩⟩,⟨⟨Z873,(R Z4875 u78 78),Z873,Z873⟩,⟨(R u68 Z1853 68),(R Z5792 u120 120),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2732 53),Z6939,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3689,(R (R Z7723 u46 46) u110 110),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3954,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1115,(R (R Z5325 u90 90) u91 91),Z1115,Z1115⟩,⟨(R Z2082 u120 120),Z6174,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 Z2950 57),Z7150,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4441 u32 32) u96 96),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1311,(R Z5497 u91 91),Z1311,Z1311⟩,⟨(R Z2320 u46 46),Z6498,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3244,(R Z7387 u64 64),Z3244,Z3244⟩⟩,⟨⟨Z644,(R (R (R (R Z4786 u32 32) u78 78) u90 90) u96 96),Z644,Z644⟩,⟨(R (R Z1577 u15 15) u32 32),(R (R Z5627 u32 32) u96 96),(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩,⟨Z2613,Z6791,Z2613,Z2613⟩,⟨Z3501,(R (R Z7574 u46 46) u110 110),Z3501,Z3501⟩⟩,⟨⟨Z944,(R Z4897 u78 78),Z944,Z944⟩,⟨(R u117 Z1903 117),Z5842,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2753,(R Z6991 u64 64),Z2753,Z2753⟩,⟨Z3739,(R (R Z7764 u46 46) u110 110),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3800,(R (R Z7838 u46 46) u110 110),(R u65 Z22 65)⟩,⟨(R u68 Z1002 68),(R (R Z5119 u32 32) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1962,Z5970,Z1962,Z1962⟩,⟨(R u53 Z2809 53),(R Z7052 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z212 65),Z4142,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1143,(R (R Z5393 u90 90) u120 120),Z1143,Z1143⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),Z6294,(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,⟨Z3052,(R (R Z7211 u46 46) u110 110),Z3052,Z3052⟩⟩,⟨⟨Z461,(R (R Z4466 u32 32) u96 96),Z461,Z461⟩,⟨(R (R (R Z1441 u90 90) u91 91) u96 96),Z5534,(R (R (R Z1441 u90 90) u91 91) u96 96),(R (R (R Z1441 u90 90) u91 91) u96 96)⟩,⟨(R u111 (R u79 Z2445 79) 111),Z6630,(R u111 (R u79 Z2445 79) 111),(R u111 (R u79 Z2445 79) 111)⟩,⟨Z3331,Z7434,Z3331,Z3331⟩⟩,⟨⟨(R u111 (R u79 Z741 79) 111),(R (R Z4812 u78 78) u91 91),(R u111 (R u79 Z741 79) 111),(R u111 (R u79 Z741 79) 111)⟩,⟨(R u106 Z1746 106),(R (R (R Z5647 u32 32) u96 96) u120 120),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2672,Z6857,Z2672,Z2672⟩,⟨Z3586,Z7643,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3839,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1058 117),(R (R Z5222 u32 32) u96 96),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u111 Z2008 111),Z6046,(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨Z2875,Z7089,Z2875,Z2875⟩⟩,⟨⟨(R Z276 u78 78),(R Z4272 u90 90),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1186,(R Z5424 u91 91),Z1186,Z1186⟩,⟨(R u111 Z2233 111),Z6374,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R Z3101 u122 122),Z7259,(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨(R u4 Z557 4),Z4610,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1479,(R (R Z5589 u32 32) u96 96),Z1479,Z1479⟩,⟨(R u111 Z2490 111),(R Z6712 u64 64),(R u111 Z2490 111),(R u111 Z2490 111)⟩,⟨Z3385,Z7477,Z3385,Z3385⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z4838 u78 78),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u4 Z1822 4),Z5696,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2715 u120 120),Z6894,(R Z2715 u120 120),(R Z2715 u120 120)⟩,⟨Z3647,(R (R (R Z7684 u46 46) u64 64) u110 110),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3878,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1098,Z5263,Z1098,Z1098⟩,⟨Z2047,Z6114,Z2047,Z2047⟩,⟨(R u57 Z2929 57),Z7122,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4425 u32 32) u96 96),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u57 Z1242 57),(R Z5457 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2274,(R Z6446 u64 64),Z2274,Z2274⟩,⟨Z3199,Z7334,Z3199,Z3199⟩⟩,⟨⟨Z599,Z4702,Z599,Z599⟩,⟨Z1519,(R (R Z5606 u32 32) u96 96),Z1519,Z1519⟩,⟨Z2576,Z6749,Z2576,Z2576⟩,⟨Z3452,Z7516,Z3452,Z3452⟩⟩,⟨⟨Z888,(R Z4881 u78 78),Z888,Z888⟩,⟨(R u68 Z1860 68),Z5800,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2738 117),Z6948,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3716,(R Z7732 u64 64),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R (R Z3997 u32 32) u78 78) u96 96),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1119,(R (R (R Z5341 u32 32) u90 90) u96 96),Z1119,Z1119⟩,⟨(R u57 Z2102 57),Z6194,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3000 57),Z7161,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z387,(R (R Z4445 u32 32) u96 96),Z387,Z387⟩,⟨Z1349,(R (R Z5510 u32 32) u96 96),Z1349,Z1349⟩,⟨(R u111 Z2429 111),(R (R Z6517 u46 46) u110 110),(R u111 Z2429 111),(R u111 Z2429 111)⟩,⟨(R u111 Z3256 111),(R (R (R Z7394 u46 46) u64 64) u110 110),(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨Z654,(R (R Z4791 u78 78) u90 90),Z654,Z654⟩,⟨(R u79 Z1599 79),(R (R Z5631 u32 32) u96 96),(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨Z2639,Z6800,Z2639,Z2639⟩,⟨Z3530,Z7586,Z3530,Z3530⟩⟩,⟨⟨Z966,(R Z4903 u78 78),Z966,Z966⟩,⟨(R u117 Z1911 117),(R Z5848 u120 120),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2757 53),(R (R Z7005 u46 46) u110 110),(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3759,(R (R Z7778 u46 46) u110 110),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3809,(R (R (R Z7851 u46 46) u64 64) u110 110),(R u65 Z26 65)⟩,⟨(R u68 Z1010 68),(R (R (R Z5123 u32 32) u96 96) u120 120),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1972 u110 110),Z5986,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u53 Z2819 53),(R Z7067 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z219 65),Z4178,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1160,(R Z5401 u90 90),Z1160,Z1160⟩,⟨Z2197,Z6310,Z2197,Z2197⟩,⟨(R Z3075 u64 64),(R (R Z7223 u46 46) u110 110),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4478,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R (R Z1446 u90 90) u96 96),Z5552,(R (R Z1446 u90 90) u96 96),(R (R Z1446 u90 90) u96 96)⟩,⟨Z2454,Z6654,Z2454,Z2454⟩,⟨Z3352,(R Z7443 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R u111 (R u79 Z746 79) 111),(R Z4825 u78 78),(R u111 (R u79 Z746 79) 111),(R u111 (R u79 Z746 79) 111)⟩,⟨Z1765,(R (R Z5651 u32 32) u96 96),Z1765,Z1765⟩,⟨Z2678,(R Z6868 u64 64),Z2678,Z2678⟩,⟨Z3594,(R Z7651 u64 64),Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z88,Z3858,Z88,Z88⟩,⟨(R u117 Z1065 117),(R (R Z5238 u32 32) u96 96),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u111 Z2018 111),Z6062,(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨Z2882,Z7097,Z2882,Z2882⟩⟩,⟨⟨(R Z302 u15 15),(R Z4309 u90 90),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R Z1203 u32 32),(R (R (R Z5435 u32 32) u91 91) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2242,Z6394,Z2242,Z2242⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7277 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4630,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1497,(R (R Z5593 u32 32) u96 96),Z1497,Z1497⟩,⟨Z2500,Z6722,Z2500,Z2500⟩,⟨Z3413,(R (R Z7484 u46 46) u110 110),Z3413,Z3413⟩⟩,⟨⟨(R u65 Z840 65),(R Z4853 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1831 4),Z5732,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2721 53),Z6902,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3674,(R Z7696 u64 64),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3882,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1103,Z5296,Z1103,Z1103⟩,⟨Z2056,Z6130,Z2056,Z2056⟩,⟨(R u121 Z2939 121),Z7128,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4433 u32 32) u96 96),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5478 u91 91),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u106 Z2281 106),Z6466,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R (R Z3209 u110 110) u122 122),(R Z7352 u64 64),(R (R Z3209 u110 110) u122 122),(R (R Z3209 u110 110) u122 122)⟩⟩,⟨⟨Z618,(R Z4767 u78 78),Z618,Z618⟩,⟨(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R Z5619 u32 32) u96 96),(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R (R Z1549 u78 78) u90 90) u96 96)⟩,⟨Z2585,Z6769,Z2585,Z2585⟩,⟨Z3471,Z7529,Z3471,Z3471⟩⟩,⟨⟨(R Z914 u90 90),(R Z4887 u78 78),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1871,Z5817,Z1871,Z1871⟩,⟨(R u117 Z2742 117),Z6965,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3725,(R Z7740 u64 64),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4002 u78 78),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1123,(R (R (R Z5346 u32 32) u90 90) u96 96),Z1123,Z1123⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R Z6218 u46 46) u110 110),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z3010 57),(R Z7172 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4451 u32 32) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1364,(R (R Z5515 u32 32) u96 96),Z1364,Z1364⟩,⟨(R u111 Z2433 111),Z6534,(R u111 Z2433 111),(R u111 Z2433 111)⟩,⟨Z3293,Z7405,Z3293,Z3293⟩⟩,⟨⟨Z660,(R (R Z4798 u78 78) u90 90),Z660,Z660⟩,⟨(R u65 Z1689 65),(R (R Z5635 u32 32) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2659,Z6821,Z2659,Z2659⟩,⟨Z3540,(R (R Z7601 u46 46) u110 110),Z3540,Z3540⟩⟩,⟨⟨Z970,(R Z5079 u90 90),Z970,Z970⟩,⟨Z1919,Z5855,Z1919,Z1919⟩,⟨(R u53 Z2761 53),(R Z7026 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3775,(R (R Z7787 u46 46) u110 110),Z3775,Z3775⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3784,(R (R (R Z7814 u46 46) u64 64) u110 110),(R u1 Z12 1)⟩,⟨(R u4 Z982 4),(R Z5090 u91 91),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1946 u46 46),(R Z5865 u120 120),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u117 Z2786 117),Z7038,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u1 Z176 1),(R (R Z4035 u78 78) u120 120),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1128,(R (R (R Z5351 u32 32) u90 90) u96 96),Z1128,Z1128⟩,⟨(R u106 Z2166 106),Z6254,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u57 Z3015 57),Z7191,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4456 u32 32) u96 96) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1397,(R (R Z5520 u32 32) u96 96),Z1397,Z1397⟩,⟨(R u111 Z2438 111),(R Z6566 u64 64),(R u111 Z2438 111),(R u111 Z2438 111)⟩,⟨(R Z3313 u96 96),Z7423,(R Z3313 u96 96),(R Z3313 u96 96)⟩⟩,⟨⟨(R Z677 u46 46),(R (R Z4805 u78 78) u91 91),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1706,(R (R Z5640 u32 32) u96 96),Z1706,Z1706⟩,⟨Z2665,(R (R Z6835 u46 46) u110 110),Z2665,Z2665⟩,⟨Z3564,(R Z7632 u64 64),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3829,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1023,Z5141,Z1023,Z1023⟩,⟨Z1977,(R (R Z6014 u46 46) u110 110),Z1977,Z1977⟩,⟨(R u117 Z2844 117),Z7076,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z250,Z4218,Z250,Z250⟩,⟨Z1176,(R Z5407 u90 90),Z1176,Z1176⟩,⟨(R Z2215 u47 47),(R (R Z6334 u46 46) u110 110),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3088,(R Z7237 u64 64),Z3088,Z3088⟩⟩,⟨⟨(R u79 Z532 79),Z4506,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1470,Z5566,Z1470,Z1470⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R Z6670 u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3372,(R Z7460 u64 64),Z3372,Z3372⟩⟩,⟨⟨(R u111 (R u79 Z751 79) 111),(R (R (R Z4831 u32 32) u78 78) u96 96),(R u111 (R u79 Z751 79) 111),(R u111 (R u79 Z751 79) 111)⟩,⟨Z1789,Z5677,Z1789,Z1789⟩,⟨Z2690,(R (R Z6879 u46 46) u110 110),Z2690,Z2690⟩,⟨Z3620,(R (R Z7663 u46 46) u110 110),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3866,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1079,(R (R (R Z5243 u32 32) u96 96) u120 120),Z1079,Z1079⟩,⟨Z2033,(R (R Z6086 u46 46) u110 110),Z2033,Z2033⟩,⟨(R u57 Z2918 57),Z7109,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u79 Z327 79),(R Z4346 u91 91),(R u79 Z327 79),(R u79 Z327 79)⟩,⟨(R (R Z1230 u96 96) u120 120),(R (R (R Z5440 u32 32) u91 91) u96 96),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨(R Z2264 u42 42),Z6418,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7297,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4658 u120 120),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1506,(R (R Z5599 u32 32) u96 96),Z1506,Z1506⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6733,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3424,Z7502,Z3424,Z3424⟩⟩,⟨⟨Z859,(R Z4871 u78 78),Z859,Z859⟩,⟨(R u4 Z1838 4),Z5740,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2728 53),Z6923,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3683,(R (R Z7719 u46 46) u110 110),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z3922 u32 32) u96 96),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1110,(R (R Z5320 u90 90) u91 91),Z1110,Z1110⟩,⟨(R Z2079 u120 120),Z6162,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R (R u121 Z2945 121) u122 122),(R (R Z7141 u46 46) u110 110),(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4438 u32 32) u96 96),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1302,(R Z5493 u91 91),Z1302,Z1302⟩,⟨(R (R Z2316 u46 46) u47 47),Z6486,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7382 u64 64),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u79 Z639 79),(R Z4776 u78 78),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1566,(R (R Z5624 u32 32) u96 96),Z1566,Z1566⟩,⟨Z2609,Z6786,Z2609,Z2609⟩,⟨Z3495,(R (R Z7562 u46 46) u110 110),Z3495,Z3495⟩⟩,⟨⟨Z938,(R Z4893 u78 78),Z938,Z938⟩,⟨(R u53 Z1887 53),Z5838,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u117 Z2749 117),(R (R Z6978 u46 46) u110 110),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3735,(R (R Z7755 u46 46) u110 110),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3794,(R (R (R Z7829 u46 46) u64 64) u110 110),(R u1 Z18 1)⟩,⟨(R u4 Z989 4),(R (R Z5115 u32 32) u96 96),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1950 u46 46),Z5958,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2806,Z7047,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z206 65),Z4122,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1134,(R (R Z5369 u90 90) u120 120),Z1134,Z1134⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R Z6278 u46 46) u110 110),(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨(R u121 Z3036 121),(R Z7201 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z436,(R (R Z4462 u32 32) u96 96),Z436,Z436⟩,⟨(R Z1415 u32 32),(R Z5528 u120 120),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u111 (R u79 Z2442 79) 111),Z6594,(R u111 (R u79 Z2442 79) 111),(R u111 (R u79 Z2442 79) 111)⟩,⟨Z3319,(R (R Z7430 u46 46) u110 110),Z3319,Z3319⟩⟩,⟨⟨(R u111 (R u79 Z738 79) 111),(R (R (R Z4809 u78 78) u91 91) u120 120),(R u111 (R u79 Z738 79) 111),(R u111 (R u79 Z738 79) 111)⟩,⟨(R Z1736 u42 42),(R (R Z5644 u32 32) u96 96),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2669,(R (R Z6844 u46 46) u110 110),Z2669,Z2669⟩,⟨Z3575,(R (R Z7639 u46 46) u110 110),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3833,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1043 53),(R (R (R Z5209 u32 32) u91 91) u96 96),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R Z2001 u47 47),Z6034,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u117 Z2848 117),Z7084,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z264,(R (R (R Z4261 u32 32) u90 90) u96 96),Z264,Z264⟩,⟨Z1180,(R Z5411 u90 90),Z1180,Z1180⟩,⟨(R u111 Z2222 111),Z6354,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨Z3098,Z7246,Z3098,Z3098⟩⟩,⟨⟨(R u4 Z551 4),Z4596,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1474,Z5576,Z1474,Z1474⟩,⟨(R u111 Z2487 111),(R (R (R Z6698 u46 46) u64 64) u110 110),(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨Z3378,Z7468,Z3378,Z3378⟩⟩,⟨⟨Z773,(R (R (R Z4835 u32 32) u78 78) u96 96),Z773,Z773⟩,⟨Z1816,Z5692,Z1816,Z1816⟩,⟨Z2707,Z6889,Z2707,Z2707⟩,⟨Z3641,(R Z7677 u64 64),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3875,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1090,Z5247,Z1090,Z1090⟩,⟨Z2042,Z6102,Z2042,Z2042⟩,⟨(R u57 Z2926 57),(R Z7117 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4372 u32 32) u96 96),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z5447 u91 91),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R u106 Z2270 106),Z6430,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R (R Z3181 u46 46) u64 64),Z7310,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z589 68),Z4676,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1510,(R (R Z5603 u32 32) u96 96),Z1510,Z1510⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6744 u46 46) u110 110),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3430,Z7510,Z3430,Z3430⟩⟩,⟨⟨Z882,(R Z4876 u78 78),Z882,Z882⟩,⟨(R u68 Z1854 68),Z5793,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2735 53),Z6940,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3690,(R Z7726 u64 64),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z3958 u120 120),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1116,(R (R (R Z5327 u32 32) u90 90) u96 96),Z1116,Z1116⟩,⟨Z2083,Z6178,Z2083,Z2083⟩,⟨(R u57 Z2951 57),Z7156,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4442 u32 32) u96 96),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1313,(R Z5500 u91 91),Z1313,Z1313⟩,⟨(R u111 Z2336 111),Z6502,(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨(R u111 Z3245 111),(R (R Z7388 u46 46) u110 110),(R u111 Z3245 111),(R u111 Z3245 111)⟩⟩,⟨⟨Z645,(R (R Z4787 u78 78) u90 90),Z645,Z645⟩,⟨(R u79 Z1593 79),(R (R (R Z5628 u32 32) u96 96) u120 120),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2623,(R Z6792 u64 64),Z2623,Z2623⟩,⟨Z3503,Z7576,Z3503,Z3503⟩⟩,⟨⟨Z950,(R (R Z4898 u78 78) u120 120),Z950,Z950⟩,⟨(R u117 Z1905 117),(R Z5843 u120 120),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2754 53),Z6995,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3741,(R (R (R Z7765 u46 46) u64 64) u110 110),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3801,(R (R (R Z7839 u46 46) u64 64) u110 110),(R u65 Z23 65)⟩,⟨(R u68 Z1004 68),(R (R Z5120 u32 32) u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1963,Z5974,Z1963,Z1963⟩,⟨(R u53 Z2810 53),Z7053,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z213 65),Z4154,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1146,(R Z5395 u90 90),Z1146,Z1146⟩,⟨Z2189,Z6298,Z2189,Z2189⟩,⟨Z3072,Z7213,Z3072,Z3072⟩⟩,⟨⟨(R Z462 u42 42),(R (R Z4467 u32 32) u96 96),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R (R (R Z1442 u90 90) u91 91) u96 96),Z5535,(R (R (R Z1442 u90 90) u91 91) u96 96),(R (R (R Z1442 u90 90) u91 91) u96 96)⟩,⟨(R u111 (R u79 Z2446 79) 111),Z6634,(R u111 (R u79 Z2446 79) 111),(R u111 (R u79 Z2446 79) 111)⟩,⟨Z3337,Z7438,Z3337,Z3337⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R Z4813 u32 32) u78 78) u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u106 Z1749 106),(R (R (R Z5648 u32 32) u96 96) u120 120),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2673,(R (R Z6859 u46 46) u110 110),Z2673,Z2673⟩,⟨Z3589,Z7646,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3840,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1059 117),Z5228,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2010,Z6050,Z2010,Z2010⟩,⟨Z2878,(R (R Z7091 u46 46) u110 110),Z2878,Z2878⟩⟩,⟨⟨(R Z279 u78 78),(R Z4278 u90 90),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1189,(R (R (R Z5431 u32 32) u91 91) u96 96),Z1189,Z1189⟩,⟨(R u111 Z2234 111),Z6378,(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨(R Z3102 u122 122),(R Z7264 u64 64),(R Z3102 u122 122),(R Z3102 u122 122)⟩⟩,⟨⟨(R u4 Z560 4),Z4614,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1481,(R (R Z5590 u32 32) u96 96),Z1481,Z1481⟩,⟨Z2497,Z6716,Z2497,Z2497⟩,⟨Z3386,(R Z7478 u64 64),Z3386,Z3386⟩⟩,⟨⟨(R Z784 u32 32),(R Z4842 u78 78),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u4 Z1825 4),Z5699,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2716,(R (R Z6897 u46 46) u110 110),Z2716,Z2716⟩,⟨Z3651,Z7688,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3879,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1100,Z5278,Z1100,Z1100⟩,⟨Z2050,Z6118,Z2050,Z2050⟩,⟨(R u121 Z2936 121),(R (R Z7124 u46 46) u110 110),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4426 u32 32) u96 96),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u57 Z1248 57),(R Z5473 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2278,Z6449,Z2278,Z2278⟩,⟨(R (R Z3205 u110 110) u122 122),(R (R Z7339 u46 46) u110 110),(R (R Z3205 u110 110) u122 122),(R (R Z3205 u110 110) u122 122)⟩⟩,⟨⟨Z605,(R Z4714 u120 120),Z605,Z605⟩,⟨Z1520,(R (R Z5607 u32 32) u96 96),Z1520,Z1520⟩,⟨Z2581,(R (R Z6760 u46 46) u110 110),Z2581,Z2581⟩,⟨Z3456,Z7520,Z3456,Z3456⟩⟩,⟨⟨Z897,(R Z4883 u78 78),Z897,Z897⟩,⟨(R u68 Z1862 68),Z5801,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2739 117),Z6957,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3719,Z7733,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R (R Z3998 u32 32) u78 78) u96 96),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1120,(R (R (R Z5343 u32 32) u90 90) u96 96),Z1120,Z1120⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6206,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z3001 57),(R Z7162 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4446 u32 32) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1353,(R (R Z5512 u32 32) u96 96),Z1353,Z1353⟩,⟨(R u111 Z2430 111),(R (R Z6518 u46 46) u110 110),(R u111 Z2430 111),(R u111 Z2430 111)⟩,⟨(R u111 Z3257 111),(R Z7397 u64 64),(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨Z655,(R (R Z4792 u78 78) u90 90),Z655,Z655⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R Z5632 u32 32) u96 96),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2645,Z6804,Z2645,Z2645⟩,⟨Z3531,(R Z7587 u64 64),Z3531,Z3531⟩⟩,⟨⟨(R Z967 u91 91),(R (R Z5060 u32 32) u96 96),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u117 Z1913 117),(R Z5849 u120 120),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2758 53),(R Z7008 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3761,(R Z7781 u64 64),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3823,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1012 68),(R (R Z5124 u32 32) u96 96),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1973,Z5990,Z1973,Z1973⟩,⟨(R u53 Z2820 53),Z7068,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z225,(R (R Z4201 u32 32) u96 96),Z225,Z225⟩,⟨Z1161,(R Z5402 u90 90),Z1161,Z1161⟩,⟨Z2198,Z6318,Z2198,Z2198⟩,⟨Z3076,(R Z7226 u64 64),Z3076,Z3076⟩⟩,⟨⟨(R Z514 u15 15),Z4482,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1447,Z5553,Z1447,Z1447⟩,⟨Z2472,(R (R Z6657 u46 46) u110 110),Z2472,Z2472⟩,⟨Z3353,(R (R Z7449 u46 46) u110 110),Z3353,Z3353⟩⟩,⟨⟨(R u111 (R u79 Z747 79) 111),(R (R (R Z4826 u32 32) u78 78) u96 96),(R u111 (R u79 Z747 79) 111),(R u111 (R u79 Z747 79) 111)⟩,⟨Z1770,(R (R Z5652 u32 32) u96 96),Z1770,Z1770⟩,⟨Z2679,(R (R Z6870 u46 46) u110 110),Z2679,Z2679⟩,⟨Z3595,Z7653,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3859,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1067 117),(R (R Z5239 u32 32) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u111 Z2023 111),Z6074,(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨(R Z2883 u64 64),Z7098,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R Z303 u15 15),(R (R (R Z4318 u32 32) u91 91) u96 96),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R Z1207 u32 32),(R (R (R Z5436 u32 32) u91 91) u96 96),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2247,(R Z6398 u64 64),Z2247,Z2247⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7279 u46 46) u110 110),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4638,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1498,(R (R (R Z5594 u32 32) u96 96) u120 120),Z1498,Z1498⟩,⟨(R Z2506 u110 110),Z6725,(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3415,(R (R (R Z7485 u46 46) u64 64) u110 110),Z3415,Z3415⟩⟩,⟨⟨(R u65 Z843 65),(R Z4854 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1833 4),(R Z5734 u120 120),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2724 53),Z6910,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3675,Z7699,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3883,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1104,Z5297,Z1104,Z1104⟩,⟨Z2057,Z6142,Z2057,Z2057⟩,⟨(R u121 Z2941 121),Z7131,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4434 u32 32) u96 96),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1290,(R Z5488 u91 91),Z1290,Z1290⟩,⟨(R u106 Z2282 106),Z6470,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3211,(R (R Z7358 u46 46) u110 110),Z3211,Z3211⟩⟩,⟨⟨Z619,(R (R (R Z4771 u32 32) u78 78) u96 96),Z619,Z619⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z5620 u32 32) u96 96),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2602,(R (R Z6775 u46 46) u110 110),Z2602,Z2602⟩,⟨Z3472,(R Z7530 u64 64),Z3472,Z3472⟩⟩,⟨⟨(R Z915 u90 90),(R Z4888 u78 78),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u53 Z1874 53),(R Z5819 u120 120),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2744 117),(R (R Z6967 u46 46) u110 110),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3727,(R (R Z7744 u46 46) u110 110),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4017 u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1124,(R (R (R Z5347 u32 32) u90 90) u96 96),Z1124,Z1124⟩,⟨(R u121 Z2125 121),Z6226,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3011 57),Z7182,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4452 u32 32) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1365,(R (R Z5516 u32 32) u96 96),Z1365,Z1365⟩,⟨(R u111 (R u79 Z2434 79) 111),Z6542,(R u111 (R u79 Z2434 79) 111),(R u111 (R u79 Z2434 79) 111)⟩,⟨Z3296,Z7409,Z3296,Z3296⟩⟩,⟨⟨Z663,(R (R Z4799 u78 78) u91 91),Z663,Z663⟩,⟨(R u65 Z1692 65),(R (R Z5636 u32 32) u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2660,Z6823,Z2660,Z2660⟩,⟨Z3545,(R Z7604 u64 64),Z3545,Z3545⟩⟩,⟨⟨(R u4 Z973 4),(R Z5080 u90 90),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1924,Z5856,Z1924,Z1924⟩,⟨(R u53 Z2762 53),(R (R Z7027 u46 46) u110 110),(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3776,(R (R (R Z7793 u46 46) u64 64) u110 110),Z3776,Z3776⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28384 ok28384)
