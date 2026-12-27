import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s30055 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 3539303) (lf 155659) (lf 155659)) (node (lf 8412526037914533249156) (lf 1026919677798285340) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5973352521) (lf 1022421578547707918) (lf 5973352521) (lf 5973352521)) (node (lf 15906676941) (lf 882793497961725974) (lf 15906676941) (lf 15906676941))) (node (node (lf 11476770955) (lf 139646903238684) (lf 11476770955) (lf 11476770955)) (node (lf 1433647) (lf 7896044219945569435678) (lf 1433647) (lf 1433647)) (node (lf 113813078204559) (lf 124809066578008) (lf 113813078204559) (lf 113813078204559)) (node (lf 1859795) (lf 122059079548998) (lf 1859795) (lf 1859795))) (node (node (lf 10403094675) (lf 9060433974) (lf 10403094675) (lf 10403094675)) (node (lf 1098977826827436180) (lf 8412553062806469427246) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 122610110881943) (lf 124809469476926) (lf 122610110881943) (lf 122610110881943)) (lf 141304224719069)) (node (node (lf 837756402512576650) (lf 139646903238752) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 69823216705567) (lf 963872580879171642) (lf 69823216705567) (lf 69823216705567)) (node (lf 9003074083391570215076) (lf 7010591487311040937996) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3211559))) (node (node (node (lf 1335443) (lf 3187075) (lf 1335443) (lf 1335443)) (node (lf 3288670247) (lf 102261024309276) (lf 3288670247) (lf 3288670247)) (node (lf 6107537483) (lf 1022424877485293588) (lf 6107537483) (lf 6107537483)) (node (lf 17114718439) (lf 999907978994302998) (lf 17114718439) (lf 17114718439))) (node (node (lf 774698310208405636) (lf 94566925910060) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 105015105904783) (lf 9372080983420424912926) (lf 105015105904783) (lf 105015105904783)) (node (lf 114912858316945) (lf 1022435873675477028) (lf 114912858316945) (lf 114912858316945)) (node (lf 16980549845) (lf 1153022670682914852) (lf 16980549845) (lf 16980549845))) (node (node (lf 117110136316053) (lf 1035930177937129530) (lf 117110136316053) (lf 117110136316053)) (node (lf 4228341787) (lf 837768492777685044) (lf 4228341787) (lf 4228341787)) (node (lf 9076798001593970114710) (lf 138003609075782) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 9445881521099734106334)) (node (node (lf 88521357582479) (lf 810734797835190300) (lf 88521357582479) (lf 88521357582479)) (node (lf 466993) (lf 9371981919621785370682) (lf 466993) (lf 466993)) (node (lf 1621353597059530792) (lf 6493947546356924235790) (lf 1621353597059530792) (lf 1621353597059530792)) (lf 3350935))) (node (node (node (lf 581639) (lf 113258623778823) (lf 581639) (lf 581639)) (node (lf 12416589993) (lf 116554675683356) (lf 12416589993) (lf 12416589993)) (node (lf 121509793849541) (lf 1022424877619511318) (lf 121509793849541) (lf 121509793849541)) (node (lf 17248919729) (lf 7010510430214329516058) (lf 17248919729) (lf 17248919729))) (node (node (lf 113810124972175) (lf 95666437537838) (lf 113810124972175) (lf 113810124972175)) (node (lf 11879702697) (lf 837764095133827116) (lf 11879702697) (lf 11879702697)) (node (lf 14430134419) (lf 138003608813606) (lf 14430134419) (lf 14430134419)) (node (lf 17114783959) (lf 140752253747248) (lf 17114783959) (lf 17114783959))) (node (node (lf 963857191810515078) (lf 1026933973664432206) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 3959857197) (lf 9371981916323250487348) (lf 3959857197) (lf 3959857197)) (node (lf 139103053717709) (lf 16846143708) (lf 139103053717709) (lf 139103053717709)) (lf 3211529)) (node (node (lf 7010483411371519295630) (lf 837764092583575580) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 117111747322053) (lf 9372081014206750490710) (lf 117111747322053) (lf 117111747322053)) (node (lf 909387) (lf 1153018271159943182) (lf 909387) (lf 909387)) (lf 3490127))) (node (node (node (lf 1253509) (lf 112159246352412) (lf 1253509) (lf 1253509)) (node (lf 1417261) (lf 1144040757645852700) (lf 1417261) (lf 1417261)) (node (lf 8707854107422429315212) (lf 138003474497562) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 974899) (lf 936845490254381104) (lf 974899) (lf 974899))) (node (node (lf 9731956877) (lf 98964972716084) (lf 9731956877) (lf 9731956877)) (node (lf 1482805) (lf 6862999539014284247086) (lf 1482805) (lf 1482805)) (node (lf 134705007206549) (lf 140752723509296) (lf 134705007206549) (lf 134705007206549)) (node (lf 1153056760913527000) (lf 122060556189758) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 14563942553) (lf 1035945571099918422) (lf 14563942553) (lf 14563942553)) (node (lf 1564735) (lf 1135032458745249846) (lf 1564735) (lf 1564735)) (node (lf 23623114840) (lf 720657313635139596) (lf 23623114840) (lf 23623114840)) (lf 3178773)) (node (node (lf 11476983971) (lf 954858784151683100) (lf 11476983971) (lf 11476983971)) (node (lf 127007486173379) (lf 1022431474018287628) (lf 127007486173379) (lf 127007486173379)) (node (lf 2056395) (lf 6494001592850987663380) (lf 2056395) (lf 2056395)) (lf 3473755)))) (node (node (node (node (lf 548883) (lf 3391851) (lf 548883) (lf 548883)) (node (lf 88858040197222780681601030) (lf 102258474139676) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14027399367) (lf 1022435872199081998) (lf 14027399367) (lf 14027399367)) (node (lf 15906480301) (lf 120957017702422) (lf 15906480301) (lf 15906480301))) (node (node (lf 13624270987) (lf 86870344515614) (lf 13624270987) (lf 13624270987)) (node (lf 34637770711055) (lf 9297996769550045495326) (lf 34637770711055) (lf 34637770711055)) (node (lf 131406606491791) (lf 15235530912) (lf 131406606491791) (lf 131406606491791)) (node (lf 2007157) (lf 120960775880792) (lf 2007157) (lf 2007157))) (node (node (lf 12013723795) (lf 138547391594550) (lf 12013723795) (lf 12013723795)) (node (lf 31339772698647) (lf 8486430111093989425198) (lf 31339772698647) (lf 31339772698647)) (node (lf 122609976631495) (lf 1022425980218163268) (lf 122609976631495) (lf 122609976631495)) (lf 1139548161054703836)) (node (node (lf 1946329101) (lf 1135032459349426276) (lf 1946329101) (lf 1946329101)) (node (lf 105015911243935) (lf 9298122885732774887482) (lf 105015911243935) (lf 105015911243935)) (node (lf 108203214782563847118798886) (lf 999917873928011788) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3440943))) (node (node (node (lf 106501) (lf 3416479) (lf 106501) (lf 106501)) (node (lf 3825541157) (lf 1144016568389681180) (lf 3825541157) (lf 3825541157)) (node (lf 13893214411) (lf 124809334915092) (lf 13893214411) (lf 13893214411)) (node (lf 17114718383) (lf 140752253534230) (lf 17114718383) (lf 17114718383))) (node (node (lf 918828891648401540) (lf 918828887084204039) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 7010555477762724118670) (lf 9371729710346070769708) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14027432081) (lf 140752723410980) (lf 14027432081) (lf 14027432081)) (node (lf 16443416757) (lf 1153018272770555942) (lf 16443416757) (lf 16443416757))) (node (node (lf 954862087250813060) (lf 1144016568994218042) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 105015911276699) (lf 9297996781644673400884) (lf 105015911276699) (lf 105015911276699)) (node (lf 12691760790363645214744) (lf 1022435876628267088) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 17249067261)) (node (node (lf 122606352326799) (lf 927828389891653660) (lf 122606352326799) (lf 122606352326799)) (node (lf 13356277955) (lf 8412679181188222074958) (lf 13356277955) (lf 13356277955)) (node (lf 1908967) (lf 828750301896310798) (lf 1908967) (lf 1908967)) (lf 3227973))) (node (node (node (lf 1630343) (lf 94566925828124) (lf 1630343) (lf 1630343)) (node (lf 3154485291) (lf 1135024762163740700) (lf 3154485291) (lf 3154485291)) (node (lf 114912724033677) (lf 124809469149206) (lf 114912724033677) (lf 114912724033677)) (node (lf 15638077617) (lf 990893083426488346) (lf 15638077617) (lf 15638077617))) (node (node (lf 6420178585566483398790) (lf 95666572099630) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 797232803100295312) (lf 9298086849239174463532) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 12544308436063486623812) (lf 1022418282294476848) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 17249001657) (lf 990899682509619256) (lf 17249001657) (lf 17249001657))) (node (node (lf 5972893719) (lf 1144027563976278094) (lf 5972893719) (lf 5972893719)) (node (lf 8389091373) (lf 102260621656118) (lf 8389091373) (lf 8389091373)) (node (lf 16913244364) (lf 17181728988) (lf 16913244364) (lf 16913244364)) (lf 3326217)) (node (node (lf 8191210140627843072142) (lf 963864884028997660) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8412670170696942895236) (lf 9298194966416557129828) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 109412288176133264657432618) (lf 122060555796494) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3490133))) (node (node (node (lf 1384593) (lf 117656670355484) (lf 1384593) (lf 1384593)) (node (lf 97318390292645) (lf 9297933719155262193694) (lf 97318390292645) (lf 97318390292645)) (node (lf 12322920481182758551622) (lf 137999716450340) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 2023669) (lf 855785095008075832) (lf 2023669) (lf 2023669))) (node (node (lf 10805715085) (lf 1035926879402246196) (lf 10805715085) (lf 10805715085)) (node (lf 3557072917) (lf 963865983540707374) (lf 3557072917) (lf 3557072917)) (node (lf 9003002018649834406036) (lf 1022424879901212728) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1153056760108089528) (lf 990910678431367236) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 32437673631771) (lf 1144031962157006934) (lf 32437673631771) (lf 32437673631771)) (node (lf 8523341883) (lf 8486421110491804434490) (lf 8523341883) (lf 8523341883)) (node (lf 1876195) (lf 1153003977374351372) (lf 1876195) (lf 1876195)) (lf 3162391)) (node (node (lf 1351717) (lf 1026916379263352860) (lf 1351717) (lf 1351717)) (node (lf 8486430125394151096454) (lf 138003608600588) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1941613) (lf 7010591491709087449108) (lf 1941613) (lf 1941613)) (lf 3375457)))) (node (node (node (node (lf 1204357) (lf 3285391) (lf 1204357) (lf 1204357)) (node (lf 127005338427555) (lf 125351036895260) (lf 127005338427555) (lf 127005338427555)) (node (lf 14564270277) (lf 138003608616974) (lf 14564270277) (lf 14564270277)) (node (lf 7449927727) (lf 999889287296352278) (lf 7449927727) (lf 7449927727))) (node (node (lf 1155085) (lf 963857190602063902) (lf 1155085) (lf 1155085)) (node (lf 97318524510351) (lf 9298086841542593069086) (lf 97318524510351) (lf 97318524510351)) (node (lf 8781650092566125297806) (lf 17181728928) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7852564565) (lf 127558114082920) (lf 7852564565) (lf 7852564565))) (node (node (lf 7748434236364146507923) (lf 918836587491065914) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730989123407855638) (lf 1144009971320176686) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 122609976533143) (lf 124809469526084) (lf 122609976533143) (lf 122609976533143)) (lf 1720444884832141374)) (node (node (lf 34636696870927) (lf 1135033558861054054) (lf 34636696870927) (lf 34636696870927)) (node (lf 105015844126878) (lf 1135009369000984634) (lf 105015844126878) (lf 105015844126878)) (node (lf 131407143297191) (lf 6124985643284297842702) (lf 131407143297191) (lf 131407143297191)) (lf 3424565))) (node (node (node (lf 1155205) (lf 3359103) (lf 1155205) (lf 1155205)) (node (lf 7046897705) (lf 954876376337989660) (lf 7046897705) (lf 7046897705)) (node (lf 13893197963) (lf 1022401787874983958) (lf 13893197963) (lf 13893197963)) (node (lf 16040927409) (lf 882793498230161434) (lf 16040927409) (lf 16040927409))) (node (node (lf 43433863536651) (lf 94566926204972) (lf 43433863536651) (lf 43433863536651)) (node (lf 8781505959783715618958) (lf 810742497369554988) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6107603027) (lf 1022421580158320678) (lf 6107603027) (lf 6107603027)) (node (lf 8523800631) (lf 7305793449980110340134) (lf 8523800631) (lf 8523800631))) (node (node (lf 84023517438318590189256710) (lf 1026932874152804428) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1126004372998078618) (lf 9371900851529957670964) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 14564384921) (lf 1044959922079203408) (lf 14564384921) (lf 14564384921)) (lf 3195139)) (node (node (lf 122606218076311) (lf 86867861291036) (lf 122606218076311) (lf 122606218076311)) (node (lf 14161600707) (lf 1135020364117311566) (lf 14161600707) (lf 14161600707)) (node (lf 1908965) (lf 120957017636878) (lf 1908965) (lf 1908965)) (lf 3227975))) (node (node (node (lf 335889) (lf 98964972404764) (lf 335889) (lf 335889)) (node (lf 11611234467) (lf 138546787336220) (lf 11611234467) (lf 11611234467)) (node (lf 130306960629957) (lf 124805308432410) (lf 130306960629957) (lf 130306960629957)) (node (lf 1071986469257216176) (lf 140752253567002) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 7600842271574514024582) (lf 1144009971924451374) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 3691405347) (lf 9371909854331165917228) (lf 3691405347) (lf 3691405347)) (node (lf 121510330785941) (lf 1022425978875985968) (lf 121510330785941) (lf 121510330785941)) (node (lf 17248985321) (lf 140752253812792) (lf 17248985321) (lf 17248985321))) (node (node (lf 10268893333) (lf 1135023663256404052) (lf 10268893333) (lf 10268893333)) (node (lf 1024053) (lf 1144016568389681206) (lf 1024053) (lf 1024053)) (node (lf 140202699579551) (lf 17181925598) (lf 140202699579551) (lf 140202699579551)) (lf 3260685)) (node (node (lf 10805821592) (lf 1035922479140667420) (lf 10805821592) (lf 10805821592)) (node (lf 56630687899719) (lf 1022398488668962828) (lf 56630687899719) (lf 56630687899719)) (node (lf 1941707) (lf 738678309751390228) (lf 1941707) (lf 1941707)) (lf 3490135))) (node (node (node (lf 1646761) (lf 8926265372) (lf 1646761) (lf 1646761)) (node (lf 130304007577741) (lf 6862999530218191224862) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912858300615) (lf 124806919094328) (lf 114912858300615) (lf 114912858300615)) (node (lf 2007219) (lf 140749837697080) (lf 2007219) (lf 2007219))) (node (node (lf 14027071633) (lf 102263507337270) (lf 14027071633) (lf 14027071633)) (node (lf 99517816152213) (lf 1135002771930923054) (lf 99517816152213) (lf 99517816152213)) (node (lf 1761367) (lf 138003608961080) (lf 1761367) (lf 1761367)) (node (lf 1040507) (lf 122060556255302) (lf 1040507) (lf 1040507))) (node (node (lf 85231410240267290920763402) (lf 125353386082394) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4228243487) (lf 927843783860142138) (lf 4228243487) (lf 4228243487)) (node (lf 1876069) (lf 936836692819181580) (lf 1876069) (lf 1876069)) (lf 3277083)) (node (node (lf 88255274378863047984037892) (lf 98959670804508) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1646665) (lf 1022398488803180558) (lf 1646665) (lf 1646665)) (node (lf 8389501005) (lf 999917874464882708) (lf 8389501005) (lf 8389501005)) (lf 3490145)))) (node (node (node (node (lf 1204359) (lf 3424627) (lf 1204359) (lf 1204359)) (node (lf 1035923583082487942) (lf 927843783054671900) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 15638143177) (lf 1022407285298987028) (lf 15638143177) (lf 15638143177)) (node (lf 1958119) (lf 990896381692985366) (lf 1958119) (lf 1958119))) (node (node (lf 81000833945388945089052676) (lf 1134993976442454046) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 131404458762415) (lf 1144001175227154462) (lf 131404458762415) (lf 131404458762415)) (node (lf 53331750412365) (lf 1022424878559035428) (lf 53331750412365) (lf 53331750412365)) (node (lf 2007269) (lf 7305658340891777351716) (lf 2007269) (lf 2007269))) (node (node (lf 83418980732527781374738436) (lf 102263507599418) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12416622761) (lf 954862082686631988) (lf 12416622761) (lf 12416622761)) (node (lf 8191327264458147414166) (lf 1022431477910601798) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 141304358953151)) (node (node (lf 88521357615255) (lf 1144052852743716988) (lf 88521357615255) (lf 88521357615255)) (node (lf 139650795946142) (lf 1144016568389992506) (lf 139650795946142) (lf 139650795946142)) (node (lf 9076843046387410583718) (lf 990874390923231246) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3522871))) (node (node (node (lf 1105927) (lf 3473791) (lf 1105927) (lf 1105927)) (node (lf 15637749927) (lf 1035941170838618140) (lf 15637749927) (lf 15637749927)) (node (lf 12249124497688531386436) (lf 1022408384944848918) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 17248919785) (lf 122056529362970) (lf 17248919785) (lf 17248919785))) (node (node (lf 81605370723237347941498886) (lf 1135001673023848492) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 11215841098488869093392) (lf 1135001672419295276) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14430150867) (lf 1022431475763118118) (lf 14430150867) (lf 14430150867)) (node (lf 2089207) (lf 990896383437815856) (lf 2089207) (lf 2089207))) (node (node (lf 711652314142883974) (lf 1144026464464650316) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 483381) (lf 1135006070466150452) (lf 483381) (lf 483381)) (node (lf 1558312547387064394) (lf 138003609223256) (lf 1558312547387064394) (lf 1558312547387064394)) (lf 3514795)) (node (node (lf 105014031999119) (lf 1144001175226662940) (lf 105014031999119) (lf 105014031999119)) (node (lf 97926090784102505085681668) (lf 9372081013107238862932) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 909421) (lf 999890386271125518) (lf 909421) (lf 909421)) (lf 3457357))) (node (node (node (lf 1253511) (lf 9060139036) (lf 1253511) (lf 1253511)) (node (lf 12550791339) (lf 139646433230876) (lf 12550791339) (lf 12550791339)) (node (lf 8707854109071898132676) (lf 1022425977399590938) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 974965) (lf 855775199403425830) (lf 974965) (lf 974965))) (node (node (lf 5435957263) (lf 837768495797583924) (lf 5435957263) (lf 5435957263)) (node (lf 12148170899) (lf 9298185928430976794668) (lf 12148170899) (lf 12148170899)) (node (lf 121510599237781) (lf 138003474677808) (lf 121510599237781) (lf 121510599237781)) (node (lf 17248887001) (lf 1153029269497610302) (lf 17248887001) (lf 17248887001))) (node (node (lf 10805780629) (lf 117656670388310) (lf 10805780629) (lf 10805780629)) (node (lf 3557138461) (lf 117654187327542) (lf 3557138461) (lf 3557138461)) (node (lf 139652943757470) (lf 6124958620587021942796) (lf 139652943757470) (lf 139652943757470)) (lf 3244303)) (node (node (lf 2617548835) (lf 95661135872028) (lf 2617548835) (lf 2617548835)) (node (lf 98531217821732469624815622) (lf 1022413881831981068) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1958091) (lf 120957017686036) (lf 1958091) (lf 1958091)) (lf 3342681))) (node (node (node (lf 1812045835) (lf 138546786828293) (lf 1812045835) (lf 1812045835)) (node (lf 8707655931444491223180) (lf 1026907583170396190) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912858267791) (lf 138001863934020) (lf 114912858267791) (lf 114912858267791)) (node (lf 2023603) (lf 122058542678078) (lf 2023603) (lf 2023603))) (node (node (lf 1543675923) (lf 113258757996598) (lf 1543675923) (lf 1543675923)) (node (lf 828761849185206420) (lf 7822257252446690033710) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 122610110882003) (lf 1022424880303865918) (lf 122610110882003) (lf 122610110882003)) (node (lf 2089211) (lf 122060556402776) (lf 2089211) (lf 2089211))) (node (node (lf 86871821664394) (lf 139647037456474) (lf 86871821664394) (lf 86871821664394)) (node (lf 34638576148511) (lf 8412670162993851039802) (lf 34638576148511) (lf 34638576148511)) (node (lf 107598678076771388835266596) (lf 6494001588452941152268) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3195173)) (node (node (lf 99517413531813) (lf 954862082686615580) (lf 99517413531813) (lf 99517413531813)) (node (lf 7047028807) (lf 137999447867406) (lf 7047028807) (lf 7047028807)) (node (lf 2072813) (lf 738678309885607958) (lf 2072813) (lf 2072813)) (lf 3408231))))) (node (node (node (node (node (lf 286731) (lf 3211625) (lf 286731) (lf 286731)) (node (lf 8412526040113757855876) (lf 1035926877187244060) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 7047094345) (lf 1130507969604599822) (lf 7047094345) (lf 7047094345)) (node (lf 15906676909) (lf 891800697216483350) (lf 15906676909) (lf 15906676909))) (node (node (lf 13624254603) (lf 139647037456412) (lf 13624254603) (lf 13624254603)) (node (lf 34637904994343) (lf 837756398149779486) (lf 34637904994343) (lf 34637904994343)) (node (lf 122609439694991) (lf 138003206111320) (lf 122609439694991) (lf 122609439694991)) (node (lf 1859763) (lf 140750777221190) (lf 1859763) (lf 1859763))) (node (node (lf 12013707411) (lf 125353251864630) (lf 12013707411) (lf 12013707411)) (node (lf 1098979476296204436) (lf 8486340039101441851438) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 135804250415303) (lf 138003609010238) (lf 135804250415303) (lf 135804250415303)) (lf 9445872513900345131228)) (node (node (lf 15944730714125) (lf 139646433230855) (lf 15944730714125) (lf 15944730714125)) (node (lf 69823216672815) (lf 963872581281824826) (lf 69823216672815) (lf 69823216672815)) (node (lf 1892455) (lf 990893082486964236) (lf 1892455) (lf 1892455)) (lf 3227943))) (node (node (node (lf 1597587) (lf 3219847) (lf 1597587) (lf 1597587)) (node (lf 3825541159) (lf 1026922976333217820) (lf 3825541159) (lf 3825541159)) (node (lf 6107553867) (lf 1130511268542185492) (lf 6107553867) (lf 6107553867)) (node (lf 16040911055) (lf 999913476552523798) (lf 16040911055) (lf 16040911055))) (node (node (lf 918813498284261508) (lf 837764097616855084) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 105015105872015) (lf 783720896786710572) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027448521) (lf 124809335046180) (lf 14027448521) (lf 14027448521)) (node (lf 16980549813) (lf 1153025969217847332) (lf 16980549813) (lf 16980549813))) (node (node (lf 810731505810817156) (lf 1135009369605242938) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 3959840795) (lf 837768493180338228) (lf 3959840795) (lf 3959840795)) (node (lf 1777753) (lf 1044959921408114758) (lf 1777753) (lf 1777753)) (lf 9445881521099734106302)) (node (node (lf 105014166282391) (lf 86865042718748) (lf 105014166282391) (lf 105014166282391)) (node (lf 175926021652528) (lf 9372080998813587701818) (lf 175926021652528) (lf 175926021652528)) (node (lf 1621353596925313064) (lf 7010456380421731205134) (lf 1621353596925313064) (lf 1621353596925313064)) (lf 3522881))) (node (node (node (lf 1171591) (lf 139646903238663) (lf 1171591) (lf 1171591)) (node (lf 15637815465) (lf 1135023662652096540) (lf 15637815465) (lf 15637815465)) (node (lf 112713566560397) (lf 1022425977131155478) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906513073) (lf 7010555466210603302938) (lf 15906513073) (lf 15906513073))) (node (node (lf 113811198713999) (lf 95666571755566) (lf 113811198713999) (lf 113811198713999)) (node (lf 11879702673) (lf 8412553061706957799468) (lf 11879702673) (lf 11879702673)) (node (lf 963886882651390098) (lf 1044959919260631078) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 16577781975) (lf 140752387964976) (lf 16577781975) (lf 16577781975))) (node (node (lf 1253401) (lf 1026933973798649934) (lf 1253401) (lf 1253401)) (node (lf 3959857181) (lf 9372080995515052818484) (lf 3959857181) (lf 3959857181)) (node (lf 138553297895628) (lf 127558584336488) (lf 138553297895628) (lf 138553297895628)) (lf 3227913)) (node (node (lf 8191075032088930599054) (lf 918828887084204060) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 125907840344261) (lf 138546787385434) (lf 125907840344261) (lf 125907840344261)) (node (lf 909355) (lf 990896381156114446) (lf 909355) (lf 909355)) (lf 3244369))) (node (node (node (lf 1384581) (lf 113258757996572) (lf 1384581) (lf 1384581)) (node (lf 3288703013) (lf 1144052852273938460) (lf 3288703013) (lf 3288703013)) (node (lf 8707854109071898083468) (lf 124809469181978) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 811091) (lf 120958091526192) (lf 811091) (lf 811091))) (node (node (lf 10805715087) (lf 1026919680013271092) (lf 10805715087) (lf 10805715087)) (node (lf 3825639461) (lf 9371756733043346669614) (lf 3825639461) (lf 3825639461)) (node (lf 134704470204565) (lf 140754334122032) (lf 134704470204565) (lf 134704470204565)) (node (lf 1153056760913526968) (lf 140752253861950) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 14564139161) (lf 1135024762768031830) (lf 14564139161) (lf 14564139161)) (node (lf 4228341815) (lf 1144039658134208566) (lf 4228341815) (lf 4228341815)) (node (lf 23623114832) (lf 1153002877862707212) (lf 23623114832) (lf 23623114832)) (lf 3195157)) (node (node (lf 12013854883) (lf 963865983540641820) (lf 12013854883) (lf 12013854883)) (node (lf 127008023044291) (lf 1022435872064864268) (lf 127008023044291) (lf 127008023044291)) (node (lf 2056363) (lf 7010510426915794632724) (lf 2056363) (lf 2056363)) (lf 3490139)))) (node (node (node (node (lf 548899) (lf 3441003) (lf 548899) (lf 548899)) (node (lf 88859811084653856798556166) (lf 117653515976732) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14564270279) (lf 124809334865934) (lf 14564270279) (lf 14564270279)) (node (lf 1957999) (lf 122056529330198) (lf 1957999) (lf 1957999))) (node (node (lf 11476885643) (lf 837756401035460638) (lf 11476885643) (lf 11476885643)) (node (lf 91277957943850287122169894) (lf 9371783745845017919518) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8781650092566125297862) (lf 16846143648) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8389566565) (lf 122060287508568) (lf 8389566565) (lf 8389566565))) (node (node (lf 14161207443) (lf 138547525812278) (lf 14161207443) (lf 14161207443)) (node (lf 30239992635415) (lf 9371900848231422787630) (lf 30239992635415) (lf 30239992635415)) (node (lf 122609976631447) (lf 1022431477776384068) (lf 122609976631447) (lf 122609976631447)) (lf 2089087)) (node (node (lf 1302559) (lf 1135032459483644004) (lf 1302559) (lf 1302559)) (node (lf 140200551866543) (lf 102261024571450) (lf 140200551866543) (lf 140200551866543)) (node (lf 108203214782563297027211302) (lf 122060555780108) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3457327))) (node (node (node (lf 172037) (lf 3441021) (lf 172037) (lf 172037)) (node (lf 7046766629) (lf 112156629106716) (lf 7046766629) (lf 7046766629)) (node (lf 13758980291) (lf 124809469132820) (lf 13758980291) (lf 13758980291)) (node (lf 16040714415) (lf 1044957169407819798) (lf 16040714415) (lf 16040714415))) (node (node (lf 1171471) (lf 927836090164428844) (lf 1171471) (lf 1171471)) (node (lf 8781505959783715651750) (lf 810742494550982700) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 941365585509941392) (lf 140754334023716) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2023543) (lf 990896382766727206) (lf 2023543) (lf 2023543))) (node (node (lf 1237015) (lf 963882479369502796) (lf 1237015) (lf 1237015)) (node (lf 105015911211163) (lf 9371783757939645825076) (lf 105015911211163) (lf 105015911211163)) (node (lf 119311441764553) (lf 124809335406672) (lf 119311441764553) (lf 119311441764553)) (lf 17249067261)) (node (node (lf 122608365609119) (lf 954849988058529820) (lf 122608365609119) (lf 122608365609119)) (node (lf 13624713411) (lf 8486466157483194499150) (lf 13624713411) (lf 13624713411)) (node (lf 15638257865) (lf 855771899660582926) (lf 15638257865) (lf 15638257865)) (lf 3293509))) (node (node (node (lf 139271) (lf 95666437472284) (lf 139271) (lf 139271)) (node (lf 3959791659) (lf 1144031961552699420) (lf 3959791659) (lf 3959791659)) (node (lf 130306960662733) (lf 138003608682518) (lf 130306960662733) (lf 130306960662733)) (node (lf 17248690353) (lf 990896381961420826) (lf 17248690353) (lf 17248690353))) (node (node (lf 7600770206283894702214) (lf 1135002772535476270) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1466419) (lf 9371900847131911159852) (lf 1466419) (lf 1466419)) (node (lf 12544308436063486623764) (lf 1022421580829409328) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16577798361) (lf 1153029269094957112) (lf 16577798361) (lf 16577798361))) (node (node (lf 3825410069) (lf 1144027563506122759) (lf 3825410069) (lf 3825410069)) (node (lf 8389091357) (lf 1026922976333217846) (lf 8389091357) (lf 8389091357)) (node (lf 138553297895628) (lf 17181925596) (lf 138553297895628) (lf 138553297895628)) (lf 3178765)) (node (node (lf 8191210140077751713934) (lf 94564040146972) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8412670172895966150788) (lf 9372081021903331885156) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1958125) (lf 140752253468686) (lf 1958125) (lf 1958125)) (lf 3408215))) (node (node (node (lf 1646737) (lf 117656804573212) (lf 1646737) (lf 1646737)) (node (lf 97318390292621) (lf 6862972508620426952734) (lf 97318390292621) (lf 97318390292621)) (node (lf 12322785372643846045710) (lf 124805711134758) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 2056437) (lf 972878685319921720) (lf 2056437) (lf 2056437))) (node (node (lf 11879456909) (lf 1135006071070359604) (lf 11879456909) (lf 11879456909)) (node (lf 93091568007182266614972436) (lf 95663551856686) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 9002984002601856041108) (lf 1022431476971077688) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1153055660596461752) (lf 7969930297422576746566) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 50029859676187) (lf 8926265434) (lf 50029859676187) (lf 50029859676187)) (node (lf 4228309039) (lf 9298077849736501100602) (lf 4228309039) (lf 4228309039)) (node (lf 1892579) (lf 720660612170072076) (lf 1892579) (lf 1892579)) (lf 3211543)) (node (node (lf 55528357437477) (lf 1035923578652311580) (lf 55528357437477) (lf 55528357437477)) (node (lf 8486466154191170060422) (lf 1044959917515800588) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8389501029) (lf 990893083023835156) (lf 8389501029) (lf 8389501029)) (lf 3408225)))) (node (node (node (node (lf 1335429) (lf 3482023) (lf 1335429) (lf 1335429)) (node (lf 783718705347707014) (lf 138546787041308) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 15638012101) (lf 140752723230734) (lf 15638012101) (lf 15638012101)) (node (lf 8523735119) (lf 990883187553255446) (lf 8523735119) (lf 8523735119))) (node (node (lf 42333143965709) (lf 86870344810526) (lf 42333143965709) (lf 42333143965709)) (node (lf 105015240155303) (lf 9298113863140357341214) (lf 105015240155303) (lf 105015240155303)) (node (lf 8781650092566125265038) (lf 17181925536) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7852564533) (lf 17181671584) (lf 7852564533) (lf 7852564533))) (node (node (lf 1220629) (lf 927843783054671879) (lf 1220629) (lf 1220629)) (node (lf 93696104730988573316399126) (lf 1144009971320225838) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 135804653068439) (lf 1044959921273897028) (lf 135804653068439) (lf 135804653068439)) (lf 1720444884832075838)) (node (node (lf 34636696838159) (lf 1135033558995271782) (lf 34636696838159) (lf 34636696838159)) (node (lf 139650796044462) (lf 1144016568389943354) (lf 139650796044462) (lf 139650796044462)) (node (lf 135805189808295) (lf 6493920524759159963662) (lf 135805189808295) (lf 135805189808295)) (lf 3408183))) (node (node (node (lf 1220741) (lf 3383707) (lf 1220741) (lf 1220741)) (node (lf 11342766245) (lf 963883575726948380) (lf 11342766245) (lf 11342766245)) (node (lf 927853687049044106) (lf 124805308399638) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 17248936145) (lf 891800697484918810) (lf 17248936145) (lf 17248936145))) (node (node (lf 43433863667727) (lf 1026915281966759980) (lf 43433863667727) (lf 43433863667727)) (node (lf 8781505959233624260750) (lf 8412526040109193527340) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6107619411) (lf 1130507971215212582) (lf 6107619411) (lf 6107619411)) (node (lf 7986798679) (lf 1153029267886997542) (lf 7986798679) (lf 7986798679))) (node (node (lf 118207768879251) (lf 1026932871938015239) (lf 118207768879251) (lf 118207768879251)) (node (lf 1126004372998013082) (lf 963869282344288308) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 14564368585) (lf 140754334384208) (lf 14564368585) (lf 14564368585)) (lf 3260675)) (node (node (lf 105014032031887) (lf 1026907583170199580) (lf 105014032031887) (lf 105014032031887)) (node (lf 8338874188302428700867) (lf 1135023662652194900) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15638241481) (lf 122056529264654) (lf 15638241481) (lf 15638241481)) (lf 3260743))) (node (node (node (lf 79791760605869320014184452) (lf 98959536390151) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12550774955) (lf 139646433181724) (lf 12550774955) (lf 12550774955)) (node (lf 121509793800333) (lf 1022413882771505178) (lf 121509793800333) (lf 121509793800333)) (node (lf 1153052362329948336) (lf 747687708834709540) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 1187857) (lf 98964972421172) (lf 1187857) (lf 1187857)) (node (lf 3691405331) (lf 1135001672419590188) (lf 3691405331) (lf 3691405331)) (node (lf 117112149942421) (lf 1022431476434206768) (lf 117112149942421) (lf 117112149942421)) (node (lf 17248985305) (lf 140752388030520) (lf 17248985305) (lf 17248985305))) (node (node (lf 10805780631) (lf 1135023663390621780) (lf 10805780631) (lf 10805780631)) (node (lf 368669) (lf 113256140750902) (lf 368669) (lf 368669)) (node (lf 140202699514015) (lf 140753059471464) (lf 140202699514015) (lf 140202699514015)) (lf 3326221)) (node (node (lf 10805821584) (lf 1135001672419213340) (lf 10805821584) (lf 10805821584)) (node (lf 56630687948871) (lf 1022401787203895308) (lf 56630687948871) (lf 56630687948871)) (node (lf 1941675) (lf 855771900063236116) (lf 1941675) (lf 1941675)) (lf 3227993))) (node (node (node (lf 7379454317793767374980) (lf 9060483100) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 130303739076749) (lf 9297969747952281223198) (lf 130303739076749) (lf 130303739076749)) (node (lf 122609573945547) (lf 124807321747518) (lf 122609573945547) (lf 122609573945547)) (node (lf 2056439) (lf 891817190561988670) (lf 2056439) (lf 2056439))) (node (node (lf 14027202705) (lf 112159112134710) (lf 14027202705) (lf 14027202705)) (node (lf 101716973625493) (lf 1144009971319881774) (lf 101716973625493) (lf 101716973625493)) (node (lf 48934106488855) (lf 1044959920468590648) (lf 48934106488855) (lf 48934106488855)) (node (lf 1007707) (lf 140752253927494) (lf 1007707) (lf 1007707))) (node (node (lf 102815008776339) (lf 138547391594586) (lf 102815008776339) (lf 102815008776339)) (node (lf 8523341871) (lf 927843784262795322) (lf 8523341871) (lf 8523341871)) (node (lf 57731139018789) (lf 120957017620492) (lf 57731139018789) (lf 57731139018789)) (lf 3408159)) (node (node (lf 88255274414891845003001860) (lf 837768490630152220) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4899528773) (lf 1022399588314824718) (lf 4899528773) (lf 4899528773)) (node (lf 8389500973) (lf 122060555845652) (lf 8389500973) (lf 8389500973)) (lf 3514795)))) (node (node (node (node (lf 1204363) (lf 3506547) (lf 1204363) (lf 1204363)) (node (lf 1035923583015338118) (lf 954865381221548060) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8560262142083443769540) (lf 1022413882368851988) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 2089199) (lf 999903580947726358) (lf 2089199) (lf 2089199))) (node (node (lf 81000834017446539126980612) (lf 1134993976576671774) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 131403519221903) (lf 1134993975838244894) (lf 131403519221903) (lf 131403519221903)) (node (lf 12396576851988690042896) (lf 1130511269615927332) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2007253) (lf 1153012775078117412) (lf 2007253) (lf 2007253))) (node (node (lf 83418980840614172431630340) (lf 1026922978548154426) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12416622745) (lf 1135006070465806388) (lf 12416622745) (lf 12416622745)) (node (lf 9076798002144061571222) (lf 1022435875957178438) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 141304358756543)) (node (node (lf 88521357615247) (lf 1144052852877934716) (lf 88521357615247) (lf 88521357615247)) (node (lf 516153) (lf 8486529196882861523002) (lf 516153) (lf 516153)) (node (lf 9076870067985174806694) (lf 999881590177972238) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3391803))) (node (node (node (lf 122887) (lf 3506559) (lf 122887) (lf 122887)) (node (lf 11879653541) (lf 1135020364117164060) (lf 11879653541) (lf 11879653541)) (node (lf 12249124497688531386380) (lf 1022413882503069718) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 15906709713) (lf 1044923084815794202) (lf 15906709713) (lf 15906709713))) (node (node (lf 81605370723245044590043142) (lf 1135001673158066220) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 97318524526761) (lf 1144008871808253996) (lf 97318524526761) (lf 97318524526761)) (node (lf 14295916739) (lf 1022435873809694758) (lf 14295916739) (lf 14295916739)) (node (lf 2023655) (lf 999903582692556848) (lf 2023655) (lf 2023655))) (node (node (lf 7895918115861830975622) (lf 963883579015348302) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 483373) (lf 9298185932829023305780) (lf 483373) (lf 483373)) (node (lf 1558312547387064346) (lf 1044959922616074328) (lf 1558312547387064346) (lf 1558312547387064346)) (lf 3547567)) (node (node (lf 122606218043535) (lf 783720896249823260) (lf 122606218043535) (lf 122606218043535)) (node (lf 97926681079912863791333380) (lf 1135024762163773526) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 893027) (lf 1153012773601722382) (lf 893027) (lf 893027)) (lf 3408207))) (node (node (node (lf 1384583) (lf 102263507337244) (lf 1384583) (lf 1384583)) (node (lf 11745452171) (lf 1135032458745249820) (lf 11745452171) (lf 11745452171)) (node (lf 8117504253868195217548) (lf 1022431474957811738) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 958547) (lf 120957420437542) (lf 958547) (lf 958547))) (node (node (lf 3288473613) (lf 918833288956182580) (lf 3288473613) (lf 3288473613)) (node (lf 12550824099) (lf 9298194935630231552044) (lf 12550824099) (lf 12550824099)) (node (lf 119311307415701) (lf 124809469362224) (lf 119311307415701) (lf 119311307415701)) (node (lf 17248886969) (lf 999907981678657598) (lf 17248886969) (lf 17248886969))) (node (node (lf 12416393365) (lf 117656670437462) (lf 12416393365) (lf 12416393365)) (node (lf 8389042221) (lf 1135024762163740726) (lf 8389042221) (lf 8389042221)) (node (lf 139652943691934) (lf 6493893502061884063756) (lf 139652943691934) (lf 139652943691934)) (lf 3260687)) (node (node (lf 11208532131) (lf 837765192095219740) (lf 11208532131) (lf 11208532131)) (node (lf 98531217821735768226848774) (lf 1022424876948422668) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1958059) (lf 122056529313812) (lf 1958059) (lf 1958059)) (lf 3359067))) (node (node (node (lf 1812062219) (lf 138547391594524) (lf 1812062219) (lf 1812062219)) (node (lf 1062946280693907596) (lf 1134993975837900830) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 122609573945487) (lf 124807858618438) (lf 122609573945487) (lf 122609573945487)) (node (lf 2056419) (lf 1044939577892864062) (lf 2056419) (lf 2056419))) (node (node (lf 1812111379) (lf 116557158711350) (lf 1812111379) (lf 1812111379)) (node (lf 1098979476296319140) (lf 7896044228741662457902) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 119311441748167) (lf 1022425979815510078) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056379) (lf 127558248792168) (lf 2056379) (lf 2056379))) (node (node (lf 102265185853586) (lf 126452897726560) (lf 102265185853586) (lf 102265185853586)) (node (lf 69823216705591) (lf 8486457139288823463994) (lf 69823216705591) (lf 69823216705591)) (node (lf 9003074085041039229124) (lf 7010510422517748121612) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3227941)) (node (node (lf 125906229502117) (lf 963869282075574300) (lf 125906229502117) (lf 125906229502117)) (node (lf 5436416069) (lf 1022408384407977998) (lf 5436416069) (lf 5436416069)) (node (lf 1941709) (lf 747685509140365334) (lf 1941709) (lf 1941709)) (lf 3424615))))) (node (node (node (node (node (lf 548875) (lf 3228009) (lf 548875) (lf 548875)) (node (lf 1368103) (lf 1135006070465789980) (lf 1368103) (lf 1368103)) (node (lf 7047159881) (lf 1022424877082640398) (lf 7047159881) (lf 7047159881)) (node (lf 16980484301) (lf 936836693490270230) (lf 16980484301) (lf 16980484301))) (node (node (lf 10403045515) (lf 774706006252159006) (lf 10403045515) (lf 10403045515)) (node (lf 26941189316623) (lf 8412553054010376405022) (lf 26941189316623) (lf 26941189316623)) (node (lf 122609439662223) (lf 15235514528) (lf 122609439662223) (lf 122609439662223)) (node (lf 1728691) (lf 120960239009872) (lf 1728691) (lf 1728691))) (node (node (lf 14161191059) (lf 126452763508790) (lf 14161191059) (lf 14161191059)) (node (lf 34638441930791) (lf 9297996778346138517550) (lf 34638441930791) (lf 34638441930791)) (node (lf 119311441649815) (lf 1044959920871243838) (lf 119311441649815) (lf 119311441649815)) (lf 1153060609606975724)) (node (node (lf 1946378261) (lf 1035953267547095140) (lf 1946378261) (lf 1946378261)) (node (lf 69823216672799) (lf 8412679170193105797178) (lf 69823216672799) (lf 69823216672799)) (node (lf 57731273252903) (lf 990896381021896716) (lf 57731273252903) (lf 57731273252903)) (lf 3260711))) (node (node (node (lf 1597603) (lf 3375485) (lf 1597603) (lf 1597603)) (node (lf 7046766631) (lf 1035930175722176540) (lf 7046766631) (lf 7046766631)) (node (lf 6107521091) (lf 1022425976996937748) (lf 6107521091) (lf 6107521091)) (node (lf 16040911023) (lf 1153035863883120662) (lf 16040911023) (lf 16040911023))) (node (node (lf 7527046280383705464964) (lf 837764097751072812) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 131403384938639) (lf 6862972516317008347180) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027448465) (lf 124809469263908) (lf 14027448465) (lf 14027448465)) (node (lf 16443547861) (lf 990899681167441956) (lf 16443547861) (lf 16443547861))) (node (node (lf 954846693886673028) (lf 1135009369739460666) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 94905178124557991190806554) (lf 8412553066105004310580) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 53332287348821) (lf 140752723689542) (lf 53332287348821) (lf 53332287348821)) (lf 9445881521099197104318)) (node (node (lf 122606352326807) (lf 837756396002066460) (lf 122606352326807) (lf 122606352326807)) (node (lf 1597507) (lf 9371900864724097204300) (lf 1597507) (lf 1597507)) (node (lf 15638257893) (lf 747685508603494414) (lf 15638257893) (lf 15638257893)) (lf 3547567))) (node (node (node (lf 1237127) (lf 86870344319004) (lf 1237127) (lf 1237127)) (node (lf 15637881001) (lf 1144030862041055260) (lf 15637881001) (lf 15637881001)) (node (lf 121509793849485) (lf 1022431474689376278) (lf 121509793849485) (lf 121509793849485)) (node (lf 17248886993) (lf 990888685379911706) (lf 17248886993) (lf 17248886993))) (node (node (lf 113810124955787) (lf 837765197128482862) (lf 113810124955787) (lf 113810124955787)) (node (lf 11879686313) (lf 8486340038001930223660) (lf 11879686313) (lf 11879686313)) (node (lf 1744981) (lf 140752723427366) (lf 1744981) (lf 1744981)) (node (lf 17249001705) (lf 990896383974686776) (lf 17249001705) (lf 17249001705))) (node (node (lf 1677910037) (lf 1135020364721520718) (lf 1677910037) (lf 1677910037)) (node (lf 8389091381) (lf 954865381221548086) (lf 8389091381) (lf 8389091381)) (node (lf 14832795852) (lf 138004280344680) (lf 14832795852) (lf 14832795852)) (lf 3260681)) (node (node (lf 8191210140627843104918) (lf 927836086473162780) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 125908377247941) (lf 1144052852273938522) (lf 125908377247941) (lf 125908377247941)) (node (lf 811083) (lf 999903580410855438) (lf 811083) (lf 811083)) (lf 3260753))) (node (node (node (lf 1646725) (lf 116557158711324) (lf 1646725) (lf 1646725)) (node (lf 26941055082509) (lf 6641602572536254922782) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695823) (lf 1044959918455324698) (lf 1695823) (lf 1695823)) (node (lf 679987) (lf 122057603153968) (lf 679987) (lf 679987))) (node (node (lf 11879456911) (lf 1026919680147488820) (lf 11879456911) (lf 11879456911)) (node (lf 3825639445) (lf 837765192095285294) (lf 3825639445) (lf 3825639445)) (node (lf 9003002018649834406084) (lf 1022421581366280248) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1153056760913395896) (lf 140752388079678) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 7969822190145161576596) (lf 1135024762902249558) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 4228341807) (lf 1135033558256894006) (lf 4228341807) (lf 4228341807)) (node (lf 827491) (lf 7010438364923710062604) (lf 827491) (lf 827491)) (lf 3227925)) (node (node (lf 12013887651) (lf 95663551791132) (lf 12013887651) (lf 12013887651)) (node (lf 127008023109831) (lf 124809334849548) (lf 127008023109831) (lf 127008023109831)) (node (lf 1663147) (lf 7010555462912068419604) (lf 1663147) (lf 1663147)) (lf 3539291)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457387) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811120682653817520134) (lf 6040240156) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15638012103) (lf 138003474399246) (lf 15638012103) (lf 15638012103)) (node (lf 8523735143) (lf 1044923084547358742) (lf 8523735143) (lf 8523735143))) (node (node (lf 13624369291) (lf 918821194328277022) (lf 13624369291) (lf 13624369291)) (node (lf 97318524510375) (lf 9298077834343338311710) (lf 97318524510375) (lf 97318524510375)) (node (lf 8191291231262545068174) (lf 127558583844968) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8389566549) (lf 140751985180760) (lf 8389566549) (lf 8389566549))) (node (node (lf 12013756563) (lf 139646903238710) (lf 12013756563) (lf 12013756563)) (node (lf 34638307581975) (lf 9298122879135705120814) (lf 34638307581975) (lf 34638307581975)) (node (lf 118211661586583) (lf 1022435875822960708) (lf 118211661586583) (lf 118211661586583)) (lf 1720444884832141422)) (node (node (lf 17044242358287) (lf 1144039658604183652) (lf 17044242358287) (lf 17044242358287)) (node (lf 140200551866527) (lf 1026922976333479994) (lf 140200551866527) (lf 140200551866527)) (node (lf 135805324288167) (lf 140752253452300) (lf 135805324288167) (lf 135805324288167)) (lf 3522863))) (node (node (node (lf 303109) (lf 3473789) (lf 303109) (lf 303109)) (node (lf 3825606697) (lf 1135019264605519900) (lf 3825606697) (lf 3825606697)) (node (lf 13758980235) (lf 138003608666132) (lf 13758980235) (lf 13758980235)) (node (lf 17248936169) (lf 747685509408800794) (lf 17248936169) (lf 17248936169))) (node (node (lf 25840603766799) (lf 954857687928700972) (lf 25840603766799) (lf 25840603766799)) (node (lf 8781442908838841073806) (lf 6862999537914772619308) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1728595) (lf 1022413883576811558) (lf 1728595) (lf 1728595)) (node (lf 8523800679) (lf 999903582021468198) (lf 8523800679) (lf 8523800679))) (node (node (lf 47832447049751) (lf 112159112249420) (lf 47832447049751) (lf 47832447049751)) (node (lf 102816351084699) (lf 9298077846437966217268) (lf 102816351084699) (lf 102816351084699)) (node (lf 14564384981) (lf 124809469624400) (lf 14564384981) (lf 14564384981)) (lf 2105599)) (node (node (lf 87421577519247) (lf 963857187447488540) (lf 87421577519247) (lf 87421577519247)) (node (lf 14161584323) (lf 9298122896727891165262) (lf 14161584323) (lf 14161584323)) (node (lf 15638257865) (lf 891800696679612430) (lf 15638257865) (lf 15638257865)) (lf 3342661))) (node (node (node (lf 139269) (lf 95666571690012) (lf 139269) (lf 139269)) (node (lf 3959808043) (lf 6443188252) (lf 3959808043) (lf 3959808043)) (node (lf 121510062301325) (lf 1044959918186889238) (lf 121510062301325) (lf 121510062301325)) (node (lf 1153052362330144976) (lf 999903581216161818) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 7600842263877932630150) (lf 1135002772669693998) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 3691421747) (lf 8412679162496524402732) (lf 3691421747) (lf 3691421747)) (node (lf 119311307530389) (lf 1130507971886301232) (lf 119311307530389) (lf 119311307530389)) (node (lf 16577798329) (lf 990910677626060856) (lf 16577798329) (lf 16577798329))) (node (node (lf 5972893717) (lf 1144027564110495822) (lf 5972893717) (lf 5972893717)) (node (lf 434221) (lf 1035930175722176566) (lf 434221) (lf 434221)) (node (lf 140202699579599) (lf 138004280361064) (lf 140202699579599) (lf 140202699579599)) (lf 3195149)) (node (node (lf 88521290481808) (lf 94564442800156) (lf 88521290481808) (lf 88521290481808)) (node (lf 1630279) (lf 9372081023002843512934) (lf 1630279) (lf 1630279)) (node (lf 1941731) (lf 720658413683654676) (lf 1941731) (lf 1941731)) (lf 3424599))) (node (node (node (lf 1384601) (lf 8926216220) (lf 1384601) (lf 1384601)) (node (lf 95119232770189) (lf 7895990176750040891422) (lf 95119232770189) (lf 95119232770189)) (node (lf 12322920481182758551566) (lf 137999850668070) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 2007267) (lf 120958628397112) (lf 2007267) (lf 2007267))) (node (node (lf 14026940557) (lf 1135006071204577332) (lf 14026940557) (lf 14026940557)) (node (lf 101716973740197) (lf 95663954509870) (lf 101716973740197) (lf 101716973740197)) (node (lf 9003002017000365523092) (lf 124809335210040) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056315) (lf 990906280519008326) (lf 2056315) (lf 2056315))) (node (node (lf 50031738724379) (lf 9060483162) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228309023) (lf 7822347331036307374138) (lf 4228309023) (lf 4228309023)) (node (lf 1859779) (lf 855771899526365196) (lf 1859779) (lf 1859779)) (lf 3227927)) (node (node (lf 55528894341157) (lf 1135002771930857500) (lf 55528894341157) (lf 55528894341157)) (node (lf 8486466157489772093574) (lf 140752723214348) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 7315693645) (lf 990896381558767636) (lf 7315693645) (lf 7315693645)) (lf 3440993)))) (node (node (node (node (lf 1597573) (lf 3359091) (lf 1597573) (lf 1597573)) (node (lf 8486285992611741450374) (lf 139646432886812) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14564335817) (lf 140754333843470) (lf 14564335817) (lf 14564335817)) (node (lf 8523735087) (lf 999890386807996438) (lf 8523735087) (lf 8523735087))) (node (node (lf 42334217805837) (lf 86870344859678) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318524477583) (lf 9298122870339612098590) (lf 97318524477583) (lf 97318524477583)) (node (lf 8781650092016033906830) (lf 1022408385884373028) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7852433461) (lf 127558248300648) (lf 7852433461) (lf 7852433461))) (node (node (lf 46732801187861) (lf 954865384510095418) (lf 46732801187861) (lf 46732801187861)) (node (lf 1515577) (lf 9372080992216517935150) (lf 1515577) (lf 1515577)) (node (lf 135804116066455) (lf 140752723673156) (lf 135804116066455) (lf 135804116066455)) (lf 14093884496544902529086)) (node (node (lf 1288063580369010710) (lf 1144040758115811430) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 139650796044446) (lf 1035930175722487866) (lf 139650796044446) (lf 139650796044446)) (node (lf 9076870068535266394310) (lf 7010429358823966933006) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3424567))) (node (node (node (lf 1351813) (lf 3408255) (lf 1351813) (lf 1351813)) (node (lf 11879653543) (lf 113256140750876) (lf 11879653543) (lf 11879653543)) (node (lf 1679437) (lf 137999447932950) (lf 1679437) (lf 1679437)) (node (lf 17248936113) (lf 972865490777735194) (lf 17248936113) (lf 17248936113))) (node (node (lf 81604190059559036492267526) (lf 1026915279751708679) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1450033) (lf 9297969755648862617644) (lf 1450033) (lf 1450033)) (node (lf 6107586627) (lf 1022424878693253158) (lf 6107586627) (lf 6107586627)) (node (lf 7986798647) (lf 122060555993126) (lf 7986798647) (lf 7986798647))) (node (node (lf 118208171548823) (lf 1035940073407561804) (lf 118208171548823) (lf 118208171548823)) (node (lf 1126002723126591642) (lf 9298122882434240004148) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 14564368537) (lf 124809335472216) (lf 14564368537) (lf 14564368537)) (lf 3326211)) (node (node (lf 122606218076303) (lf 1035914782559158300) (lf 122606218076303) (lf 122606218076303)) (node (lf 1613893) (lf 9371972926716181774420) (lf 1613893) (lf 1613893)) (node (lf 1908937) (lf 1044923084010487822) (lf 1908937) (lf 1908937)) (lf 3342663))) (node (node (node (lf 1106053) (lf 98965106622492) (lf 1106053) (lf 1106053)) (node (lf 11611234443) (lf 126450683084828) (lf 11611234443) (lf 11611234443)) (node (lf 130305886822541) (lf 1130507970409906202) (lf 130305886822541) (lf 130305886822541)) (node (lf 1153052362061512880) (lf 120957286219812) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 1140973581) (lf 98965106638900) (lf 1140973581) (lf 1140973581)) (node (lf 12550840499) (lf 1135001672419639340) (lf 12550840499) (lf 12550840499)) (node (lf 121510599237829) (lf 1022435874480783408) (lf 121510599237829) (lf 121510599237829)) (node (lf 17248985273) (lf 1153049060304551992) (lf 17248985273) (lf 17248985273))) (node (node (lf 12416393367) (lf 1144030862511161428) (lf 12416393367) (lf 12416393367)) (node (lf 1024045) (lf 1135020364117164086) (lf 1024045) (lf 1024045)) (node (lf 139652943757518) (lf 140754334580840) (lf 139652943757518) (lf 139652943757518)) (lf 3162383)) (node (node (lf 88521290481808) (lf 1144008871808172060) (lf 88521290481808) (lf 88521290481808)) (node (lf 98530627489893313900199942) (lf 124805308317708) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1958115) (lf 882793497827508244) (lf 1958115) (lf 1958115)) (lf 3277145))) (node (node (node (lf 1138699) (lf 125353251864604) (lf 1138699) (lf 1138699)) (node (lf 792728653582860428) (lf 837756396002263070) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 114912858300559) (lf 138001461280830) (lf 114912858300559) (lf 114912858300559)) (node (lf 2023651) (lf 936853186835775550) (lf 2023651) (lf 2023651))) (node (node (lf 7674638256168252850316) (lf 113258623778870) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 134702591025317) (lf 7527109347266800336942) (lf 134702591025317) (lf 134702591025317)) (node (lf 12618104419557713788998) (lf 140752723574840) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 1007675) (lf 122060556337232) (lf 1007675) (lf 1007675))) (node (node (lf 102815008776331) (lf 138547525812314) (lf 102815008776331) (lf 102815008776331)) (node (lf 8523341855) (lf 8486430117691059191866) (lf 8523341855) (lf 8523341855)) (node (lf 107598678076773038304280644) (lf 122056529248268) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3522847)) (node (node (lf 99517145063587) (lf 918833285130780700) (lf 99517145063587) (lf 99517145063587)) (node (lf 5436416071) (lf 1022401787338113038) (lf 5436416071) (lf 5436416071)) (node (lf 7315497005) (lf 140752253517844) (lf 7315497005) (lf 7315497005)) (lf 3424613)))) (node (node (node (node (lf 1335435) (lf 3252619) (lf 1335435) (lf 1335435)) (node (lf 1384489) (lf 963872580610506780) (lf 1384489) (lf 1384489)) (node (lf 1663051) (lf 1022418280415428628) (lf 1663051) (lf 1663051)) (node (lf 1958095) (lf 999906879482658838) (lf 1958095) (lf 1958095))) (node (node (lf 112711552835723) (lf 783720902088310828) (lf 112711552835723) (lf 112711552835723)) (node (lf 105015105904807) (lf 9298185920734395400222) (lf 105015105904807) (lf 105015105904807)) (node (lf 12396644407632502259728) (lf 1022425978070679588) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2007221) (lf 990888686051000356) (lf 2007221) (lf 2007221))) (node (node (lf 99516071190675) (lf 1026922978682372154) (lf 99516071190675) (lf 99516071190675)) (node (lf 101716906541208) (lf 1144013269854765108) (lf 101716906541208) (lf 101716906541208)) (node (lf 9076770979996205891734) (lf 124809335324742) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 140204310257855)) (node (node (lf 105014166282395) (lf 774706000279355420) (lf 105014166282395) (lf 105014166282395)) (node (lf 516145) (lf 9298185936127558189114) (lf 516145) (lf 516145)) (node (lf 1908841) (lf 720660612304289806) (lf 1908841) (lf 1908841)) (lf 3506491))) (node (node (node (lf 188423) (lf 3539327) (lf 188423) (lf 188423)) (node (lf 12416524453) (lf 1144027563506122780) (lf 12416524453) (lf 12416524453)) (node (lf 121510062301387) (lf 1022421579084578838) (lf 121510062301387) (lf 121510062301387)) (node (lf 15906709681) (lf 140748227035162) (lf 15906709681) (lf 15906709681))) (node (node (lf 96216999387275) (lf 1144008872278605868) (lf 96216999387275) (lf 96216999387275)) (node (lf 97318524526737) (lf 7896044227642150830124) (lf 97318524526737) (lf 97318524526737)) (node (lf 14295916691) (lf 124809335062566) (lf 14295916691) (lf 14295916691)) (node (lf 2023639) (lf 1153025970023153712) (lf 2023639) (lf 2023639))) (node (node (lf 963853893275631750) (lf 113258623877198) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 483357) (lf 9371972909123995729972) (lf 483357) (lf 483357)) (node (lf 1558312547386998810) (lf 140754334449752) (lf 1558312547386998810) (lf 1558312547386998810)) (lf 3383707)) (node (node (lf 122608365592727) (lf 810742494416699420) (lf 122608365592727) (lf 122608365592727)) (node (lf 97926681115943860034904068) (lf 1135024762163822678) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 893003) (lf 7674638246268285353998) (lf 893003) (lf 893003)) (lf 3440975))) (node (node (node (lf 1646727) (lf 102263641554972) (lf 1646727) (lf 1646727)) (node (lf 12550758563) (lf 1144039658134208540) (lf 12550758563) (lf 12550758563)) (node (lf 8707800064226900869260) (lf 1022435873004388378) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 974947) (lf 1044926383753330726) (lf 974947) (lf 974947))) (node (node (lf 5435957261) (lf 927840488210939956) (lf 5435957261) (lf 5435957261)) (node (lf 12550824083) (lf 9371981911925203976236) (lf 12550824083) (lf 12550824083)) (node (lf 134704738771093) (lf 138003608895536) (lf 134704738771093) (lf 134704738771093)) (node (lf 17248755897) (lf 999913479236878398) (lf 17248755897) (lf 17248755897))) (node (node (lf 14563877013) (lf 117656804655190) (lf 14563877013) (lf 14563877013)) (node (lf 8389042205) (lf 138546787336246) (lf 8389042205) (lf 8389042205)) (node (lf 1144036915261587614) (lf 7010402336126691033100) (lf 1144036915261587614) (lf 1144036915261587614)) (lf 3293455)) (node (node (lf 11476967587) (lf 918829986595848220) (lf 11476967587) (lf 11476967587)) (node (lf 118211393167559) (lf 1130511268005314572) (lf 118211393167559) (lf 118211393167559)) (node (lf 1859787) (lf 140748226986004) (lf 1859787) (lf 1859787)) (lf 3391835))) (node (node (node (lf 9597722763) (lf 138546786828295) (lf 9597722763) (lf 9597722763)) (node (lf 1062944631225090188) (lf 1144001175226859550) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 131405666967695) (lf 124808529707088) (lf 131405666967695) (lf 131405666967695)) (node (lf 2056403) (lf 140750240350270) (lf 2056403) (lf 2056403))) (node (node (lf 1812127763) (lf 117656670355510) (lf 1812127763) (lf 1812127763)) (node (lf 1098979476296319124) (lf 837765194242801710) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 122610110881991) (lf 1022431477373730878) (lf 122610110881991) (lf 122610110881991)) (lf 2072701)) (node (node (lf 102265185853578) (lf 138547391594592) (lf 102265185853578) (lf 102265185853578)) (node (lf 34638576082975) (lf 9298113878533520130106) (lf 34638576082975) (lf 34638576082975)) (node (lf 9003074085041039229092) (lf 7010555458514021908492) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3309861)) (node (node (lf 6641602578041397330052) (lf 98962086723612) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5973286981) (lf 1022413881966198798) (lf 5973286981) (lf 5973286981)) (node (lf 1941677) (lf 828750302433181718) (lf 1941677) (lf 1941677)) (lf 3457383))))) (node (node (node (node (node (lf 286739) (lf 3309929) (lf 286739) (lf 286739)) (node (lf 56628540203047) (lf 1144013269854748700) (lf 56628540203047) (lf 56628540203047)) (node (lf 13490512069) (lf 1022431474152505358) (lf 13490512069) (lf 13490512069)) (node (lf 16980484269) (lf 972865490509299734) (lf 16980484269) (lf 16980484269))) (node (node (lf 11476787339) (lf 810734803271188510) (lf 11476787339) (lf 11476787339)) (node (lf 34637904994319) (lf 8486340030305348829214) (lf 34637904994319) (lf 34637904994319)) (node (lf 131405532684431) (lf 16846127264) (lf 131405532684431) (lf 131405532684431)) (node (lf 9224480056518695862450) (lf 122059750637648) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10403111059) (lf 126452897726518) (lf 10403111059) (lf 10403111059)) (node (lf 34638441930775) (lf 9371783754641110941742) (lf 34638441930775) (lf 34638441930775)) (node (lf 135804250415255) (lf 140754334236734) (lf 135804250415255) (lf 135804250415255)) (lf 1153060609606975708)) (node (node (lf 1946378253) (lf 1135032458745249797) (lf 1946378253) (lf 1946378253)) (node (lf 69823216607263) (lf 8486466146488078221370) (lf 69823216607263) (lf 69823216607263)) (node (lf 108203214782563847118798918) (lf 999903580276637708) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3309863))) (node (node (node (lf 7158066364012550996100) (lf 3391869) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3288670245) (lf 1135009369000722460) (lf 3288670245) (lf 3288670245)) (node (lf 6107521035) (lf 1022431474555158548) (lf 6107521035) (lf 6107521035)) (node (lf 17114718415) (lf 122060555862038) (lf 17114718415) (lf 17114718415))) (node (node (lf 918828891447050372) (lf 918828890909671468) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 131404458745999) (lf 9297942734051098345516) (lf 131404458745999) (lf 131404458745999)) (node (lf 14027432137) (lf 1044959919126413348) (lf 14027432137) (lf 14027432137)) (node (lf 16443547829) (lf 999895885439959078) (lf 16443547829) (lf 16443547829))) (node (node (lf 954862087049461892) (lf 1144016568860000314) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 105015911276715) (lf 8486340042399976734772) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332287348761) (lf 140754334302278) (lf 53332287348761) (lf 53332287348761)) (lf 9408965512754617893054)) (node (node (lf 105014166282383) (lf 918821190502694940) (lf 105014166282383) (lf 105014166282383)) (node (lf 4765294659) (lf 9372081008709192351820) (lf 4765294659) (lf 4765294659)) (node (lf 15638257893) (lf 792721504877281294) (lf 15638257893) (lf 15638257893)) (lf 3195205))) (node (node (node (lf 1368199) (lf 86870478536732) (lf 1368199) (lf 1368199)) (node (lf 1400875) (lf 117654187327516) (lf 1400875) (lf 1400875)) (node (lf 121510062301381) (lf 124809334931478) (lf 121510062301381) (lf 121510062301381)) (node (lf 17248886961) (lf 7010591495007622332442) (lf 17248886961) (lf 17248886961))) (node (node (lf 113811198828687) (lf 963865986829303854) (lf 113811198828687) (lf 113811198828687)) (node (lf 11879686289) (lf 9297996777246626889772) (lf 11879686289) (lf 11879686289)) (node (lf 48933972254741) (lf 140754334040102) (lf 48933972254741) (lf 48933972254741)) (node (lf 17249001689) (lf 999903583229427768) (lf 17249001689) (lf 17249001689))) (node (node (lf 3825410071) (lf 1135020364855738446) (lf 3825410071) (lf 3825410071)) (node (lf 3959791645) (lf 963872580610506806) (lf 3959791645) (lf 3959791645)) (node (lf 16913244372) (lf 17181671523) (lf 16913244372) (lf 16913244372)) (lf 3293449)) (node (node (lf 8191210140627843104910) (lf 954857684640038940) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8412634141899923931268) (lf 1144052852273938528) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 614443) (lf 1153025967741452302) (lf 614443) (lf 614443)) (lf 3424597))) (node (node (node (lf 1253521) (lf 116557292929052) (lf 1253521) (lf 1253521)) (node (lf 3020201997) (lf 6862963501421172195358) (lf 3020201997) (lf 3020201997)) (node (lf 44535523106831) (lf 124805576917028) (lf 44535523106831) (lf 44535523106831)) (node (lf 111830139851395718072385586) (lf 140749300826160) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14026940559) (lf 1035926879268028468) (lf 14026940559) (lf 14026940559)) (node (lf 31339638464533) (lf 918829986595913774) (lf 31339638464533) (lf 31339638464533)) (node (lf 8117540287063797563540) (lf 1130507972423172152) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1108019664322756792) (lf 1153049060707205182) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 1269787) (lf 1144031962022789206) (lf 1269787) (lf 1269787)) (node (lf 4228341791) (lf 1144052852273938486) (lf 4228341791) (lf 4228341791)) (node (lf 843875) (lf 999881590043754508) (lf 843875) (lf 843875)) (lf 3277077)) (node (node (lf 8338730055520019054755) (lf 95663954444316) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7896134315035445444742) (lf 124809469067276) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9224444023323630321834) (lf 990888684977258516) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3318163)))) (node (node (node (node (lf 1138821) (lf 3506539) (lf 1138821) (lf 1138821)) (node (lf 127005338443943) (lf 6442893340) (lf 127005338443943) (lf 127005338443943)) (node (lf 14027399365) (lf 124809469083662) (lf 14027399365) (lf 14027399365)) (node (lf 7449927759) (lf 140748227002390) (lf 7449927759) (lf 7449927759))) (node (node (lf 7453250302387237781643) (lf 954849991347306526) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 105015240155307) (lf 8486430102297896402974) (lf 105015240155307) (lf 105015240155307)) (node (lf 8781587041621250719886) (lf 138004279853160) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8389566517) (lf 14899970208) (lf 8389566517) (lf 8389566517))) (node (node (lf 14161240211) (lf 139647037456438) (lf 14161240211) (lf 14161240211)) (node (lf 93696104730989123407855654) (lf 1135002771931217966) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804653068487) (lf 124809335308356) (lf 135804653068487) (lf 135804653068487)) (lf 14093884496544902529086)) (node (node (lf 34636696870935) (lf 1144039658738401380) (lf 34636696870935) (lf 34636696870935)) (node (lf 140200551768223) (lf 1035930175722438714) (lf 140200551768223) (lf 140200551768223)) (node (lf 128108608413863) (lf 140752387670028) (lf 128108608413863) (lf 128108608413863)) (lf 3309873))) (node (node (node (lf 565253) (lf 3506557) (lf 565253) (lf 565253)) (node (lf 7046832169) (lf 1144026463994478620) (lf 7046832169) (lf 7046832169)) (node (lf 13893198019) (lf 1044959918052671508) (lf 13893198019) (lf 13893198019)) (node (lf 16040927441) (lf 855771900465889306) (lf 16040927441) (lf 16040927441))) (node (node (lf 43433863553039) (lf 963864887183458348) (lf 43433863553039) (lf 43433863553039)) (node (lf 8781505959783715651726) (lf 810742496966901804) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 5839167571) (lf 1022418281623388198) (lf 5839167571) (lf 5839167571)) (node (lf 8523800663) (lf 1153025969352065062) (lf 8523800663) (lf 8523800663))) (node (node (lf 84022336846697872777953286) (lf 112159112298572) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1126004372998078634) (lf 9298086853637220974644) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 14564384969) (lf 138003609157712) (lf 14564384969) (lf 14564384969)) (lf 2105597)) (node (node (lf 105014032031895) (lf 86867458637852) (lf 105014032031895) (lf 105014032031895)) (node (lf 13624729795) (lf 1035941170838716494) (lf 13624729795) (lf 13624729795)) (node (lf 15638257833) (lf 936836692953399310) (lf 15638257833) (lf 15638257833)) (lf 3211591))) (node (node (node (lf 204817) (lf 98959536390149) (lf 204817) (lf 204817)) (node (lf 11745468587) (lf 125351037190172) (lf 11745468587) (lf 11745468587)) (node (lf 130306155323533) (lf 140754333909014) (lf 130306155323533) (lf 130306155323533)) (node (lf 1153052362330144944) (lf 122060555894810) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 7600842271574581174406) (lf 1144009971790233646) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 3959873587) (lf 9298122878036193493036) (lf 3959873587) (lf 3959873587)) (node (lf 121510330785989) (lf 1022424879364341808) (lf 121510330785989) (lf 121510330785989)) (node (lf 16577667257) (lf 122060556140600) (lf 16577667257) (lf 16577667257))) (node (node (lf 5973155865) (lf 116557158760532) (lf 5973155865) (lf 5973155865)) (node (lf 434205) (lf 1135009369000722486) (lf 434205) (lf 434205)) (node (lf 122609976598687) (lf 17181728990) (lf 122609976598687) (lf 122609976598687)) (lf 3244301)) (node (node (lf 88521290481808) (lf 1026915279751708700) (lf 88521290481808) (lf 88521290481808)) (node (lf 47834058006599) (lf 1022395190134030348) (lf 47834058006599) (lf 47834058006599)) (node (lf 2056429) (lf 720660612706942996) (lf 2056429) (lf 2056429)) (lf 3473751))) (node (node (node (lf 1646745) (lf 9060433948) (lf 1646745) (lf 1646745)) (node (lf 97318390243469) (lf 9371729702649489375262) (lf 97318390243469) (lf 97318390243469)) (node (lf 12322920480632667160590) (lf 124806382223408) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 2007251) (lf 122058140024888) (lf 2007251) (lf 2007251))) (node (node (lf 11879587985) (lf 1144013270325116980) (lf 11879587985) (lf 11879587985)) (node (lf 101716973740181) (lf 1026916379263418414) (lf 101716973740181) (lf 101716973740181)) (node (lf 9003002018649834291348) (lf 124809469427768) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1024123) (lf 990910678565584966) (lf 1024123) (lf 1024123))) (node (node (lf 50031738740763) (lf 125353251864666) (lf 50031738740763) (lf 50031738740763)) (node (lf 8523341879) (lf 7896134307331279798330) (lf 8523341879) (lf 8523341879)) (node (lf 1859747) (lf 882793497290637324) (lf 1859747) (lf 1859747)) (lf 3277079)) (node (node (lf 88253503491431971867082756) (lf 1144009971319816220) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8486466157489704943750) (lf 140754333827084) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315693613) (lf 999903580813508628) (lf 7315693613) (lf 7315693613)) (lf 3473761)))) (node (node (node (node (lf 1138823) (lf 3391859) (lf 1138823) (lf 1138823)) (node (lf 1035920284480454790) (lf 918836583665713180) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 15638077641) (lf 124805308383252) (lf 15638077641) (lf 15638077641)) (node (lf 7449731119) (lf 999895884366217238) (lf 7449731119) (lf 7449731119))) (node (node (lf 80999653353768227677749252) (lf 1026907585385365534) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 105015240155279) (lf 1134993975838195742) (lf 105015240155279) (lf 105015240155279)) (node (lf 1712209) (lf 1022418281489170468) (lf 1712209) (lf 1712209)) (node (lf 2072821) (lf 17181687968) (lf 2072821) (lf 2072821))) (node (node (lf 83417800140907063963435012) (lf 963872583764852794) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3825655861) (lf 837768490630168628) (lf 3825655861) (lf 3825655861)) (node (lf 9076798002144061571270) (lf 140754334285892) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 141304358953183)) (node (node (lf 1288063580369010702) (lf 1144040758250029158) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 1144019321196232862) (lf 1135009369001033786) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 9076870068535266394278) (lf 720658413281001486) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3473719))) (node (node (node (lf 1613957) (lf 3441023) (lf 1613957) (lf 1613957)) (node (lf 12416524455) (lf 1026933971449659420) (lf 12416524455) (lf 12416524455)) (node (lf 44535388872717) (lf 1022407285433204758) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040730801) (lf 120957017735194) (lf 16040730801) (lf 16040730801))) (node (node (lf 81605370651179753903570950) (lf 1035922481221517356) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 3288719405) (lf 9371756731943835041836) (lf 3288719405) (lf 3288719405)) (node (lf 6107586579) (lf 1022425978204897318) (lf 6107586579) (lf 6107586579)) (node (lf 7986667575) (lf 990893084902883376) (lf 7986667575) (lf 7986667575))) (node (node (lf 118208171532435) (lf 1135019265209892940) (lf 118208171532435) (lf 118208171532435)) (node (lf 9224227823600260169882) (lf 1135006070466101300) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 977398781112287384) (lf 124809469689944) (lf 977398781112287384) (lf 977398781112287384)) (lf 3416479)) (node (node (lf 122608365592731) (lf 1134993975837704220) (lf 122608365592731) (lf 122608365592731)) (node (lf 55531042086981) (lf 9371981933915436531796) (lf 55531042086981) (lf 55531042086981)) (node (lf 1908905) (lf 140748226936846) (lf 1908905) (lf 1908905)) (lf 3375437))) (node (node (node (lf 1187975) (lf 8925921308) (lf 1187975) (lf 1187975)) (node (lf 11745452195) (lf 138546787385372) (lf 11745452195) (lf 11745452195)) (node (lf 130306960629901) (lf 1022424877887946778) (lf 130306960629901) (lf 130306960629901)) (node (lf 1153051262549885104) (lf 1044925284241702948) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 3288473615) (lf 837768495663366196) (lf 3288473615) (lf 3288473615)) (node (lf 12148170915) (lf 1144008871808598060) (lf 12148170915) (lf 12148170915)) (node (lf 134705007239381) (lf 124809335144496) (lf 134705007239381) (lf 134705007239381)) (node (lf 16443580601) (lf 999906882167013438) (lf 16443580601) (lf 16443580601))) (node (node (lf 14563877015) (lf 1144030862645379156) (lf 14563877015) (lf 14563877015)) (node (lf 1024029) (lf 1144030862041055286) (lf 1024029) (lf 1024029)) (node (lf 122609909481630) (lf 720654015100207116) (lf 122609909481630) (lf 122609909481630)) (lf 3211535)) (node (node (lf 10805772432) (lf 810743593928343580) (lf 10805772432) (lf 10805772432)) (node (lf 98531217785703672605851654) (lf 1022408384273760268) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2056431) (lf 972865490375082004) (lf 2056431) (lf 2056431)) (lf 3293529))) (node (node (node (lf 1006739467) (lf 126452897726492) (lf 1006739467) (lf 1006739467)) (node (lf 1062946280693907620) (lf 963857187447685150) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 122609573945543) (lf 124807724400708) (lf 122609573945543) (lf 122609573945543)) (node (lf 2023635) (lf 120959031050302) (lf 2023635) (lf 2023635))) (node (node (lf 1204243) (lf 113254932594695) (lf 1204243) (lf 1204243)) (node (lf 134702591025301) (lf 7600896323561772761134) (lf 134702591025301) (lf 134702591025301)) (node (lf 12618104419557713788950) (lf 140754334187576) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2072827) (lf 140752254009424) (lf 2072827) (lf 2072827))) (node (node (lf 837756402512576650) (lf 139646903238746) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 34638576148527) (lf 9298086856935755857978) (lf 34638576148527) (lf 34638576148527)) (node (lf 107598678076773038304280612) (lf 140748226920460) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3178789)) (node (node (lf 99517413499043) (lf 927840484519739420) (lf 99517413499043) (lf 99517413499043)) (node (lf 5973286983) (lf 124805308334094) (lf 5973286983) (lf 5973286983)) (node (lf 1941733) (lf 720660612841160726) (lf 1941733) (lf 1941733)) (lf 3457381)))) (node (node (node (node (lf 1597579) (lf 3449251) (lf 1597579) (lf 1597579)) (node (lf 2751782949) (lf 102260621656092) (lf 2751782949) (lf 2751782949)) (node (lf 5302231115) (lf 1130507970007253012) (lf 5302231115) (lf 5302231115)) (node (lf 1958063) (lf 1153029266813255702) (lf 1958063) (lf 1958063))) (node (node (lf 112711552868493) (lf 810742499852582956) (lf 112711552868493) (lf 112711552868493)) (node (lf 96218744414351) (lf 9298194927933650157598) (lf 96218744414351) (lf 96218744414351)) (node (lf 14027448525) (lf 1022431475628900388) (lf 14027448525) (lf 14027448525)) (node (lf 16980549861) (lf 990893084097576996) (lf 16980549861) (lf 16980549861))) (node (node (lf 117110136283283) (lf 1035930177802911802) (lf 117110136283283) (lf 117110136283283)) (node (lf 1531963) (lf 7896044232040197341236) (lf 1531963) (lf 1531963)) (node (lf 9076798002144061472918) (lf 124809469542470) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 140203773386943)) (node (node (lf 122606352326811) (lf 783713199668314140) (lf 122606352326811) (lf 122606352326811)) (node (lf 4228325425) (lf 9298194943326812946490) (lf 4228325425) (lf 4228325425)) (node (lf 57731273498665) (lf 6125012664882062114830) (lf 57731273498665) (lf 57731273498665)) (lf 3522875))) (node (node (node (lf 319495) (lf 8925921287) (lf 319495) (lf 319495)) (node (lf 15637749925) (lf 963886874261880860) (lf 15637749925) (lf 15637749925)) (node (lf 114912724082829) (lf 1130507970141470742) (lf 114912724082829) (lf 114912724082829)) (node (lf 17248919761) (lf 6494001596149522546714) (lf 17248919761) (lf 17248919761))) (node (node (lf 96217938927759) (lf 810743599364210734) (lf 96217938927759) (lf 96217938927759)) (node (lf 11879702701) (lf 837764094731173932) (lf 11879702701) (lf 11879702701)) (node (lf 14430134467) (lf 124809469280294) (lf 14430134467) (lf 14430134467)) (node (lf 17114783975) (lf 122060556075056) (lf 17114783975) (lf 17114783975))) (node (node (lf 963857191877664902) (lf 113258758144078) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 1024059) (lf 9298194940028278063156) (lf 1024059) (lf 1024059)) (node (lf 12765696388194831515674) (lf 15235530972) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3178761)) (node (node (lf 122608365592719) (lf 94561624227868) (lf 122608365592719) (lf 122608365592719)) (node (lf 117111747289283) (lf 9298185951520720978006) (lf 117111747289283) (lf 117111747289283)) (node (lf 909411) (lf 999895883829346318) (lf 909411) (lf 909411)) (lf 3457359))) (node (node (node (lf 1187973) (lf 112159112134684) (lf 1187973) (lf 1187973)) (node (lf 12550758539) (lf 1135033558256893980) (lf 12550758539) (lf 12550758539)) (node (lf 8707854109071898132620) (lf 124809334964250) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 974931) (lf 140748629737510) (lf 974931) (lf 974931))) (node (node (lf 5436219409) (lf 954862085975212084) (lf 5436219409) (lf 5436219409)) (node (lf 837768498751226002) (lf 9372080991117006307372) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 121510330671253) (lf 1044959919931719728) (lf 121510330671253) (lf 121510330671253)) (node (lf 15638143161) (lf 999917877283455038) (lf 15638143161) (lf 15638143161))) (node (node (lf 12416458905) (lf 1026938371710943318) (lf 12416458905) (lf 12416458905)) (node (lf 8388976669) (lf 139646433181750) (lf 8388976669) (lf 8388976669)) (node (lf 193520556769360) (lf 999877191997177868) (lf 193520556769360) (lf 193520556769360)) (lf 3326223)) (node (node (lf 12013838499) (lf 927837185984806940) (lf 12013838499) (lf 12013838499)) (node (lf 118211393151171) (lf 1022425976460066828) (lf 118211393151171) (lf 118211393151171)) (node (lf 1859755) (lf 1153011674492731412) (lf 1859755) (lf 1859755)) (lf 3440987))) (node (node (node (lf 10403029131) (lf 138547525812252) (lf 10403029131) (lf 10403029131)) (node (lf 1062946280693858444) (lf 7600896314765679738910) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 122609439695047) (lf 138002669240400) (lf 122609439695047) (lf 122609439695047)) (node (lf 2056371) (lf 120959433703492) (lf 2056371) (lf 2056371))) (node (node (lf 10134659219) (lf 8926216246) (lf 10134659219) (lf 10134659219)) (node (lf 9002839869819446395028) (lf 837765194645454894) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804653084887) (lf 138003474792510) (lf 135804653084887) (lf 135804653084887)) (lf 1711436586065756268)) (node (node (lf 102264984453258) (lf 138547525812320) (lf 102264984453258) (lf 102264984453258)) (node (lf 69823216705583) (lf 9371900854828492554298) (lf 69823216705583) (lf 69823216705583)) (node (lf 9003056068993060733092) (lf 990888684440387596) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3162407)) (node (node (lf 8412490009117514285188) (lf 98962489376796) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7047028805) (lf 1022418280012775438) (lf 7047028805) (lf 7047028805)) (node (lf 16980484325) (lf 855771900197453846) (lf 16980484325) (lf 16980484325)) (lf 3506535))))))
set_option maxRecDepth 524288 in
private def p30055 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1242cb88ed1325247648e8943806a00dc6aa8cab0ae6345a48ec0f30cd619cc3718241206201cc7ad85d70cf619cc2cb80490df623b419f892091db355466385851a4d23661038cb2914b2b0c33d86730bae19ac592891d0b62193c326857b0dc615f412080f3006e01cc47686fb06aa0d4419f88a503f62362476c6fb124a0cec19c88bb03f623b248ecac30bae250c48e82410b6e193a561c6730bae19ac2da864d13171054370491d964a178c2eb86fb1586194c48e8b9d1312262c03980ed04f62cea48ec6fb067e247448d8c93203703c40394ac3964a1bec8198355067e2b0c48e891b203540ce59286fb173a26244c58073058e2cee19d8ad892872c94339866b0dc616dc2da8cf70742324c671864912852c9633986fb0cd640c459290190dc92c962d8831b164a2e7419c8b3a964b0c6c2d88351067e2c92818c6730cd61b840b186e2a0330584649500da01a35424a1c5e10bae194c699901901de01cc7a880431a4e123c60a8467128540be2a18d4aa05b151c6a5502b8a5a15546a8497192e225bc0395029840e1be437d8393043232ca813c15f204b03c40eb50239ed613a280ed01d0e854086077901f82be075a80ec81d0f85406e1638072a03334cc2f080370062117468b8bef086e24c280bc5e30bae3d6c039901580860aca3bdc81d0ef5404e0738072a02320e47fb8fe2a01f058c039417d8a5a151a0bdc17d003605ea806c49f0aa9402e15f90098c3e0aba277cf070d1a16f437f44e789ce19bc277500787620ea42724faf85ba0b6c7cf4f198df218a47d7479f8de60b3c0b78f190a761e7c3d287e4a00b1be435f86210e45400e37a837b0fe13cbe79787daa00303bc0ea47cd903e1f327ffc7f30f813ff60b182411ff703cc0394ff98f4a1e7a7fbc8130ff93fd612585c89fe70f942ca4ff18fd615827f7c4b30a713fb637a816f0a793fae0cf81d09fd31bec3828671065d3f9e41487ea9f07159c7c14fe58d5a18343864fe387a6161a7ccc73d1f313f8624f848e9f53104c03948098fba20247d447458e8a014a7efc4b309ed3f762fd864c9fb7187c3294fd9901a17227ebc61b0e41363e04a8d8e9fab1b043904fd38dde1abc38847378e6e209a7c7c6f3084217c47c74fd184b2179a7e7c8330fb53e66379853d0a7617047cc4fcd8de21c4a7e5c06b00de073a7e4c6130e253f1e30d87248fe31ac4388473d8dde20c441a873d0e6e20943ee8fc68e731ce43f84fc78a7a14ec2de865b0dfd3f1608381789f87041c0a04fc18a4a13da786c3731e193efe25d84bd004d3ef637d838d0e4d147e12182c88a33147c33b85188e1f185437886b107061c3a7ddc61d0bcd3ee6218842f004d3ede37886ff0f1a3ed637886ad0c1a1c3a2c5c5670b153ece2148f909f631cac3914faf87161c8a7d6c239046615f27d5c56b0ade08527d4c5390cc617223f1c7390fc53e9e2f88fa58de23e8c37f88250e7a1f6c4188f1c9f47108c30986f10cb2196c3868f2d0a713e8641487dc9f3f10b421580269f3b1c34796cf2d0fb93e6e01181789f0f3e1c41b4f998cbe1c327cbc56d0ade009a7cac6af0e191ee640987b89f2705cc0ba80269f2318247af4f8f906a1cdc3ee88310e7a209437f865b0a713e36378870e9f17031c12c8389055d3dee12c82ae8f1b3dec418473b8e761e327c4c3a1061d3e1e40f87fa9f0b09341454f8387a6162a3e7c7fd10261f3a7c0c4af09e91c36378870c9eff14e421d87b78fb620cc3db4f7d8fb63dee41988248f17204c3c54f798426189410b4f77808e084c3128f3e8e8b20443a24f7587520fa2181c0350466076c10042f985f219c41814f7381de075a082c047046a0a4c1094103820a040c3434f7185aa0cba7b7c0330d361a740944f6d806a093c0ee85b103fd13fe33c86850a2d13e627c84ff0d0d3dae019815b00e53d562c7840d1ea93da62b585910bcd3d9e0ed81fe9ecb1a7417e4f6380920ebc21483e69ec315a42b683c69dff3bfc7b083ed07d611dc1d484589ec3101c20484589dff11fc77f4f5f8df6094c2f34e5d8c4610a42f34e579ca6397410f8e569ca708941158e529ebb00c4139844f01493d560238f549eb7011c11b80729eb304040914f578202056c0914f55842e00941f54f538a1e14243434f51809210340394f4f8df60e527a6c31d1e971a741804f4982020bcc0914f478142028c7a2c60904ed3d0e07481cc814300c4050477990461de279ec0471e793cfe1198f3e9e83057c0ea4f3f808e076c10b4f3d842e004c0394f3b808e08d410c41978166065a79cc6f70bfe1a7c3824f378de21ac41c287149e6b105c0394f3380ce14da798c62b09293cbe41987e89e5b1cdc41a4f2b87be009a794c4990ac53c462b286930bde3c42793c2d506013c960e2829703853c8e292855e9e4315a42bd4f1f8eda20743ac4f1d8de2184c211870d0cbe14e23d1c73b0f453c6e20886e09e3305bc1924f179e021fa20cac12d03293c560fd8f138ad20f142c0479b90521e6a788c1ed0af13c3e37887db0fba1cf439b8825106a1bfc2dc870c9e1b1bc438888350e6e1f7421085f51e16198c29c4f0b8de21854124870f1e13172441a882910113c1e3798f05896214e2781c3a9080e1a6434d83c89e0320cc41841d38d421c220e8c1d100ce074a77fc3af07dd3bf620f83d308d1) (ReplayFast.packedGroup 6 0x25cc2108f050f6e10e2389c4650f82187c389864c8f831194389864d0cae176c404471380be019438984aa8f7b15a440547bb8ff6207c3de471392fa127c4a286130e16125c01b87bb083a17942ec85dd0e2626447f2883910261efc406846d01561f043ee898910171a642d8857a8fbb26443568031006a15943ee88cb06e6202413c88b90bde3c2a404c05f006200d4031827d05911f762b286f100c2017c03180650fba0e244918f3d055a0afc45c85ef1fe91f7601a8037055e19243ee8ee71db215cc75147c180c2017c0ea855b1d2d1c4e30986f10b521aec2ca83cd08d21f043f9883b0e261f761b789088f77184c37886ed0e2a3f94389870d13220dcc355856b0b5218642cb88cb0c9e0a342f34715906220cc3f485628ddb1bec2eb85e30dda1be456188a511da16742d487dd006a00c43dd8809092e192413c880b093e1c52404c031006e178422e8d17126d1eee3ee8031006e23b42d488a50bc217ac34587bb08ba00c401b86f91012345c49c4809806200dc37d8d17126a24441b48fb68f7722942f587dd006200d44768ac30bc6192413c880b093e20245f787ba901300c401a86f917de22f23ddc8ab1f4a22c238ac56512e6266449189911172251412586ad0c1a17bc211880910521eec3fc883508da162438a80ab0512081415688ca901719242d4859d0aca1be4376867d0ce61bec45385ed17ba25cc4cc8923132222e4210824b0d5a18342e4880b101a207c40987fb0fc2161c1e6842100be12ac7f78fed1e0a258c44c89510a9e308e296851697bb00cc01b86f90dda19f437d866b0d162f7461184eb0a5a326c45e88b1116e22bc21086ad1e1e3fba64dc031006a2fba3fbc8130fed2fbe6718cab04ca2fba453c911126e0d244534c23922a0d244564bdd806600c401a80370cfe19ac1db8bdd1846326c13382e90602227a68bcd331a2e10dc5f74cf78df21bec14b8396992718342c348f98df21bec14b83928e8720743a18052893b1274461d01d00a51fd63fa881f10551f763358673158623b42db85d71186194c45287dd11f2313c6494cc785260852627c94312021b923b4c8210ed130567fb87e0923b1be46a5490182be247247cc5d70bd617840218049091e23e436f8901182a313a40bc829102e199a60acd331a4e119c60a4c4f8cfa011402486730a3a24ec69e84f31a4d24060228c4e91f3178402185d70092123c02286f911f2313c480830919ed24060238cc691f3240447c8fa5121d2cfe23388c789e624ea461c8ed15862cfc339866b11861b9432485b7118e01cc0af8c92918f34f4671867d0ce6178c2eb80450086011c0248c4f182a331c1568d270a3a0a1427988c68ec7208c3b14b3f89522cfa6a5c5551a412cfe2a48d4a9187230c0788c928ebb1e3c3f3875c91871b7c32485b711852c960238cc09187230c80c80729187175c02185e3008e0ab40228cf719c6313c60a8cc706120a1446148d981f204c23eec8ed0b5216dc2ce88a515861be437686730bc6175c33587dd0ca623643728b25167e405c03985310a6a403481750178ce619ac37286f9094a12a4815902e9e9f1be47a74f3b82ae04e2683c3eb09292cfe2b28043008e266c4c982ad0c1a1ab4466890b040e405c2c448d991b22c9637c86fb1aaa2e8c1b18b6692a70c4441b8795903e1e5246cc8ed0dbe175c3ee86530b5216dc4528ac31e76236402c815b12a62c9410b8025167e15c433e866b093e0f1c275902e967f254c5928d0705462cfa808c34f06a62ad279dc5d70fba194c25280e700ae23b436f85a90b6e2b0c59fcd070df2178c2eb86fb12a60e541568217004a0fa46a886f90cfa19cc0de851d0aa9236637c85e30bae01cc7ad804313360ab446c4b3b8d26206640f88190ccd1f4e40e87d28eab20843aa4b258df2178c2eb86fb055a0aac1ca81bf1aa1254e37c86fb167d1f7647685a90b6e16744528ac30df219cc37d866b0c921f743728b2512a6019c18d81551aaa2cec15f8b3f8726341a59dc6fb1aaa0b2459d8b3e9aab0da41b78b4e9677341c14b8b3a967f1bec5cf8339167d2cee2b286ed0cfa19cc2f085d70df63cec8088b3b1aa93cee356860d1e76147280bcf870e294046356860d091e3cee1e687151f0e161a6aac6fb17120ce459a4b3b8d5a183438a883910261ff47f18b7706762b224a9c5b70b5219cc33586e5164a19242ce85650dda19f42f085d716760b0c80b80731ea20d8414b804513261474247860d0d5a254c4b24b3b8b6e16a459286fb1e76236459d8b9f160a2d3c1b9902896771be437d83931675236637c86fb0726264c466890b06e62362592cb250df21bec5d18b1506ca2f344cd902916cd2c9637c86fb17460afc19d8ade8fbb23b432485a90b6e1674452856515861be42f085d70a461f745e2899b179a3544816852d0a6a2f042aa807309660394161848f162a0f3430887cf8d6613d43e7858692a71c5480889468e9b208c3a647dd8fba25d459247dd91da19242d485b70b3a22942b28ac30dda17842eb86fb0fba254a59dc3691a0d2c9656188ed0b6e254e649894382c2247607780728fbb010c02489251326123c30686ad1216251c1bd84230e2a20e441a881310521ff43ee8fe312ca14b4782895291db2294561867b0ce6175c335864f0c9a1b8c818824101e624744a180731eb6)) (q (ReplayFast.packedGroup 6 0x172640785c880a71d2402947418e8e014a39fc74100a51cd639f8052801b1cd400647338e660032398c73100193f263788fc8864b1bd419246ff8dde1bfa29ec6f30a7914e637985388a771bcc29d453f8de614fa2bbc5650aed15e62b285789dcf01247734471809211c276ac0431da93a6e2fe8e9a9e77011479d40558df20152355c6f90d551c4e2b587129a67127c6994cab8bf632aa376c6f70dd9402e127900a9f8f1be47e34fd78df23f5a7eac6f91fa93dde1198f769ef3011c7bc41d38dee074a7d6c5691f593dd60248f749f1718ac7c54fc3808a3f0a815c6131f293dc637d8f709ecf08cc7b34f5780663d5a7aac2391ea93d660198f589ebb03b47ae4213808e084a10ac0470429085e02382168437011c10d43eb80920faa1f7c04907dd0fa602483e887cf01241f343ed80920fb2391c6f90e451c9637c87248e431be439047278df21c9a10cc047043107fe01a81fe866f1bec19b47078dee1c1a053c031014d028e01880a283cf15bc0f343b38ada0eca093c033024d04960198124824700cc09140cd80860332068c04301a1166e2b5859a8277011409d413d808a04f20a0c045028104fe022813e819f010c06740c980860322065c0430195029601880a4815300c40544139808a04e2094c033025115f62b4857c8aff15a42bf45998ad616622cbc56b0b2d16562b5859483fb00d40fe4203806a080a100c03504010f1e01b83c6879700dc1e543c9806e0f22197c6fb065d0cc637d833086671bec19943358df60cd22c0c5690b011c2637b87088e0b1bdc38247038dee1c0a785c0431e153ac63778eb08f7b17dc3de42478bfa091a7d5c0471f553d8601b8f609e0700dc78150298d163eda24ec0df07ea127280ec0c9010e406604485e6a02f0fac2b683b10d0d403634381111fcd3fd62ef825f04ba1a1c7f9c4bf0982009a7f3c5df0bba023c7cb4f3d88e612aa78dc60d0b113c2e07384751da93c1612780e701da0ab479f827888e311c4773c3af07d13b6633686750dc13b5604480ca9d97010c02382ac9d671a642d886e09d631bcc3788bc49d5f1af430e856b0b523fca72fce5f00921462751c41f093211b2750c69b0a6a1b9274dc2c717dd371e6e382851d5d15ee34c8f1b0af53a6635e851b0cde1b9272ac6bd0d3614b43724d079cfe15cc72a4431803e10c46834e5f8d7a146428d83b107d138c622985470dd712e427546e98dd219a43754e0182c2075a6fcc4c11add37560ab81550dc935be298851c9a971b843718163063934f634d84cf0d0d34ce30e84290921349e6e28edd08ce3b6a68bce371c1206346d84ce3802e00640bc4cab8c3a127c3294c9b8d3614cc3704bef8c3a12943294ac38c3a16d4251864c914b159c30886b51149209e7f38826914b081c2c447dd8ad6229202ac6b90d55005602a8247002a1f74453c355067e228a3eec8a700aa005412c87dc926f1ae478c4055802a015456147fd88463c1a02ac0550bbe005445387dd806200d41aa8bdd04fa227a3e7c3d31a3d015600a86ed114e24dc3ee870b00aa004c03187cf04260e4c4528eaf0ffa0cfc46247fd867e247c10388f08fbb24dc01b87bd00aa004c0318213114a1f741b7837311811f7602a80630026084c3ee8bdd117d1f763ee8bdd11cd1f7630a86ad1f6a20e440987fd17ba238c46982070fb92f760198035126924de49b8ac386ae0cfc42d4951867e249a49bc06100be254449b86b90d560e340ea4951806600d44a88935117d254602a80630026084c4528033006a254449a88e7040e397a4a8c033006a24d44694937806600d447789358d3a3c9a476c3171ce1229e1a88014914b16a435d87129063203410282b5051520a66ee8d77030638f2406c5a90c32193a3fdc4b30a751efe40987be8f9f0dcc1b488c48f3f00cc01880371baa35bc0c18e3089f713ec343478985be1a1a00ac015048e22e41a688eb0f9e1e7c3c447cf8d3a0d344754789848e1e2445c479f806600d479347898676248a123c031006a0afc1278278802b00542d48991119618442ce80370f7a26242b286ed0f3e242435a82070b121fec40f8789048e1f3c45c87db856e1f6a123c8cb00be00c401a8063056a0b24145824704f9202e1668317061d20262ed86528f3f0dcc3cf86b913311f3e018803504fd005600a80351952005401b87bd131234542b98d528f83087c661479f86c20dcc4cc86ab8c361c8a00ac909002a00dc3de86ab13111c4e30c85968d571a744758061006a00dc0318317063a3b5475085731d95092e2a88fd6802b00dc3de898900c2017c008805500c61bb435589990d723f5c30d86e10dc6193c391852306c2005444c81d512120c7409c8713025a258c29684f912e6254416a84b112460e443cf82bf049622e2389c035006e383470085731bf100562b280550026005401a803700c601942a88553071e25cc4b1894507ce232c10989090966185c2ca899107a6081c3e78e990ae63ac2355c713128a1874326849712fa1f0433b86ab0d761af44c889630c1a1c3441888330fd220247918950901300cc01b84eb0a46157a3eec565006a00dc74d85890ae63aca3edc24905151f0601b87bd13121c4c4a2861d0c9a125c24f86e10f82258c291893712fa25cc3788421096614e43ed88330fd2157a3e0c9370bda1bc42968951076e) (ReplayFast.packedGroup 6 0x38c41e484e908a640340b3913506aa0d445578ab714ca2aac39e90f8a26b305c6338bd505d2099c55a4e3188521164718845ca26300dc018845c864f0904024842907260e6437d91312266179c7c8832706560b2480b805f21c144ce2b6868107d6153c24881b90a3544c6120804900ca01ac037840705920c7422e8f5f04a60b5404e826f1f2e0c040808334a25f0a4c85d5099866a4264198512984a644a487d512d82ba04a2895c253066544a63388334a24f0b7419a512582a604fa891c11722431d8c3b5511f80fe05e288ec08502f1446e30a8f8c9b5706346d551198d460b5438285d30669445e2928560a22b11fc28e511384b20cda888c7452221130e08784c3003e05e2888c7d50a51443e7fa832ea21b1a5c382510b8d5e1c42884c1070275441e32f85c10a71441618b82cd0621440e41d882f1f9a1c442dc91018cb21bfa87fc1d102f638f287ec3910e4543ee30387048fcb1aa434346618fca1f8c7fc883b0cc10f9631186c307ca16522bbc1ed0d2615da87cc3850fe1171e2e383248cc30e047e687110b86198419250f7870e43ca87ac5eb0dfd43ce30a8fcca1e31a8c38250ef849e09ea876c24f055d43ae12785e6a1d305ac258853aa1cf07ec18050e585aa3fd47b850e39f72179a828c6a720a11e3637f878d0e2143867fa8334a10f10a43119086a1bf1a9c79045998d32166286ec5c50a71436e03e80269e1f3c3c7cc50d982a204e286bc2d50669435635390d383f615f2868c2070515433e16a8330a19b1cf438850cb80ca326a78dc6171e35432612f83329fdb05bc19285c71fd93c563528f148e8f1d1c41250c7862a3952862c26905f13f062578fc09fbf04b435b8fde88db108c059861708d9430e0ab813ea1831dd43f250bf81d2117285ec4290aad42ee11b8218a17301a403681cea16f01ac1e350b583a23a3a859c06b03a942c625c84e8a15f3df429e50ad89e63bc2855c3bf09c942a616a82fca14f125c2b150a582a604e2851c6030b01428634690431efa3bfa2dec5bd0dfd427e31585e6899312bc2644f178e223c5c2b0509d84a60cba84dc2d50d0d426612c83989187230c24d50978fc620ec38850958e6e1bfa849c5eb0d161bfa068c08701a142461298f70a11f0974846c25f1f7d422e04080a0a11307dc13b507f896241fa2ccc6bb0b31421e1f2848aa07f169c81f50859e1e14e42de85c10dfe1e3438650838d2a206283fc68d09de3c3c29c883520fd4206780853920ff1704386507d8dc2165429183cd09e916662d38598a0f31f8c29d45998b2a16642e586251f5a41e4109507b8f9220ba83cc1db0af941de1d483e6a0eb1afc2d686e10c421afc20584190b2941ce25c84e4817b096c05e82aea0e320bc37f506fa0620f1c275815b20db040c1778122a0d71a1c28e810920c141967d085389d1b1a348214e8387721e8402945b39d1a3a0c2798e0e8af716cc2bd4c9b8d7a14bc038806f00d61a6c25c8c9b1ea2104c83243c38c020f0c790506984b20aca333c7e30ccd41362ff904c8f5b0edc3d65067810a0322832c4eb0a3a03fc09c5063820e41860aa81389fe313bc7f8505f84820c7282ec2af0562095c10b505b804641660ad8122a0af09641975055810a034281fc601207d414e08181229edb17b47b647ad8f5a3bfa828c1fb05f5413e41a8fa11dfd41160b5904489df3e8439b84eea09b1a7c790504b810a032a824c629208f1ae439050458a763cbe7978560a08717c437f50418c021a9481fc3c51e41208e24c8822a07b17c4816903b9efa1bfa81cc0e7019d40de3df87e0a06b181438250338c4e3f52818c6050a821c0a817c0f1039d40b6259901d884214e27f7c54107913f8e34b86e29fb3108c29c47ad89921eb43ef4fb7820e04e27d8c4210a793dfe2f58fb69edb0edc2ba4f498d723d1e31387209e7b03940674f1b84921f1a246c5d909193c161d483ea9dff10847834e319c62152277ec1b702f11276020849c9bf31bcc7bf4d6f80864072663c2bd1e0910c600b843089df1bbc2774c9384763db2480c0311e8d15ee2b4857a91b31acc7f1483380923bfa411c60f1df9208621e8f3c903f159c78d481d826637e240dc03d11b120562b38c9284971be41254813808e331a408c24112011fee37887fa901f1af46b748078de63fba402c15506391fce37c8fb08fe31bc43f847e782b63d222bac5650ae9045e01581168b0f159c2c341f1805a07c20f9c02d03e507be01681ee877700bc1dd43b9805e0ee204dc0290135025e0148096813300a404c4131807a04c2097c03d025d046e015811a816b00ec05a40b9807602e205bc03b016d02ee01d80ba841700fc105420d807e0832104c03f04110ef601783bc823300ac08c43d780820f5a1ecc04107b10f5602083d487b701041ed47118de21c422c4c5670b111d1e41987468e672044399478590221e123a8c8110ea11d6e408875a8f8b20443e247b390221eca3d8c81d10091ea640e87a88f0720743c1476d903a1db23b2c81d0ec91e9640e87b08f331e943cc47758f4a1dd23e8c7f30fa11f263f987c88f8f204c7ec4791903e1e423d6c81f0f8d1e863d087ac8fb31e843ec47b58f421ed23d3c7e7100d1e3e3f3878e8f0f1f9c3c3477d8fce1df2398c8230e611dfe41187a68e9320843bf46679036199a3a3c8150ccd))) (q (q (ReplayFast.packedGroup 6 0x13c44f285570ab2062c2be81d111da27b481e89dd0e5a127c2fd84290c4e062c2788c91195619344ec8f91048604b41648e0f00ce04fa476c18b09e21cac4ec812d1c1e3f0c09f911902aa23b44eb51958dfe3df47ec51938042084a8c8c155027d074e2a081d29cbb15ac72e518f8ffa27928c6c1d11c1d3c4e3528f12a3171a7416a82faa3130dbc7c6518784760b228c2c25307320cba8c1c0f3059116962d286190c99460630d8fd4a2ff4164372517d87a640ac41c87bf08d145ee0958310a2f3152474951778e521c128bac16f1c7915f62be89ed0d121cbc2fc8704a2e71cbc382457d8d121a2c34789e913ae17dc2d8857d03f60d544dd51718e5e27b28b7c3c50f7945b61b789d8a11b1a148a5908d06693c563048f14a2d70efc1d94195870a06528b4c12d1c1d459e33c82faa2cb0b5479382fb02b604928b1c1fb0c0609da8b0c161205d457e7808f8ca2bb09fc13d81f704aa009a8adc6770dcd434e30190d2a1cb1bec87251598d1a1bfa8abc8a5040e20043cc8312a2ab16dc00a80728267008400d81331e091eae08187aa821704f4084c10b02121a1a8a9c07d01c202840518bf901921d7e214862b22790026004800108ce02dc1ea87b50ebd4546071819b0399453e3a48734a29b03e408d44638b96176422e445b88c6174422d445788ae11142f3514b85b6097419a47ab82b204923bec77d0f551da62c2820a8e931da43a4812f0412062c14080c8a293008400e817e892718ec31785e6891b12342494e21808200f471051478c421c9a3c7c7410f1e0ae28a2c37306ca0dac5a84007825e001c10451438cd219dc274514180d6075a392c629071e1c9289fc5cb0bb2117a89ec60921d544ee03781d6a27303a47005137a25a049434e8102a26b0fe43a151338ba2179413b444f887e113c2f351318a6e1a6c35d8686a25f11e40665029821a1a1a7d4c0f902313cae0ef82009cc30bc40914e578466084a729c4db0249369e08b8001012d33de34c857c991f04040924c7998f20f1a07dc0fb03060462641c07f014531fe045817898f316941f4420d861207641064c6d80ee02dc04c874d0ead31a608b9121026130d603384aa981313640924bf980fa03840654a65810203b405148f99fe63c1428b81371e551f5e11d82008fab08f40ff47c583561f0e0778f40878700dc7d443a38726031c1ca404d893e18742fd804d22690c9e5608355172d0a4e3548fbf09d507ce2dc8f8c809b187424f842903e6124402682410f463e4414b872d072507ce02685fb093e187436d865103e606fc1d141f3893e18742fd86db0ca21c6c0268429091e1cbc36a86c905260c9c37d8395225e10a424780490a9e2abc41983c303e61172193c4290bce0a3c193429384821f7414982130726078437d85e68f63035c73045a380f602da101c0d91b4d013636d86750ad619b4101849f0bf610a430e8651009a168c14b81bf09161cb419345a38c3a127c2fd82030ca201342b5912f048219d42b4856f0852123c899840708ba38c424f84290c3a123c2b586752266101c1f885a3092101362b5912f0ad215b42149131086a119447c804914ca124460487b108ba2abc20383c909e2144440884c5186600f40a4804d080a126e2008d30809b14a43eb87d50f4e1f140268051093632e41128d30809b16840268d308f6311942b5912f11f2299460482410ad215bc21a80eb1c622fe47a08c8d007e101411285a10f621f0c63e804d8936013c0268c3497f3325465c8cc317f608ac2008bf8986b230c06c8bf6981310d46948cbb1a7608942018c0917f3036424d87c30f621682532c6750cf615ac214848501ca0a5c53280c9155e01f422e48f98852123c24582970e360e62101c49f0bf610a430e8203091e122c38d81bf0db6194414b83988747039414b8cf71add080e2c1849f0bf610a430e8049074613c4557845908ba40a4397872d0db61b5436487bd0ca244bc72985e7226e23e40f9c429092206f40d58c830cfa03ac120854709d63dac1f881f304de0bcc10141f382b60c741708c7f1cae30d46368c7918d22fe4647803d029200bc2b981d903e603643be8740a26f33dc2ac84909ca710a42c184f1155e117489782410ada15bc1f58e3107e244dc24285590b4706f40d58c8118fa31ac63b8c8d1ca6319c6198bf7007e00bc2b9814901b21d043d385a2a26f160c2148491052e0c9a814c5fb093e10a42c183a309e22abc22e861d226e40a436d828f0ca144de0759134a05317ec24f84290b060e8c2788aaf08ba187436d8651048240a289ac6db0ca13c167f9851a955f101c7824a6584820124214913107be0f7403981550a3619bc34286810972299455783c908b940a613582c883df07640f74e3184de07fa568c339069a0d3c4e04aaf9ea6179c248826b0f45299602485690afa3d4c2f3868703ba12440438ff287471cbc39686db0daa1b241d143c39e420f0c78247a3852e039416443a3893e18742fd8651056a160c1b08315064e0afc1618a6507860f741d183550f462b448148acc8f4717ac2f98acc87470d845e08fb5107a1e8c1d14a6588520c9c14b8491051e090402491311ed62044039831b14ca0e542a78f0507d6117400f80a095570d5419f8351155929962148491009244c437d83890bce15b42b785690d061a041f581ff0a22) (ReplayFast.packedGroup 6 0x10a469992a185224a7e0728d6e8873107c21c4f3788120fa2158c15903990aa615885db05511dd60ca8775107a3cda94bd29708b120b67cb8f0307521a1c16d80268af320b43fb8578a53b15b42b483c8a53701fc0505299813a095404752978c12028422d45958c32165294ac6190ca1046607c81189f5305147d4462387ce188c1f55029821e40a2949c07725253c4e3008f12a37f01b48df529381aa0262948c26d0bcd4a3e22780a2a51b0064008815d082a01ca945c40b00e54a260d281cea50b1aec2ca52018892028a3ecc0ed240109fe3ec928484eb09d42e9827e8527006c00c801100420a4a943c6cd0d0d4a162798528a507006c0505277830649da940c413079149fe20683eaa4fb114c051527b81d2028a93cc4110a6d49de03c8098a47b1b042a6923ca3ff09140394119828a04648ff5275846e0c72884c199221149ce03b80d5016d49c62d885f70c9d49be084813aa4db102c1f3526b820e04f2934c07d01c2028a933cbf9071247ba932c23f1ea1498e03f8900981304046045135808244d2930c69d05aa13e292fc011003201ca92ec00f002e01ca92cd25902490bd6081812485db0bd41768686a48b06c49224da78e9a369a1d5c3ab078d496e09192599ede040a92bc6bd0d760faa741c041074e3a0a92ac2ed0401188e3118596a4a7043c0bf52518102020c2f352458a0249128d5c2332355493e23380b68b4706342d1474580561d12926c02b029a10043a2524b874e16141eb52498366419a729c1011ca5491e03b84370135476e2fe91daa48b055c884524381c20282920c03101d201ca23ac47508fa179a91fc3f3074e0f541dc877f0f5d48f63138726a4770e3c10950338a9a40ca240c481090e179a148c2910536179a21fc4f302610296076843f0106029291cc265013548de206858f1dcd30260ae8c089e6701ac7995235897214b434d84ea8233448408c5233895617ec2305231810e0a440664f3581e63cd2917c27704fa03ac051522d8bbe15a42b78c97014601a4075820104ed48ae2798c4ca4530e240bf522582ba1b9a904c0851f2d325e2ef9224983b482464b82e91839489e303866d22e5489613e87d704f5488e172814b022d48860a291ff81f204ba1fdd1fd1a260fec69847c1a3fe1f04653521f85d207ba3a2c7450ece046290ec0e1243701f40645219806a00c413e47d78ad215bc3eb521780de450290ac0df01ae301a909c1d718e13fbe7f783c6a423054407f8124a41f03bc906c15903ad482e0d482b2a4130b941718c18a40f0564902c0e903ad480e63883a118dd480622680a2a3ff08ac1128c94a3fb100c1ff8d0aa3f71d0c39f874f1b4f1d8c6d351f989be114c1e551f7805600bc61051f5802e015c05151f385e6472a8f8c03f00762fea8f7c07d019921562058854a3db068c0e651eb8202049a8f4cf5900b247028d9c1512365472e2b4856f2395479e2b98c76a3cb03341c981c0a3c719d4340856b0ada147428d847707d147860608490a3bf15a42b7823f04014776259853aa3b70b1c3294f618ad215b41e490311ec147662b4856d09aa0f223d3c7a70e8121562b5856d09fa0faa428c85110aa01ca8ebc84b109a01ca8eac447081e0f1a8e9c2c5048a193a8e8c1b702f5473e1848c32a38300cc8e051cd82b604a23d0c0530f420ef24c5cc970ae633a24bdc5b50c9924fe33a866d082e262a3e7c6750baa1774340856b008a010c024897b0a4212544ae87cf127d472e11e8200a3930afc1c951c79a3e34dc2798c48a38b0afc327449d88ce12728e1c24506394706080807f1f2d46fe03481d6a37b136489651bb884614f28dcc72b1fad434e35390d2a36f172c2e982aea36b078c16f51b381fe048a8d8c3a90791143628685150d0d46be11b8216a35b03fc0a8813ca357076c0fe50318d4240c28d1c0eb0141466616d825d065d3c862c0823f1e41465e304827ca31f05747ac511981d603cc22e50f58d921b5434350bf81e242fa86ac5fb212b12a4835c0e908bd3f0e07190668c6f190c31b85e693d7011402181ca91db1cbc74b45e991da27bc4f585e92232278a4f5c5e91f86278a4ebc0ef1c0126ee259853e91db23b430d89bb0d723ef24ddc1d10e5a3a5a2f4c5e913ae326c83545e9a32e27bc64d89ed212a27842f488251f9e3c047f289eb1d5e463c4ef45e98afa43d48ac89e90bd216c44dd50958d7a0b548cb89ef193627b42be86fb23421f944f585691fca27a441a85eb212926ee2be915921ea17cc4f490d51375465e476872d2301326e2fc872f221923b664d86fb11da278c8cb82d50d3a213442586bd2345465e4eb9197235626ec1ad9198a3071f7440691a7046a460a8d5d19720d646a634b90faa34f18642d4864ca34743948d190e0a32f45c464d919705aa0d544dd82531ee2469619a91a3836e0e628d0c56b0d861f928cfc4eb08a613a28cbc9d70e5e41ae1a889ec99371cb447689e30aa21b040e8854d10961bec6489197097214b464d8e550d361a1c370906b05aa0b742d48f7520b213aa8cbce93232e151a8cdc5f921e11f9625c87e491db23b44cf919b13de46761c680558e5a01528cdcfc3223344648ccc9ed232f17e488651198afa2794842c6af096642127e1c6af0afa2794259908522e1195e25991948cab195c2e5865491b3159c46c48ed8316)) (q (ReplayFast.packedGroup 6 0x128c03953958bb609ea9c9c5fd04f107ce0f986fea60317f413d458b8c1a162a2decfa10e6e16f4980539186fe446a81dd03b0ff94e3e9b0938d94420cfc52b538b8afe4c1c32953898d821a1a9c3c5f90e561c0a868c249056e43429c2c03500660c029c1c3732235413e8278710a5e7413c979537ba6f62b541ab89cc9f3b3e7477f466182de198429d53818a8a1c229bfc7e31dfd4dae9b58b2306a22e5a9b0c357067a2e5a193d361064d4df6074901ea5ff093c2fe82bf25fd4d769ae8b39069e295a9bdc35506a6295a9bcc2070b15437640c8fa121b94dde30e849f0ca14dd684b87faa6e7031c6995345893e4d14873515fa2be20929b8cf2d1fb14dbe1b98afea6db07240e2808501994dae19f833916714da630f8fd0a5bb187c96e5367881a14629b2c51b0a3212fc1f44b13a3de070a1b2c36516254d8e9518caa84af146c28c867d0d02130425f804904ad4d8619f833b15a94d7e0b58e3ca6bb0d5c9adc35113fd3ef636085511f79095e12b85e6a1cf17ec24f90e6a6b30ec41f35357893e10a422e535583821c6c0e1512381f205148915323a56e4c8a6b5c1891ad54d4e0b081d4a6a30e2c82b50eb8c0e489c87547278d8218a42a887268b0300dc01a8580a69f038c6b74727871e1c9a3d6c4b10f594d3602b8026816702cc6d8534b8c3e0e629a4c67d0d024ab29a3c35106ae281a9a2d243091d47ee06e91fa96bf05bc0b48a5296232d7c1b58b10a6871a640fe515b8cde456a9a0c1831ae54cfe08a88eea67b09641c48332a6770d5c4ea533985aa4bd299bc6710cf21b9a2cdc0470092166a99ac5e504f11e1610487850edd085603882148877108421d5333873e39da891d123025d2c9e5cd90d3164d4cc61ab8a24a65f040c0934789804600943c4425784b6095c013532d9fee2362995c4c71d114ca603f817ea64f006c0925325833a0732991d02902fd2a660b68a9883cf0b5c0f35321867a29420f3c25103cd4c7e01a803104e94c7619e833b13a5439e214845e8d4f1a9c873531b873a39da98cc2110e271b0c389531780da019c16453159bca390c0c18d7ca6270904164531182b6323a987c34f14e54c3612990d69c8b108c29f4de786a629a26bfc259066511566f38e45030635fa221c44308aa179a889c38b22254c2e35e851aa6134944051522fa45e01fc13e530781d602a2982c5cb0bb211626f5cdeb06a60d3c55b45978b4e1aec2cb4f9b803e3e6a724c38925cd37ae503834d13a9360e6f58e490306360a981c04907c6009a766c0ed25353b267668deb098e3b22980c4b10a7d4bfe13d926921d94bf60228043039113fe27f8f3b0a414bee22d845f006e3e7a790c6f30962205a0fec5811e4207f297cc2bf1f153f4e1ba8fd2a5ef17ec30e84291a66122c92191b108b94bd612c8389066d4bce1ba8710a5e33e54259906510694bbe03f80a6a5db0b5497681011e4e1f5417e52ed85aa45940ff806d047a049417e52eb811a05e2974c5fd0ca51e5e12682cf040e0c3c145878b0f2d459e3349166a11309448444b7f96fe0da41b18b5696ff2dfc1b78b44a5cf09647b845c38b863e32857c421215e424a0f3c1f703cd4b960b58f98a5c717f4970c25304ed4b7e96d914a906320c43ee52dd849e17f42f352db803a00840bc4fe98c0e094c7f451558b6a4552898c56b226123e62a788f8a1c31bec870510f8df6443a741c3f31d053fd637d8ff4a02f012480b4df9884237e2963c405258d132634684c8a4c31bec930522d8b9a48b2004c0d9001104ce0308132a1b303fc86c517d8c2645f28abc6b522ad1eb634887aca037011480d523981b648e2927c0d9249d492e1ff924a887f052421f524781b2491a90fc19f039d087e10f921ea3a717f48e94c6d81aa31b23b4c2250ed14b4e0ab92d2a59b10349665299885a4a62149c11f0525499e0709266a4ab08f492a4e5382ba394a0f7c21f03dd325e2e68c9691b3183c46c45a58bee1692718c23b1c611ec606c87b08407037c101503f8d3240fa40fc6ad103d207635e881c9037051440d48158d5a2052125c6c10495204e11a88128fe7186c3f947e780661f9a4edc5e913b5490e03e9242a363101c8d851ef81c247ba8ecc41123b1451e35f914683a718140e95077880e41da238c40908e11bb62e786ec9eef076c7bb4f75880e3dd27b3c0351ecd4ace16c92b29e731cac79c50ef857e43ba953c6b9254d43ee2d890d28d471a8c39590faa5b31cbc8d452d78b62193296acf2d1f19403e120900ea5a7141c09e477d902e1e4c18742f782b604a417b82f48aff03b405443bd8d4a15fa0f8c3ff0ae6028c050843504c20ef43be81f089c7102423b83ec89a7134c2718686a46300f40a48742a1bf07f486f81fe83e308942b981d903e1406607280cd24624062968c54f0a314b3e12d82a520314b362c783e8a597039c23d81b520954b2630e86510ba21242963c231258b053c3a152c38bfa1942960c1250252006c92f81f901414afe075929aa57b03b42268c82a51b05749468124a577172c2ed8276a57303c47004f3584863cd295bc08d0116179a95ac08d086548060769200a5670b5c01352b181e612aa72bc1db1cad4abe23d80e709554ab630e8429255717ec2f3501b82a6406a954c6c10d554a9e3968fd6a1371bec84d52a58c520e3c39152a38bf6) (ReplayFast.packedGroup 6 0x2a1c48f843b150e28942b18b7b106a3e844904b2786ea3c5a38acb8f0e2a2e1c2b18b7b172a1494257843b164e2a1a38acb95171e2d345ba9331173e158c5bd87fd1f9e1fa438a86971e5240d45b44715a6621c525a6d331173e1ca48194b27a08a2892490d0e9171d247e87c8b4c8ac7158c5c748278d7a1b9a2b1c56317422c9c5b4843b150e0dd44138b9f0e5e28940bd81d126bd209e7c791030e221f8c32f901c8ac71cb435c869b164e2da45ca891f1242186c2bd8b9b0ac62e7c2fc8b95164e2da4490891f0d361ae430d857b1736158c3828b9e8af717dc2d892711d6615ec3268ffd0dc5158e2f8868b0ac640f424c8d8e8ac71a2c37f88270ac53e662968556964f10ec5438a2502d605ec0e88e370a822c9a39ec73d1f3243347e687e30cb216e48384df9882e47fa6c7cb8720662dd221dc43b17292c0e30992f0958b17d404a8df8887710ec5c391b927f62dd4562855317422e3c357902d0fc620ec9688710958b4fec5ba861d276e17e48dc843508762e1c9fe872f17421abc5c7902d08424bc43f1861510762c0c38880c706c2402c5628a252716363a9ffc55327fb1ae43948f469e93154c7a453fb88762e1c8dc8b8f205a3f3c3f48f28a3732da49db81d323723c047e7843b170e2dec5c787fd100e2dd42e08f9517424dce2a992a6a3734edc5b481d308762e1c5bd85250fd21582593c357173d10ee5ca8b8f27fa2dec9b98b27173e1af48dc8ba108761ff43f1883b27f54ff69b98b27173e1af48dc8ba108762d34358870d10761ce438485411e522da2384c6970bf21c228dcc55123712c9e21d850d17422c9c4128f0127f71c343588b4c964f424c1aa8b9b158a16c4593835d14494dce9b993b7a6622e7a9b9d3730e5e17e43508704a6e74dcc5c75397859a1a5440b537396f62dd42a7843b276e4fec5a6870b06de4e5c5cf93fd26e62c0a9fec28107261cbc77253b796f62da45a68b750a9e10ec9db93fba54e2e829dbc6b11f394e5e7e684ef106946263589188a5a30dbc5a64783897214b428d47158e522e7a21dc43b160618545d0850d8aa24a9a21dcb8f0a1a452438a850d02ce1c9c5d0861316ea031c2a78d3316d2182c2e08b4d042e1ac43c1849708760acc29e8361212d1e0e38a82170e4e2e843098b75018e153c30584910bca4edc15f8a2506a62b1238ac50d02ce1c9c5d0861316ea031c2a78d3316d2182c2e082c10f06125c21d82af06c22e3c29e8fa1106a1fc45a6443b82ce17042dc824f158a2e3c51280950a7a1edc21d450d8e4e2e843098b750a9e182c5a6850d0e2a1e0e16080c709224b242f28239276d14363938ba10c262dd42a780c7169a1ac4490891f0c160dbc5c78d3316d214340e1878307ba4b4403980f1058612442e886530e223e3c3978b9ea5a3031c2a781c30e4e2e845a686b106de2e3c0b0904f16f612e498547838a9e4b44246841502c21294039450d8e4e2e843098b75018e153c48f8921026a143424684a5272d143609b81350e4e2e843098b750a9e031c490891f0c160f743c1807309220b0c2e885e10bca17747dc92c90ca64edc0f186d10a191e0e5a68715892e2e543938ba10d620dbc38a87108edb17e42fd8b6a851b08d40f0828d0425001e3b68783000d4fe603b80b4a7ef039494f861d019d4fd609f81390d7a04229f9c411006e010c072900ea7e305647ac53ef869e298a9f6d34716854fae214849f08b14fa616a86fb04b2392419a92b702f14f9e05392ef04be0cd2832c42120c91dc600d80670245199e379902d0966199a399c63524a105c6399877102e14f962fd92f50d063ebc9b44fdd893e18747ee509f84b2427a9f1c4b31fb14ebe30f824f057e4ebc13d53e1867a0cec4ea53df81f21d123e3c4210f8d474e16291d2a6d31bec9b4531d867e4c72004c3f5001104ce02c8132a6af1abc9da458b8d5a162a92ac5fb26ad43ae37b90ea9edb1a447b645778bde15da0efc1df24a9453e01f914ea0df19e4837482d809220b29eec5fb0c9d4f4e2f693d2a7b7105425553d9893e122a2ffc1e1043516062ff8580a7af037446153d583f209da9e9c3b708713cc60638f308873126421c4c6981f231a29e8c33d067e298a9e7c2bf05591fd63fa86fea79b0afc96153cb84a2084a9e4c33d067228129e3c3a9078d171e3cd8fa10b8d4f1615f8650a7871d947d4520b8356482a8e2c5fd0c3e47129e0c0c101e94ef630e848ea1c7187487146a98d52139427483c12779171e2e3853ea0070b3c37a84b12005457e37b915ea77f0e4c0e35371a6e24ed29dec12100e54eee1da84eca1e3181c87853b78c564eda7fccf750a3920f6127861f057e0aaa3cecff9107a1e743f184b31f1a170429f53b98c3e0ab29dbc0c705594ed63098f8ca767093c15653b18ba2176432753afa4d20ab29d6c1871aed4eae12982c883e712c40f9515f8c5643aa6a3c61d26c516fe2fe864e8b77150c6a341f383e616ec2df915f0dfd4ea62ec82ac96472b041ad8b22a74f06d488e516585aa0c0408091648e8f15943a39092a74b011402181c0a3a708f495d91d2a74701a405f905ca74304240a05003a006437441b85bf10314e7e11c821883e71bbc40b8819106a20ac0f9539d8c2a4e6e3fd8f2d1f294e6695b817ea1bb1bcc386883721ba20d297bc49f25ed49ee03f927aa72f)))) (q (q (q (ReplayFast.packedGroup 6 0xd4c5544acb8bbe17341aa8aa904fa2b2ca094a2f898a0edc0ad872f0bbe1a0c6479410876f1cbc5da839d0d021a0c2b4866d09d60edc1808a2f16622c2c64c8c2105d24fb2585c57316152cc65e5835116792c2e65084c7183128be5dc835116610ede3408bb50cda13ac397839d0f8a17742b485cd0ad615bc79f91cb047a0b840ff8d250c9638c415f83fb08ba0edc5db8b5716162e9410391a519710ede2ee85cd08ba34145e88f9318420edc5178357174d3e4e13091f7031228bc65a8d0d1a1600fc112814d23f528be340866d09d615a45174bd197b62f8c2638bd09a4b1cbc2b78569047a07fc8e5831b006a1f142ea85df0d061734328827b01da255c8388073066a01fca0a4d058ad2337e9988bca976b1f142ea85cd0dba2ed420a864c976b058c1ce87c50baa17342b5856f0ada19b436e864d0c9e1c1412080f3042e497c92e8015004e1e644cb87f5998a1614692439d8f8a354c36e87c5073a1fd40358bb4994f500c97a4bb5a03e3232554d33b15bd0e763e285d50bbe17342b58069047a090411b8ca719be330c13b826315762b741ce8207191a34145548f9305591fd63fa856b0ade085c3e28cc315962ed40af8c8c976b24a418e4acb8baa177c2b58043279e2342494c5cd0bbe48642ea8073058e4b0c9fd82768feb509c2ee86810bbe1a0c2e6866d0fea056c18e892909ca41c419a89571ed647042a484a908b9255ea0e899a925341c42ef86830ad215bc33694228feb1f142b7856903fe329c2b58217198634ec68986810cda30bc27584c7176a255c4aa8acb125207b45858b31063601cc16187f4a84f1f143978d5291a3243c4cb820711a150965e6835714c1508e976833497d72fac646540382e6500aa10c1012239500e0ba8f9695572aaca01541d86ae220aa04c5df0b9a09dca048bb906aa2b2aa04c5d50bbe1a0c1498f9720e20cbc19a8175010a0ab41cc5313a62633528d2ccb5086e2f5a8aac5df0d0646941c95013836e0cd2494cbb7040e2d5a3e2c9290db615ac2b78245042e17542ef87c505560acc07290131e823242809c5d50bbe32449058d4e8f8b24a42ef85d50ad615bc12282170f8a192415680e720263e4e0d38f408f8b1b6c648940d0f8a353a537caf306da29ba494c2450db6507418e91551252404a467c5df0d0615bc2b688cf15e623441b18b071f260cda8aac6db048a0e4c1cc941d063a404c0ce901f261a5022809c6db192124a636d85d50b9a24a4813865292530c6c36d85cd202603bc913909122aa266c19f8928a83f1b6c12286750cda313ca06541d82be3242a0dc0eb24ba0282517ca5d148a0edc51754198ad215bc94254178bba15a42e6856d1fde117c1e347f58baa17343288cdf0ad215bc03480ed03fe1fd2a0ac06b094e028aa09c5df0d064704a08c33520e1503e8cf83c6a81b17542e686510db6194aa05c247117950262ea85cd202603c4329540797aa31bc1328c66a69b15bc2b6805f26990b8e63382e318e15016031805f0591500e56f833b174550061da84eaa7fb19d433686e70c8a1b929fdc0350bbe173413d81f901da01ca9ecc449078d4ede2b5856d0a0a0faa64acc950ae632d29c5c4db25154cfe0a981cca66315a41ab8a5ca3cf117c075900e97d7479c63347f5994e09945f545758fea15d2996c0e100e54c4e60d84c7199d4b5611c8faaa5a3075c63752b18cea1a04341867b0cda068c0ce900c9e0f15ac2b68f06a517104494e5285847607fa932cca30ae6343a904c5dd0d0215a42e6856d0cda103c208845f09d20f2a8ffc465019d47860839208a3734cfc44051598ba6176c32750e58d3a4e14872501381de4c4a6efc4152025162e7f28f870b1525be0198035116225bc4a788e103da04543978dde86b70d6c1af8850a24f14b437048d990461eec46c51038b6a16dc03950f99dea37242338ef08cb73e8439b901d0cb6410a7f0c61d0092010c2148fe08d7f20d439b90928c43188435f859aa1e73a542c28e80a1df16a49425083806a4992405c6b106de202a290c0450092148227fc67909fd3e261488d6e9003028c05485fd24a11e66024928a8e77185c16783630d6e081c2f688010e761e647c2cf891f09305621484490752123a3cec423100e30542f6477d8ade086c65f45c7859a1a5418b877c8b87032483390c8864b12cc3ce85c7064a20d42e14e45896639127c1c40907d517b63598f828b9312c4841441f8aca17b420f85c8a1d31a7472b8213046e0bea84bc23f03fd3e0e3078f82a0a3049c8f591269e2b1ac486646a7a61a0b5435390511e2a4c42840c07f004d41ee84b853c8393071404281c8a0e34f4451483571745411634e803500660bfa801c4a123c13ff634e82fb05ee0c02533ca6706a626927a3c42927b13d161298f449e5b39dc78bce930e363a3a783c40d07d12e6e2b28b9a9d6717f48774e8d8bd640ea6c7c26b23452e8632692b10c9d13261db8e8d20f613225cfcfcf210124863fe8f2d12412e6e2f78f1a972b0dbc3f84b8f86e643ca5c3c5eb22b12dee78387e322052dd62fe92bb0ca52da63589002969b1abc83f446d88da3bfa581c5531e8d2a1e99687e0944b17ec9b4446da06e11b2490c6130e191fee96a87fa923f108c581419786e2065a3d3c69b0dc91c5634c861b0d7215ea2b1c7a70b4110ee38a8ba10876) (ReplayFast.packedGroup 6 0xac1868209244207640c78c9918ae344401a8a2f25962d0439f47a384820a5c18e87a3072249249864b2b88020fec36f8d0c8faf17542e687d7176a2cac3284bb7834a07425dad02718ed1f5e68a8155196a00fc01586db0fae344c36e82251a1a053439f8bb50c96342a5dac0dd01b231dc5ed8c0503423d0a5d3c2251656344a5d2c18b03aa31da5b3cf4118ed1f0e0c587c318ed2d8e01f82250e7d2cae36d8d14945f15bc2b4823d03fe17545178d130db619248ed8d0b21062caa517ca2f23fa0fe407987991a112d5e5ab83150cea19b44eb86e696bf05843734b578c8e34525a0c0dd1a152cae1fa8d088faf1f5c3238d128faf0fc451783f9276e342217ec6830cda0bf43eb4ae580fa468a55dd0171a11243e1598b3d055d233e1b78ae4873b17542ef8043008e0aca158c2b1121e233c1ce8abb06c62cac1a88ba2919f0ac41b085df0d060cba1cec90f05620dac1ce82b106c2233c537439d85620d842ea85df0ad60e7479f82ab057e50621cec39d0d0619b417d4b1d86da0d8c5454abb8e5e243c1588abb060a0e7c6628b3d19c12aee397839d19e9243e58e8b671682243c57982bf06aa2aea58ecb4116ae191c3368b41244e506455d856916c60e743418ca9192207b458e920f05fd2d5e5ab82b1073a0e6c6794b57873a19d4336859d0e5e1b8a5a0c5d50ad60ac42b783610bbe243c57982ab042e01b403492d1073a0ac42b585d506c2177c4878af3055615bc10b806d00d20e7c909490f921a243c15883610bbe1a0c8a28371066e500c53e42b196ae0ac42e6866d0e0a2d025abc72f05622d065b3835714292cf62b5856f046a085a585cb0b008e17542ef8389202a2c2a598c54719092c2e3418ca695bb4e2c3734acba08a23ba55bcc51155730cc0c68bf6953300cc2b7856d010a0404013499796be2a644dc49958b9a00524abc56b0ade234611c821685630ac446892271bd523469a393ef16851f1661c8c4d0b0a310a158c66d073a1a0c17d85690ade0ac402d81ff244e255a158c6830f8a177c158833511a21bf483848d18d06177c3e282b1066a15ac336839d05f63cfc2ea8995160e2e8c913941924060ab415581a707290ac646882b1132b4f8491393d085630e7434190450bbe0ac4583832f28060e62158c39d0d06411433682fd02023e5c042856b05f63cfc2ea85df055a0acca0c82bd244e2e8c1c490d90562263e63891cf18d523461ce86830cda0bf48e0835706aa27bc75989d48f8b15ac2b78281043623441c98cb1040e1f1419f833b179a489c56e48d18bbe1a0c468833492f34c5c7b948d18ad615bc140821b11a232c41cc819d18d523464bc8281073a15ac4688207132a500c1cc8ce5061231cc61e8153200125e6140856b12f223441038995131e500c1cc8c7319963f0c1428c00931f0a041ce85df0d060cdc1cc898f19920c2461d81a318dd263e34185df066e15ac103839d050a0adc56e930d16820c5c5ff81bf19dd25e62b5856f0502086c65883990ad615bc140821b18d606ac65f49698a5a44b2494d1c100ae4a6a3e2c43b040e2c1a224c06f00e20c721cec449073a1f1433a866d125211241ce872f1ec125360af831d00d2407a494c4110e5e1b82224c39d076e1f142b5894d179a11240358407203e126a327c9971a31126e4c78c7a88931f141ce894d1336193c2b58bcd076e24a43e080370baa15a42e6856d253a0f1c21a84491552137c229849b0ca220446408c7d131e25e455b84651ee911262b4856d073a0f1c94e87c5129a266c3278929006e175434085df0b9a19b4274815b1db225a43288449095209e40398adf06320d345a149698c962aaa327c0370ad215b48ec8411078e17542ee85cd0c9e479c328494d8f8a17542e68969129a1b74326494d8ad215b41ce896908220f1c4a680370f8a193e2ea85cd0952403c36e864e92d325341db87c512521f041ce80370baa15a42e6856b0ada25a42038f7523620f1c2328435093e1944408849b19022aac26f845318fa2ade6338c6b005a00fc60b8bd5029a4f5a555c2410bba1a042e6866d08be13a40758f6a8937126c20284031a51126e24d8d3a92d325a42b5942492d325341ce83b70f8a15a42b689691556265c20783c70952407c4c74aab876e1f141ce85d50b9a125c3288aab00de3dcc4c74aab806e20444c74aa98ad215b48ea49979a62161465c498f98d616146464969873a25a494e806b203e31ea4b4c929193a0e743e285d50bbe15a42e6856d12d201c41208319078e1944668844904f22f7c1328351156d25a63e2894d073a00dc34085690ada19b44b483c712f2111c254902292f317542e68651102231ea4b4c39d0782152468e494d873a0edc3e286750d0215a42b5856d00ba0114024898f132e0f1c2f5868b0fea1b7428e8fe112d2253432b89788feb1fd46a94929847a15bc2b481ff244e472c0f4839d076a0edc3e285d50b9a15ac18d8aa90af2266c5e68b671252103c32882bf162a081c1b58cb122aa32fa2bcc5eb0d1615e48494aa98ade15a411e81ff244e337a517c3ff080a34321dbc56b0ade46ba1cec7c50cea19b45da86e10bbe1a0c2e6872f076e056c8f9839d063a09047ab8277066a2aaa1cec3b723e628bc019872f176a0e742b5856f0632085c6828c951596266c5e68b672812081c58a8a63057e)) (q (ReplayFast.packedGroup 6 0x2e945d49125034a2f9c0c18c2a97532cfc8ec86750d02145c5db851c967f2aa401b85d50bba1a0434185690ad601247ba8aaf23623f9c24884df0a220442463cbd301aa00a40058ba51552316c8ec8c5d007602ac01b86750baa177434086830cf619b42478c5908ce2cfc5d4851d201a231c6184ba98bba002c55485d5091e00dc0228fe7175204dc0e84ba998c606942ab4b3f98b22aa462d91d918ba100433a86810ad215ac2b684df07964a04908843518ca1474618814909e62ea459f8baa974b2aec8a085dd0ad217342b683c708be03c47008681253a19b427485cd0bba15a42b683c70f5e117a55dc0370d0215a42b6806f00da01640338161253a2aec1e34b2b8bbe177404780370cea1a04341867b0ad217342b5856f0ada19b40248407155e3f9c1e3845f094211dc59581cf026e23e49c5900c965705840994a7f8156002c2ea85dd0ad215ac2b680e9127629fc7ba8407155e12441e3854f10aa114c5d781ce94ff002c5d283f117a2002c07485690ada29fc229913b078d29fe0748e010bba24ec2ea80ab091e2cac0748a7f03ae2ebe01b868100de01b402c929d15771aa4340866d078213a40ac925f024529fe34080e90ad215b433683cb078e02a405184e900de01c4209801b02464c3462f8abb0cea1a045d7816d02d614740d28a7e975f34d455d816d02d62dbc53f84f3034a311a55dcd430ad615bc55d8bae97a32f4400547d581d21f525e8c0e91a7e1f5622987d4965715a42b68bd1165624ec2298d2a97a315ac2328f7508ce2e965d284531a392ed680f86e6974b15a42b68b2b878e01bc902493b8ad215b420793d887e32cac1f88bb51276002c5d28d3e9277002c2ee86810ad217342b6866d1276482494e83c709d24ae422f493b8156002c2ea85dd0ad62aa42488f7512762f3669684671a3d24ee00591d90ad63dd434086750a2e2ee48e3893b1a9d15d634585749277002c01b893a8aeb17ac2ba493b92761cbc0e88bad28060cfc5b74bb982a644225dac3f119112e962b4856d00fe114c85b927c96af2aa464243f19656002c340866d07e2103c554929d09d232140cf916087e33fac1f84a8f8cea19b41218647189e016480043f180160fc48ec8c8487e32cac60b80ab001617542ee86810ad215b433683f1091e101c8d883c7233e2d5a1f8cc7d19022cac547800b0cea1a042b5866d1eea31ec2338ba507e2041c28e8c3309e62eac5d3849b076e1b9a5d3c6810ad215b43368413281e4a025d2cb2b16cf305c5abc18917a92d062788556967f167c4614b2b8016040459584df16822d5c5b38c84951f31f464080ab0baa17740228049151e30cc2478b3f18f52d9e0808b2b09be17742b485cd0ada05640cf8b67078e3d0c22f4b6782b2067c8594b5782022cac26f8d3e9683040459584df16821ebc6444b41990a05640cf902e96574a7403781249577161410b8cbc951f19d43408045009214723e1c04321b506ee226854a8017002c61087c31a2a17742e681bb1a1e152422e800b151e30820ddc72903752a6699380a083773454687872f1a22002c61085dd0b9a28bc2a481bb08ba2a3e9038c76837700cc2b5856d094e127c226855b0aaa0fa40dd91e3008a03fc0d88fe6945f13642a341bb8cea1a042ad855503761472401c2e123651f5e226857e8fab02a491385488f8731dc3d7c159204916860218a988af307a42bc43d98ad615b47c1400b98ee0f64667800b19d216840e881ab1a211de60ce81d08b430e7c67c43d980160f6467443f18ade15b4018908087b32d5c63b43d1846a082614a8faa8227081c426400b98ee409c00540ad852e492204bc6490c963b62005cc77203e044c66783b7196a002c3bc80ad0e9a03a40718bdb180a082403b80970306315c0e8819f1a210f3e0af93248557038c7a042098ad215bc13082650faa3262089d02118ed02b668585690ade037c06c80dd199e30145ed8e3115ca3264130821e80170edc089802b196a00fc3eb8c41028a2e9c155873f0016342c06e83d117b5002e0058cb50fae31040a28ba7005600fc155873f01a603e41e7828101a61dac3d784150812105c6868d091a2610fc2798585031602b41ed91ff1809002e65a87d7188205145d3802b007e0aac39f80d3022608245ed83d10016342a1e8c6830ad215bc06f8ccf18ee0904718815f1e99002e3eb82ab188232d43c087af079e105420484171a1a342468984f30ed2161400583d8879f1f5c620876b01f219d4341867b0ad619b41e78d0d23c6405c6848a2f087d0f3e65a87d718822e9c3b582ab100619d4341867b0ad619b436f8d13079e13c480b8d090b0a16821e7c163174a206a155c56b0ada0fc415583cf0dbe344c1fc8d0907d211dc68843cf87e219d4341867b0ad619b41e88d0c841332d43eb8c41028a2e9c01f802b079e08240af8c7687a30fdc8f18aba879f034c39f82ab01e231da155cb2b1a15082665a87d7188205145d380f9007e1dac01585d50bbe082466787c3180a0f3c67c82ab061a48840c5818f20ce315a1e7c7c3180a036c39f83f10ed619d4341867b0ad619b4517813109e2405c6888d09037e0fd41e883cf1a1611ec5474a2f83162d9a3e1c0db0eae2e949fc42098eae082460280d50f864fe2104c20919f21e8c0df8d10841332d43eb8c41028a2e9c01f87810ed6) (ReplayFast.packedGroup 6 0x19b41ed87d509d10f6e8ec85dd0b9a15a42b68411078e44e422f421d80161ebc55480f10d0219b470084e883d715ac2328f75006e15a42b68c7b08ce31f4644840f155224ec94e83c717aa131421a92930e9e1d943e981eb271632041fb821d186613cc0a48528843b02ac02280ff1fce06c486c41eb898a19d42ea86810cda305c2748fa9186614049228c5101f615542ab814b037a31c436e872281330fc4005809903d631ec10e85690ada101c1e391b10ad62abc7ba80ab0baa1774248851118660f6c2cfc45319090f6e21a84c50bba17345ea845f2526137c3a793c3182d087663d856b1eea11dc64441eb801615a42b681eb081e2aa4078893b078e10d410e8bdf0eae31b210ec40f0ad63dd4557929d127603c455480ab118e2cac0cc852d23c507ae055800b006e19d42ea85dd0d021a0c33d856b0cda08742cf80491eea2abc0f5849110aa14445d383da8b3f02ac2ea85dd0ad2123c51b85dd0baa02ac24785690ada002c10e8413250200dc33a868110c6167ca0f864f02a60584750880f0e5a28cc2aa91c68c9f002c20988630b3a4904a0b8bda8b3f02ac2ea85df048608e46688cb7055a0a144ef421d8baa173410e8159076f3dcc328421d976e02ac3278c251a4615a42b6821d17be00ac1db84030bba1754055848f01b200ec2b485cd0ad610d422f929323b228e451b874f1a36167c0a687428c9f00dc33a85d50bba1a04341867b0ad215ac2b6866d00923dd42038aaf236212441e388550a22467c1edcfeb20190ede05585d50bba1a042b4856b0ada19b468c8f75080e2abc8d88491078e131442a8511086a31140f58c27233e3ea45f087670ea24a4a0f5c5d50bba15ac7ba8491155e153c2b4856d080e0f1c8d885cd09be41ac463409987e202ac00580370cea17542ee85cd0cda0f340f583b701320f6c247864f2716218c3738651242e2042327c09907b634c41fc85dd079a1754055848f0bbe15ac3a28cfd0e962cf43278cb905660a24584474b8baa17343284745984e17742ea80ab091e15ac2b787451026193c51c4745805634c401d80ab19a648541178abb151e34a40a687430e9e2ea43a58745188a03dc0d19060975315a42b684c5079634ac21a845325262f82547c15f0bba15a42e6856d08224764547928a957734c411785dd0ad217342b687a5082247649458161151f0f1c262845f0e9603a48f68c448f4b19d433686e687b71a042b4856d0cda103c55480f1253a0f1c21a83db18da062c3d2935309d11e960ac83db0ad215b420783c7086a31b40c5902e8e9705149ef43db92762aa45f24099879a026406a80d707b624ec3248bd8813315a42b68413078e10d41e680990e9e1d6494983db155203c449d864917b21d2c05d87578316231a3a5c281050a4b545eb43db8ad215b420983c7015617542ee874a813315a42b68413078e10d41e680ab0baa177404c818b18da0f6c3a5c48f17c2114c55d88632482090c11c87a519a60a1465c43db927619145f64099879a02ac1ed874b013201dc3d28aa901e2231a04cc0ab079a1d2c1ed85690ada104c1e38435250219d405c87570e9a02643d280f10c8a3d0475081d48f4b15a42b68413078e17542ee85df091e2f8422988631576277c5d492408e97104c01b8a8e87b7104c01b828125aa0f6c65c8285151e334a1edc28125aa24ec32483db00522f5c1428bd887b71d2c078828125aa00ec65687a5195e08b41ed935319751e960788f408e9703c401d82850c921d2c7a08cc88e97088c1ed935319a90f6e1fb92c4876f15a42b68c7d081e2aa449d929d078e2f5421a802900ee035404c8c6d0e9e1d2c0c5875501720a041db92d518d60a143248c6e876f1d943d284c5007632341fc8bd319024e2c60b8fa918660edc638814b04621d0a1dbc3b7191a0fe41e6849b07b613c48c84bd387f200ec340866d0a464b1c2748c7123e6319c115923121b230ca0f5c3cd07e202ac2ea85dd092e123c0f5800b190a0f342b4856d146e2f4c2ce84131fde2f6e2ba8a3a97a715ac51c85d50b9a126c59e865083d7002c0f58bb781d21f54518cabb03ad15e6229821da42e0f1a0f5c00b07e217741e685d50156125c24781eb043a47647f586750d02145c5dc91c7146508762b485dd0b9a15b422f8abb078e01ac90f8d3e83d717741e685d50156125c247800b10c600dc2e68fe717a607ac22f8bd083d7002c1e685dd0baa02ac24b848f10c600dc7f38bd3146219d4340866d0d0619ec8068579138a03dc06c803b23b207ac5f18d3702a615a42b781a5251242e407781ff19aa099465041eb898a2edc4e28569146e15bc615924d043a07ac0ff8ca4946319d405586810cda218c34180370cf640340a9929d251628c403592890a2e28cc69b852514692f4e1e686750d0215a42b6938b01fe14745198bd309be4a741e58a31146a3f2c21a8525031631b45f14bd39a6a13cc62345798bba17542479227147615a451b85df0b9a15e413e4bd18d0215a42b6866d07960f1c20884e8975f1c6c2ad4ba984720ab2463cabb03990fc600583f1118e314453f8c850ad215b48fc8ba5830a305a53fcc51030e2f52463c3f1001629fc5d288c7167f137c94e806b2419231e00580ab174a2cfc46385dd0bbe023c01b86750d021a0c33d866d17520444806934d175701640eb4ba98156))) (q (q (ReplayFast.packedGroup 6 0x7a404b414b8cea1a040a5851c841b07a406480db01aa0374069800b076a1a04341866d18fa31146038cd31a520f4465c821d19d60c24106815909d6309c17e82ff098e327c1738b18843b057c106c1d5035234b20f4c0c903d2037463e80db13ae334a0f4c0d31c0207a2104c00b076a15cc64a898b061230da0f4c0c901b631bc3258c90829710248f1414382b2034c0eb40c997ce2f540648bcf03520742064cbd501a6036406b8be117b2075c32486750cda057c5af4091848601f401886750d0215ac2b68297019202440df927f1ea2057428d412f809e0144069830d0e91046e32586e0823315ac2b68f3681ef1e14097409b81ca02b204cc559091502462ea85dd23de03240df848a80f334ec9158d228017002c03c80990122038c518409180f20264048800b0cea476433680e317690266005809900f2024404d80f70ad215b40e885790132002c03c809102362fc45e7818317ea067c607409b81ee2aa48ec811b17e200dc34085690ada19b490b929d078e13148cf809b180207440c5814302a6057c5f98bff060e04620a1c5d50b9a0eda07bc11b01ee075c340866d00de0584274929c82374e2c59f852901ef15a42b6806b0fa5024603c800b0ad215b42099281078e024426f8757241902460058099043a01e404886d90826191c5fe86db17fe15a42b692810b3a00dc2ea86810bbe19b45d384e91fde026c60082af25aa2fec141830515e215d4577409b83a2068c0ce92b107b62eaa048c21d0016104c2b4856d078e01e401b85dd0b9a038c04d80f7012247640b0845f0c9e0752048c00b043a01e404d80f70826191c2b4859d0cea1a042b78ba7282e046c84b81432172068404841438ad215bc005821d00f2026c08d909708261a0407b8ba7282e038c02186470b3a00dc33a807302a60744048c1a90a360fc48e38be70122336c1328ca48237104c07b8ba701c6010c32380370bbe173413c823f23be074403982e1031606840cd81a902860fc48e38be71892318c615818318d103de07180430826191c2b4856d078e4a042ee85df0b9a056426f83c308be490c11f82768137191410e4091959a15d45674079843a02640058bf700f2191c36d8b570016087404c8bf70122305c638814b18fa00ac2b4856d00f2104c1e38435250213142ce8c6f01be08b436c872f19022e9c2008bd50e8a03dc63391df05c2255c635803f0e7e1d343b1809b0002046a07bc5df0d0615a42e6866d03d20b9c17f8279156a15d455940918ada15a403c82e9250101e65ab8c8d0412319c115802d008600dc2b5856f18fa100c10f938b1902024463788c701be01e43bd9231186603fc7cb807d280e46bc635880303dd01e62d08c510e9e32142b4856d09be47e41e58bd5086a01e491c4091843e15b463e809101ba2f542b491f9190902461048c6707a231ac0ec80e5043e4e2c64085a1191a31f4201822b005a010c01b85df0d0615bc2b6809117aa01f401380f701fe30cc0a4914f061a31cc14b91ef066a1cb41d1409198d600fc6468c7d0806319c115802d0ad215b43b087410f0e167c6388411012231ac646822b0bba15a42e6845f09be46c4908849b041a30ca2cfcc8d0806319c1158c6b007e00b43b087410f0e02440ec85df04823dac2038c7b0ed2167c140919705911d869c58c81029e05246388c3304823dac2cf83c12421167e2b4856d08230f2c174c4df1909087e6468c7d0806305c2088bd501ba1d2c10f814b029a31c49f98c80843f082463383d118d6076401f8c8d045600b401b85690ada1cfc3a6876305d2314493b821f01f50ba61e88c6b01ca010c2b7856d010a47840138c3301ee453c18680ad18e5087e26284350795045e6398c6707a231ac0ec80f700fa038460b85df0d0619b4619830d0e920c0419787610eee0ba410f8117068e2c5a208c59f24d1082664680430bba17345ab820918e208c43b287d5182e0bf45e8802b0296117c07088c719024a2c2088c7d18de037c6468403006e15ac2968535155e01cc63d82330082126c2b148c78cea19b429186e68fab082433a866d15b91d9610486750cda47643734209991a2d5c63e85690ade08f48e591f303fe0b8460b876519020534642820908a649a2104c02b04c2100c2ef85cd17aa09ec06e81891b4e2d8c1048c6a8ecb010c01b85dd0ad217342b6841123b2058c1e3932d08bd087604c821d19211d162b4856f04c2425ca03421d801600dc33a866d0e8a1d943ea841304391f563a28ed88fa71d5c1e3476580162aa46a447578bba173484a464f8ade15b4021807d0c9d1d160b0902523b24e2c5e880370bba17343a2845e8c9f193c013474581d205842b7856d1826010c03e8027039e193e34086830342066c08843f181c619d4340856b155e146c0d0933e873b403c371421d8dca057ca0f81eb80ae075a04cc00b07e202640f5800b043a485c94e421d801617742b485cd0ada08741ce815909be193c1e3920508bd193e1ce938b082601ac294c6750cda2ed21cec1d10ad611947ba8bcd015600dc33a86810d0619ec33681a5033e0f6c294839d00b240321edc6750d021a0c33d866d00ae03a4806439d8bbe1a0c2b584651eea2f340cf81ab066e0f6c3408675034a147405580370cf619b4294900d00ba016c43b885d073a21ac8eb885907a60ddc67d45298d02) (ReplayFast.packedGroup 6 0x22148518896841f12cc0078033006e20944178fcf0e7214ec0b38845041e15848898523027508ae0c68e0a84230cfc9e4413b8d0a13aa007c13b071609640c58011001e05e4199413b8e5a04ea0c0ce2f1b5637fa09dc6f92092018402f818b03aa004401b8033246a04ec1088181122e45a4478421180c2017c0c581d5002204ec4ac916911fd060601b8033246a062c2ab833b042206040f4821f867a21220c0c16f0022003c0c581810a92018402f818b03aa38da108d031132a1d7c19f88b883db14ec29e84b3084224aa0b4c1ed03e205a4030805f10ca223c0e68011001e253c0bc816b0422151c3948e3c82d3018402f8011001e075c0b481f102f208442a285470c0a1ca48864211806600c410e416982d207c61c7805482d305a4438806100be075c008800f02f22114108872910f6151c7f8852303e1084649b917510b5083e0b6816b111505a643686b900c2017c01981d7041e07c42a38729126e4a94108891902d2224a0f8c033006e07c2107c86d00c2017c0eb80330062004400780650a6e1c9c0bc820f0a8e08766ec93411c6d083e3948937067a24620f8ce7f265637620b4c169041e1e7a0f6c1f1043a07b40f488bc83db25548dc81ef131a23bc030805f006600d40f681d71ba1087644081f113320d7447741f185c2018402f8035006e07c4397940b0f7a0cec4c6892705aa2b2c0eb85470db608566838e90841749544a441f183e2266487888bd06762f7449341f192aa07c44c69093104a3f3c4bb8031006e1ff477f820b12910846008800f02fd083e71a84c71b9d08361e98f808417495449c41f1806e1ef20f7c69f0b0107a612786072431010602380430bca1764159403f808217ec0208e210bee07a41058e23007e38540f880410bee3d9c70881ef1ace10dc454893304ca15cc70b863d1c55082e01f8e1503e201042fb8f671c2207bc6b38e210812190c31d93c71c2e38ac70e82650ae622d20f8c5fd008107be02085fd0076490c6cd41e99c3a022620393c6808300ec6cd803f1c2a38846258c49008203940738089053e0a9406185e7246e1942044c03b1b36010407380e500d200fc70a8e21043216442c78650808300ec6cd803f1c2a38846258c490082022424081e10426388401f8e1503d2163c625803b1b360104044848708f208d432841e99c4200fc70a8041189600ec6cd8089189217fc2404089819a007c00e808701123da410a83e8808300ec6cd803f1c2a388401c80411896312414f829505460a9496784811c36179c065841d246e0ebc3288497081211c41f38593041e08448a381e91296210c2358f050f7e148c3f7855f130507a671081e911ee21041bd9303039e244a0f4c03b0072010423586130f7e20e438686b1107e01cc2988f04839f05cc16e92f482873de48768212825f0dd41b38b06822f133426e868681a741fc50f409384d6422a028c6b11411013e34e89f30d2e012e1a88a26801b012c0068c33012600c406986750cda407c0eb81d11c0205649fe864f0dca191c028404b801a30cc0698e01001a30cc0698528801b00340698e01009e012c9fe40c98032048a048c44d0a91013e006809301a6024480f804e8123002c1da85dd0b9a11649348d2b01b2302a027c091001a034c00583b50d0219b402780af9c0213aa027c00d01a6075c0578b3d0ade024c2b48e310122003401880d3015a2b9494d804f019207442ea85df24164c5a064c16100de1a0c33682ff0cea1a0433d856b0a36405c8e381d1262e2c2c60e8b3313f605b458f40af8126014492180ada44e151a048c143001901ee197817e80a348545fe80d919a5013e5fa80d918b5012e00680d3203d003604980d300160ed433a85dd0d02177c34185690b9a15bc064804f18a203f40068c7d01b2037c5fb8c6f008601f41e8809724d2490c7188c6b022211641308c67066a04bc8de8c81009609048e68f6b098a07c46468091081a31cc63d851d06420c342798b4680970b8c4c78b17069627c2006c04f18a203f40e78c51012600c4069800b076a15a42b7809717ee2aac06b807b18de38c43248c6717d62cf4006804907b2046420484770296070c807898f14f100360058c7b074e32340258051005e31ac24d81d9001a1cc43da8781249602bc105404f8126013c06d8c7c809f024c027805101a615a42b780ac8193024c027805101a615a42b780c903d231f4056c0d901be2fdc63780970b4238c4056811683d3024c06480dba57a3212064c09300160ed42b485cd0ade19b406d81e9012e2fdc06b8c6f1c6219245f580c9244e15fc226864b0e0503263248c51155615a454e80c9038611dc08c41e981b6073e049801b0fb2321206dcc5101fa024c069800b0d02177c34185690ade31f406c80df17ee31bc03e83d1012e490c7188c6b022209849138c67066a04bc06d84c503e232340488c73061a0c845a7412f98ce0f4463581d901a61a0c33682e105f604740f78777025e31cc14b87a3037e4a9c1c940dba39a263c1718b1a8193314455585690ad615bc54e8bc90382204c24d4097806215bc2b687c28127032406d81e9041a052c1ec809719a230ec06d8cd509e603545fe8c6f01a6024c0ac81cf0352336a049c0db01aa2ff463780d300160ed4340866d09d6306c9898a3f0306024c629923f033611948254097841a)) (q (ReplayFast.packedGroup 6 0x127c2fd84290c3a15b42b5800b24fe0ed424792552232486c1dbc2bf24850ebe14893f685ff003c7ee8cab0486127c30e84291a66122c9b180e51ea219b434086750a62375428d428d801e187c79f86bb0b5247148d58f670d3a15ea09fc4890906179a09cc69d05fd032e0aa8139027e144c08440138bf607a43ee856b0dda20348d38013051a3d8c31b40879e16033c06584ab010e187c955439d801e37e21aec0e520ce032c2148290822f057408b913686b70d441acc355137900163ad87b3016e00141ea434388f2032a180c4b90d7a308a174c5870f7611a2171c0c70c560e2483442b78d921b5481442b58d3613a2151c15d099a44da123c4bd02f1087e35e869b224d083e007867f1f5e3f42105c01f004605fa0f9c0e7225d07c63048255013a09e20f7c155100a1a749fa4131835e418a032c69d05b20c02031c149026100de13a827b03ba080201ac00f00e6403c12186e28063003c0798f35073900562fb85b119ed004e2fd8619094e16ac326400f806a003c00988c5067e00c2009c013006a01944518015006d004e01b801500ca00dc01a800f0026018c02a92a7042622841c885510aa60a8c457873b115501961aa8030806f00c401a803712a100d65ee80648067364c6f082891bc900c6032869d006600d47938c9b124607bc0188035067609d445c41ef83de326c01b8999002b17f400a41ef801e501200acc9b0e5a005208ac5e508b9019664d806511d600dc477872d002a17f41aa889e80cb326c01b835113321cb400a85fd069a22e2030c39100a9017e9e987b70ff900de01b805f06e601841248615056e01949c188390f160a2c64d82050fba2644103890880cb00dc35889090d5a1ac40308261001e17e439791831209018601b8c9b11724c7c2fe82b524320184129892280c3326c02f8615006e003c0198013006a018c1bf833911d60be41098909062a1f7435887971321017e01b800f1196017c2fc869d22e5017e01b800f119622fc2fc884b001e0d6444e800f0686486412988c4806f00dc08a805f0416227a02fc11500c2017c031806506b5045601b8bdd114d00de019803503de1a7479381ef0bfa045434e86fd006600d401b938505f21a1400a86dd09d60cfc48a41ef867e17f490c825306a2235a0f4c61921dd045608a868d001e23041b980630026084c01b87bd0fba240c7bf8904822b04540f4835111c107a61b786b10d1a018402f806300ca07cc166835710a1045619f8bdd06ae216a008c2cd03e1003e1238011001e045416a83530676216a08ac00f0d3a4e12008c00f17ba087c451400f8022003c37881150aca1a440f48247113e2284358836f059a22c42588f210b8e20d41028fb5054507a61a6835511d61a5c3978261022a15c400884c5001e018402f8031006e018c032831d11a60dbc0f488e71f6a20e441a87f71f4221440f7859d1eda236c92a896f0ffa23720f7c011098a018403286e30dd207b635e853683d31aec2d48d4a822b00dc08a87bd11c504560f4835504c20044007806100be018c03281ed131217e437b8115126225c40f782e3041e1f8c41d8fe5130a39744a089210d62240a107c06100ca018c02f8971002200c401b87fd24aa25020f7c00f00221a545b48902822b0d540f6898900221cbc43a80330062045404a8d6283db07bc174401180c2017c019803700c60194008820f246a0ebc1ae81ef12be25c40e989310966003c0f6901c875f00dc3de890286bb00440f4835505d10c8610287dc85d300dc3de898883d300dc3de81e885c7004c01b85d304b24d0c48d42a58d7616a43704011854a083c008800f006e00cc91a88fd212624240e988f311fe215c21084b325e2183448282470bf21cbc45091a7092e2b12008c037006648d4007801112b6424c4be81d3125e25ac21084b30a7207b63f1883b172900460308011006e00cc91a813d05c620d441d8fa10e72424c17481d3006e00cc91a832103da217c816886883db00dc019923503da059c34d816d02d60d7427585230ac10d762568685203a244497a888c8643074c49690a706423ca449e43218c5621b40e9892d00c200c412385f90e5e22c432980951ee635da174c973006e00cc91a89631f42018425993e30a7621ec4a2816702da05ac491889907123e2c0638f73038109963459042841f099419d834d041d0a9600788251e020a945ca88fa85c72e5400742a585c60a92173c72f0a910b8e00786b1104a3c041b78710854b00dc0199235104a3c047e7800f006223f481588f524aa23cc81688fe85471f7445b4265848e22b2107c8df17ba2452105c35d109107a612388b282d31084978400f82d2003c4bb81e91272082c0e98998841705a400780351e26263401b8033246a259c25980310d1617ac8ca820a83d305a40078977006e00cc91a8967130240b434d81e909d6148c79741e982d2003c4bb86f3006e00cc91a89670966243435b902d0fbe2204107805f006a1a140f484e715961b7c80f83bd042a2632107c2cd06ba26640f7898d03e3159459d41e982d2003c44084350a9205a400786850066018401a806303d23d3445e83591595003e0f8800f112600dc019923511221a6c44a820f113207bc3948897126e40c42b288891116223416786b70cce1a4c443833b21e22212107c00f006a00dc10783552126) (q (ReplayFast.packedGroup 6 0x194433e86730832103428b48f38bae173c36c865091e317842eb849101c6075c477c67d0ce6054c0b0851a91d731446388c170bbe3d9419a82e5030a27cc42e922704210bc62e685dd08b908a634e82f10d0d089e1148eb7044e3a7a114c229045a3a72473c1b10a2d238e864802689ff0b7427f488f896202d2438c6c30a39217656889f3067626f2424c185030e35823f9c1810322063c6cb4001850a0002115ce39045636ca3f8cd5b1b26060c6d041d59e8207540b086e48e431c840d587228e3f1ae43f981d10e521ae40d58fd68c0703b440042ed85aa0bb42cbcc9b144d0de61df802685db0b541bc8a0905da28a43f888350e6e0d5484989c1098f43ec51142ed80aa223c33c8fd705aa0bb450e855100aa1c7c37e885d05ae0b64341867f0722074474985490e9a44f41aa89c085db0b542638a1900aa282416b82d90cf219c4278860305da04b44d292a51fae1c7c50f93e306aa165c4e04603828206f47eb42eda31a19e495282ec898f0b5450482d90cf2180c5819033134a050450e812d23190bb64ed82d514121adc50f84b30dfa0de434286830cf20b2c33f84c71c52288c2a4854720823c4c2ce82ed22ae212421d4603911e01522cbc9db14121f843f18ff7105e424c511860321a621c42ce88a50b2e10ea45fc8bf08750de616a837914120d841b7805514510de61b0805506f10df63a6845c86f30d8c1b48a1486ef0ddc1be837913b10dde4cf837713451c5639687148cb31aec32c48e18e9a3e4246fc15f01e20e72107c683041d189631290ea91bb12e429584ea801f010c00748db8ce21a1427248d78bae178424747b58bba1754247475389a2151a1ebc3f3074e119c92383d70f6a1d4a469c2952031232e0f18216918f0ddc50a489fa02e227c1f548c5932e2a2a460c5551db922fe103879c917b060c6e948b981ca01ca45bcd8b1c9e060c6f947838a5a12e435e91b324b61e0c45ac51d0a9e3c1a459c9eb03960714071807291630b3435890dc915f46f48bf48ad8d2e1c1e38388aba06a1512454c1891bb5229e6b681891ba50e0e1c189da84cf099c2b9888c91471af43c148a18d7a4d9c370436591420d945cc48a1a6de0dfc1bd8aec861f1ac4187489f8046009416f489da4ba497c0bf489980e201b429b489785423c2c2f34895a12e0bea17fc2ff077a351a446c88d139d224e2dc87e320391cf61c0816f0e79224616b81fe8b9317243ef488f8e364a9a446c35719362b62445c16f21fd222634384e5076a002a443cffd0d3a01b411e82f51ec9205e033831c8f270db416686f3096604b440b87932209221616e817306612206308937890f704040bc4875842608dc11c86e290e33eb410944379c4a10dc6b4423f847e091409c486d894a0b0c06183db0ca50f261b08fb4875b104c1d683c890d306f486c4865849e4f2a07cc0f92445217e076826d0443494494740f7866a452c34182dd0fa502d683c85b8800f4dfc2dc40038b721c447e687e3220d000611080070eb202d4000800301ed216e0ae84db24f1215e0e283a30385212e11d82fa8b8b1ac42dc87e30de212c429c85c10b8a3e349cb883490931aec2d386990dc5196634b85a9101a469c2cd8fe30dc210540b180308b73326c41d882f1096215c42d8fc90e223f3432c85b90dfe212242dc83b2215215e41d87f090a31aec83e484b90761fc441d8fcd107620bc2dc884b22021c42425c83b1f6a2d92424cb5b1d5e2d52422cf1f24e516362c68f3e908710a488c80e5155e123a3e3c6f30f8d210621583b2907f1b1c2ff482d8d721b92411c23d06391bbe35c92a48d4f0e0c37741fb8c06094c98681fb0d4e48ba007c00f1bbd204e0078b0a9023003ca014803801e4ac23fdc00f283d1f6600791028f33003c3cc4715801e1c523eac00f27c91aa600786a88fa7003c8714257801e095a3e1c00f20351eee00792b28f6f003c80747b3801e20b23d1c00f1e691e7e007908e8f2f003c8464787801e23e23c2c00f21c11e060078f048efb003c887477b801e3fca3bbc00f1fe91da6007900c8ecb003c7f34761801e250a3adc00f10211d5e0078fae8e9f003c7dc474d801e3e7a3a4c00f1f7d1d1e0078f968e8b003c7ad4027801e009a039c00f00e51d0637d817a8e63003c2fe915c8b5718542d547279e7e0ab2381c5f703fd1bbe10385ec8d3f186c9a546958d024eec00546678df24e22327c00f0cfe0b7416d825321c517b62f68f8726ad190e10c90bb04721ba231dc5650d260b3440b462b8d0219dc33e866f2741181e00784151ff5172637985c8851b0a3472b45ff82ba44da2e3c2d521c90c96357832489ff1a1427f45bd8d223a322d5c6af0ff5167e346903a8b2717f49d744c78d16131a255c61d09550a8e33e82a28b231bec84f458f86de2c722c3c56b0ef9160621490028af71a342de434381ce0d0a2bcc69d2151157e34e909a85f71a7417d403f807a00fa29ec15b02ba1ba229dc6a120dd14a634e92ec89cf4adc77e44c78dde1d1a255c429268911de30e92a288e31a748b2419782d6065a235d3331cc511a60178e828487003c20c82431285104613792be86b70d5c1ad43f18d7a1f921e5c4b907950ad625c852d05690f6e2e585d1091d0f560c98e0487a310dc73f43cb8092011429683c78d7a14721e1d02d206e208a1decfdd1956) (ReplayFast.packedGroup 6 0x131e1a88357210a1a2c4f984c712e52d6e19f833d14ad2d5e1ab833f14412cfe6d981931c152cf607393da868b18cc1a24b3b8bfa3eea2b9c5d10bb2194a234c00b0ae611a464e4b399c9a37bc0c18d8695db187424f8aed19552cce43a8463264523e647c83789657151c2a484d524a92c9604e8378964737b472581831b092c766ed8d75030638e24e7cb1d139e0a0c1438d58939f273c6ae4b1d84fe060c58ccb1905060a1c6cf4b199b460a14720427f84fe378c1428d9488d711ac7364ab18c664c121a4c45f0c66179a043c0e7010d029605283458c7e179a1a0cb1906820d141a48ab086832ce41a08ad496332c8c5cb4b178c3a1252589c415255d2c2e20c84150ca90ffe00583ff07e6348a545c5fb15152c261b28d0095df151c7474aeda542123a572cb7b09de170441a8fcc95bb0dd473c4ad993ae2b462a38e92959b186c7de4acb85820b0c0394ac59d5e10ea55dc2c5058e01ca559c36906e629aa556c43d0ca52aae1b78b48955332ac36c8a8f8bf64dda545c4630ca529f618c807294f301140e14a3f8bd62232148ced5052125460218950908b372c7798ef708ce211214cc5d90b96117c23184d50a8d0a3e14782990bcd28e66e38283050e36ea43ac5cf0bc211720f2c1e5004d078e0f18874931336b4701818d1c65193e341864e9007069c401497da176262248ec17312f919662fc865890db187c436428d808e0a320a2c14522990c1e48e8306921f17544874a378c3a3d1a151c677054514ee33f853a8063105401842e98c1e0ba23d9c6fb0f6504be1b8812e946715447ea4a318d6227c24f5c1c10a02071a422cd8d1bea372c714884510350c1e2ee85d509210c1618383051c25273e1428d7a937b0a246bc49998d361b8a3a8c0dd0ea126567728ed3073e3b0a4c8cee31da20e7c760498f874239ba47fc8ff1cdd0af65fc921d24d2490c214915e85770af415d8072931b01140e18846931744e445b4939927237624c4ce5704360b5c17d49858202463c16a817e93074afc48243d187a235ca0f0c01d03c22402392c725162510de21b8e1e9303042c0e147a181120eac247471d8e3a1e824bec17512ef0b6c0134973a63a27041aa8a2692e3078410945218086454c03e852092df135422e489191224a643dd496b8c1209ea4b3c60904a209e24b1c21112c32b441a98aac92bf36d471d818d1c190b7e8da82df03ca0ab239ac7351ccd256e48e8f98806b03ac01a49598cf204424aac4831f11254607280348b5f16bc039449b8abe126a4a7ce09032636c2000c147000104562e9811492974a2c4a1408f885a023a4a4c2d527cd232e79f88cb0271251619e835706a62b1a0e4c1c902fe07124a1c5cd0bba11624a0c8911ec924f61ad893b93a60d3450243798e9a0de41d948e3a3322214471489191220be2487c5df121d244637c902912224c8a290c6830d02148249cc1851c6d23ae34188ea92671eec7b2405d80ba016429b49319eca0be4341827280030c24000492f9cc60e84736492d82ba323a495c2d70271188e1098622909321246b58dce924f0cf41ab8a88924735cc0c38e36923b21543da491b813a027c94b424780fe091a48cc5cd0bbe09f248bc26b04e2179a48ac5cd0bbe09ea489c15d0206398408b4911871a05e2486c07f020205fa484d2970145241e2e59394920b37640c48d7288171be499143ed88160fb224dc15d20a50f5e005849b17ee31f463d83d717a9240e03f925291ff39941cf8e7891fb163c53a836914f923ee31482ac84e709cc94847f38ba24cd21d9c0270e920eca3d0c3290d0d1a5633686948f1348742a991ee8e8f10bc1f4452182221d1a217c56d0f110fae246842f07d506060c087f31b3a064c6fb42038406037c290426384c622322b9c02d0ae60ffc3d04767807a1d9a11ac047046a01ca01dc03b1b31239e473851c91f31eec08847678076365a3a8c7670ea249da45cc043117123de11d824105f123d647b88f487ab0f546d748f781ba03646ab48f59ae203546d748f19c7a36dc0c68e0e87ab0f5473a47b18086038403942038f62080c6de47618476090409c441388260ea463c47558b9e178422f47458c4e3d2487e4735874239c22cdc1f70e91148606b8dae891701242038072872f011c3dd802703b63d2a0a6c14d028a381a13fc283050e364209ec6e70a6a14b409e41eb8752009a05cc5fb27d5014e0298c8a80ef206c8908fa880a7485c6a885d70a42166c3a285cf0ca216dc2d486db11e21314697867d0bc219ac69c8cdd19e2100406f822d029e01dc0a98159007e312c61684eb00562abc029848b04fe247203bccdd19e208b406f86f90bc2175c37d81eb00e649040718be909223044014807707da00ec39a891d0eaa119c92780b903160a0414383971a051d1633985e10bae19ac07786470dce057c3a2875b0fba01140218049092224745928d391a9a312c2c284f312c1166e47885331aa219cc2eb86d90dba353467888f50ec2011402380490b36312c6608d210b0a0c2448347618ec223ca47acd5111ee23d468148f78df21bec47982c1072523d636e839b19e123c637b85471a8123be07181d68a4335444778f730dee23c4477867d0ce614842f085d70b9e19ac47a88f30ca2145c2d487d91eea0fa485f88f70dee150c6a048f78a92401a47ac5d70b9e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd062a384d90a922cac29a853315523f8455d941b11ee0d02476d12d127122e630f82bf25d113b644c8f3310b64a3422c40a3814605749934325893a059c2768a59148e0c945108555149a265452685350a6622e4476432589da0c9256bc16727350c9652c8a4702ce0da45268325059e283a53ccc9b26f5241e1a98ad689db326c27648b99f160b8c0238aca89db4dec24e935d0b364d8224ed2a7021612742768a59148e293448389950a6a14cc64d88b926f5241e2768a59148e2934483899594822d344c0cc9b14ad241e0b384ed148e293452c8873093a14d42998acb11db4e744f344ed91da1cbc27648b9858a2aec45c8a7891db042c4768aee920703ac47f87d915763f7498348ff9fc247d2479cfe1157523b62998535093a4dec55d835712fd22f671788bd1ad9201640281c2915349a40e3449d893a042c3e7c8ed15dd1cc61c9936c893b042c47684ed0216148c36e86d9093a29645238a57149a23fc35784b306c21c4441b8f8f0f9a28ac27a8a8f079a28d40f483d314a9127636385350db2042c24e869b1d1e13642a48b1d151e17ec22688f30ca2175430f91ef13011a562a48e8e893b042c476810b1d2e1b1c36e849d14ae21cc085833f14421bec40888ff0652045c454449d821623b424e84ed82163a5a24ed37b0d8e1b7434d810b093a13b437d92e31152244c3e7881089db082c276918f020205fc00b807f0e6113b6482869500fe240c0bf84ed20524804479449d8bfa1b1c36e869b18121274454c57926b912769ae8f650cfe1a0c086932302fe01fc48341e38d3614d437687dd0d76078c8984327915235d2085c10b045b1b7436f92b913ae1952085c18b0216069c0d581a313ae0c9c1c48e01257244e40348f3304b622cc4b78c9b0a923bd46e48ecf1c4e362c75f822d0002051c014849d1d6a3bc4109802524d9161e6778c0f19b631240008586864f275c08581ab25724a9c193861f07250c9e19386d925d2194c2fc937a864f1954397832692df43542fd896e916715cc36c83ea82174ae408543659b8a3b1c75d8e1b1d5a000606b8000850f0a1c1448ea682172f440b08e0113ae01ac03480571e660d9437d89950caa1b2c08581751022326c8cc87490abe4d72085c10b0bbe22ca4cac9d722721b643978b6526f522ce37d810b0d060cda1b2c9d717a226544eb8e0101c62f4412d92a71e6601a403581610db22d8c80488b31772082c93681e904320d946938ec71c363ab41848b5291671b645b190090d8e23cc953869b161222ca085c69b021622ca584cb0902150c9e961832697a71a747b286790dc52f4695c819f1c02275c5e986d90d96326c355855517de3a6c2e98bd097a744e44eb819f19362d8c5b28bd186660c9a5e7d1b71fb52f3636c8bc996c640225dbc9cf262926664cc8898831f063c73c4bb5829a375a5d4c69d27412e9e33686812802002a178c00b076a0bc25d1c915045209d2444c66d0d061a044444ad5a636398a2e1cd7f0b8517660ee928484b7096c56a92c887d717442ec865084b7187424892c90b520faa047c25b011d2e66226805308ad2dee36b928696cb241c9614b638ba6176c3284b5f891203943208954962f1d24855802687570eac58b4b5994ae29645238a4d169a290256ac40d09192b0694d8904868f0d1c1af834b15810d1e56a8347172d253e4a78e76829f05240a74b47846244d258fc0ed163e15fa0a7c14f1bf92c7e845844e831f38e40c78e0a8cd719ac33986e6962f022458b4a0b8d5e1ac45054abd8da21b143434aab81da320a1fcc3f91dd529f60a38e068e671ccc8d14a3f8be628fa4c7c5d30559037e64280de930f48b403f8c9692e71abc3588b5881bf326c06f4945863629f23d4c94512e51d9e18d831907a11d3e99b82fa8b4719bc33b86e087c31f6437043db931e39921e8c4a9094e01ca1ddc06f18690e9611d90de87374b0c191c5a91e7d0856128802683bf07dc7fe40df86461bec55e8e8f0ab2155455f8e931d12037c32584730afe398c1a281df06564c6a06fcabf0c3a11940c586fb1d0a100406f8641260e191c6b981df036a06dc95b81731b62466473b874f004e49cc1cd848f074a0f843ac8e6d155e1ea412090df042a39fc1e883ba83bf0c7c99e892313b6077c1a88355155627544e189bf1f1e2e520efca4914a2298c4e98a2d0d5e3c3206fce85080218742328e63125e4c6c06f86db037a06fc0db8e910ca238243b38db11c6e08bc2e985f707b605242d1833501121d6416a81df042a1d0c1ad8986957f1bec12985fd0c9e03dc0db909c957b0c8c74785fb0df6155430e92ad21ce3ecc12f84ab234620cc2d48a8e9557272c4fe859ba61a06dc84844c7a05a1f8c2dc4323898e0c8c9c78a2717222e8c5c486af09662e7c3f48353069e15845638e8f190e2ca4292855516fa166c5b5902d0fc635542dc459b8bfa02e495690e7077e0f0413682550f762af47a54323898e4c84555907109661abc19e931d04220da434e93710b7202d451d87e3064617f487d8807205a296c2e08a2d21ba439c05c8691013a290c1df83c10f762af4274859b1e952af608f8121004e2aec8444aab867a2922263c33f06aa0d442638b8117262afc59086af21f62e3434585eb15561e32263c33f20e20d441aa84c7163e2af487d8b85212620947808b95168d) (ReplayFast.packedGroup 6 0x4a547ba42178bf61bdc3808541109246f40938129004201b48c9861f0ca2052c99786c3042d1c4e40885fb089a254a253c811094e011409a8713237e485c0cc81a307a249045b1833316ca23ca389c4a715c606c48d988110e262a3c39788ed0a8d2b8e25391b310221cbc2a384b90a5a1a6c8cf884895af1ebc554881094ab151c35e8a54957f1cbc55ac8a30a8d2aa63978a87a46a151a52ac52d246a1a6c7ab86e6894f2954253844710221c4c54786bd0e5e151c25c852d246a1a6c28e86e720b60fa252ac5fb0ca220443898a8f14aa12047ba872f0a8e0a6435e8a658972147252bc4b909aa1af44734a55902217ec4a9c65108a61cbc3c3c5d50bae151c35e92350d3614b492d815b0dcd09ce37d827325c11e06154883d248509ce8ef8272890317ec1f5845c88ab082c8a28b7f12a62bcc18b8ec887bf14640248780818b0f7c062848104a21e1a1cfd217237e1acc09a81990346075c9208d8301de0e7c22a4a358cd219bc28d496788b61d3448d49599d72370c7628e1900023aaa1fbc3f307ee3ba203dc685098201ea18ec1350639140e0db846a880310041fa8eee89f7140c27d41f19b62396c7048e6d0002398a0a6c14d176a05246e641eb8fe618240f8896703d611723c3c77b0f0e25640134995804a00841f4806f024518968438625019925ce72b8f771ef525b6298852f00e5254e105914515c516be1b786b112a646222d6c5ad0b5d25868f793be90470d6c80847b3a0be208c48041e182e61eca0edc1db03c1109e35a85c884170da4213411984160fa42048f7516660464178495d8a5a12e435e88e70f6705d43d949078a1a20423eac34f0fa9240e034821880f701fc03d48ffa36646f428d41338252049c89681328e8f10343a348f7a3324522479c33d12c123b691a8f750601233e28c8e5f0a3610348ad481199360d5c1a78811067a4674594409381d6024c22b48c989d2110427548898f5e05647b98652873f0e7c591481780d2205a01bc609006d21ce4a68e8e907f0eec8124811993620441a783571685204e30f92fe9023326c1a7881310220d5c5968b37205a1f8c41d8b951635204e1a78c9b06ae2cd2408c35719360d3c3ea8b37123e2cbc1a980f715691f5619e835716511ace02b8baa841b1acc10646598e5e186432c45c98b921ff22bfc3ed0afd1f1e6c481891be11dc67f481b7225103de2fd8fe10c3a1bec1298fb3102203da395c5f725ad1c4605387710151147e28f864c8cc7159c30887c68cbf0dcc1b78aea8cbb1adc00846238d361b9a2bfd00707dd13d612484230de613d432f86631e124ed227ac4230de63f649b887e10cba3c6a276c36b0c224342266c69d165110f634e843c893b36340c48df488b319dc275443d928a1b92213c373119d1096346868b16f1042e08593730216467402e8a35148e042c510842714aa109402a44278216186c5ad872b0cb110961c789e70e76283a02ec10b233a109408593ff0216109402e833d16e62e2c5c1872b0c36109c32c843a884f1ae421184b30e521a5c37085390b3a2a1a212c10b233a4d820fec60103f90d1e08f81108217326c0854325884e10940b8410ba6f60d1c52684590216291c52c843d093a073c192449d95ae4c3222cc3472719042e1a38a57021627fa221c6790dc9042e347834714b2042c5234347868e241c96c834706ae2f1a020c8130712289402087d4887b01742a48442868f326c22c843d068e4dec4b990910b364c341b0816703661c4469988351f420d5c5de8bc31c8a2ec222ccc9b068e10f402e854926f6110e848930d06c20e240b3819d01be25744b685ab119110f664d935c839f204c0e78389144a4664020874c83fb0f140fe43c98c3e3b2c10741fd8d4a07f21a3cc9b26c10d0633a8888810702a40508b1f08ae110c2fd808308b10c9630a89e683c709649d540a3887a0d1202ecc9b093a01742a98055071a0e3c0519361148e28d45078a2113ce1cec52a40a380aa0e3c39687dd03d249b40518025113248ea051c5330976078a02ecc9b00ba2d64051937a8217421452640a380ba127408580a31441042e299853500ba21cc55d8a59148e1abc24e85230aaa2934479861d096628ac81687df0fc61f3441d84f527220f344f381e9018e43b41e48a548147166c9ae405d9936028c37d832502160d041a38f331132151c02e821d02ba14dc09281cf05922c2c642883e80bb0c940518341068e151c44c8f3300ba127405480a10bf61f5400e82130fba20cc2558554868f0d0405186fb093a0d1c26685fb0aaa187455490e70956468c42a9250899b0d1c1a080a3064a12740858e930d3614cc36c86c709da08742668c8509371bec24d44eda48615fc0549307014e15540348f8b1166007c00e862327790d1e2998535093a0d1c2a485551656240c554434789b20d0405186fb064a12740858849248615242fd844d0aaa0c1c3998aa886831274051834100ba2afc2aa434181460c9424e810b0aaa23cc2a48abf11fe248a051cc9b068e12742aa8341064a042c2fe88f701462b0c29b815d1271028e2fe86dd11da028c55490e7085209bc27682f881473ccc49c80a3124523de24e8555021623cc47b917911e714cc29a88f3155123de0858325093a15541a0853526d61b6429985fd0c3a248c47f8abb2586129453293d500e5)) (q (ReplayFast.packedGroup 6 0xa72181c67108850b9e809832e83cb2044011812303ca395456c8e9883cb048c01188110d7a0b9c4eb8feb03561b9433881e4853b008c14e41a384a6422a091c2e710220c0c09180231caa1f542a383050d7a3a643728199034619c41984305a2721272181c023102239542a382e703562642173c02310220a7672a8ad0846f151c49c41899aee06246ee42218972102420785170cd223720f8c3c50d4a13aa0e7cdf5030a39420e3ca391d7a3aa41448dc082fb174c40441278a1e14243a340f78e2240c405040239022073c01180f704820c7455f8872818b010c28c851b26ca19f434080c481ef20440118647024e275c0e780f7033205f2093c1cf024e3a3a07bc02301ee03bc40881c7026a075a0e3c8110046073c07b89d70c8e05f651a882681ef20440be81cf01ee048c10e40f782fa073c0118907044203da0bec8110046073c0be80ef237e1acc90b8073026a2afa0bec1f11092073c0118907102203dc022813502fa071c10b924324d22aec1ee8a3682fb008c0f886410c6a05f437d88eb040303ac100417d83e2008c32086470c6a241c4088393057e468c475817d0dee494207bcf25038a03dc0e141f1839e048c40840f7842e490c93480f70725073e00a81cf046e3fac4828811046e153c0e781f0846f1cbc00a81cf046e08740119021053908de0e780150046483c49140898a3a022427241cf8e5e08dc0118811024e073c36e854709721af491a88e703c21f5211bc023024e408400a8236839f056c82f41279022008c323872f02f900560e788110a9e008c0758217024e090418e901f03824afc7ab826b00f618d495f80eb19060b9c13786410c961b7435e86d5056a005447380492362250c48d85e108561a1c48e932285cf0b9c37b922701250b9e36e8547053f1a6c8cf41278e5e049c011819f053b275c0e78647266e079619887d4824f1cbc09380231022153c10b80eb039e191c483829d03624afc0f2826b20160b1403d8e6d1cee0a7c297896d0a6208d4182835712150a7e15a86bd11ce4cdc0b2848b213a115214ec1c1044346cc49c4217876e47ba093c8110a9e008c31a8217242e275c0d2920704421bdc13980930ada15ac3408675024d085e40880230c6a085c37b82730a82024c91380a1257e23aa139c6f701d64c1c9138800842f191c0be402d805e00b475241cf836e008c0d58217039e08de82f815b1091073e0d58217036e08dc491417d82fa073a11bc217036e06ac01188110c8e21248de872f039f1af40e74217836e008c0d58811042e417c397815b127208862a48453150d085e10b81bd036e008c0d588110a9e241c49c896901d6190432386350f4a19ac99b873324a209ac15f833523c9085e01180eb036e06ac32086351022085c8de88eb02fa1bdc10042179022008c35e86470e5e073a100c0932611073e311854680471cbc011412787d21472050c129024e019c941402380461f54411803784a64c02011c0a1006e2044011819b033249ec699894d22721af4467851b0b52456a011c811006e02843ea80230dba205c94d8c8301ee205c94d82531906112403f9263039e1ecc72b81350fba397a011c023125d028601b80231022153c0cf80a1120a07c635e91eb231e3d5c25c869b11ce139437385a91ee9028640886bd006e06dc0d8854f004607c436e86db102e4a6c64185fd0faa1bec12980a10ca218645588f7500f6239a0f8c023006e067c28141e5a3d604048c7890d09721a6c4ae84e4826703b411040378faa00dc0118811024624e44a6839f0046204409189390d661af44c5851b146a1a143c241238d7a46cc4518132806f241c3ea8023006d0286319814b089e180a01bc6fb267a452c01b81ab2256208a01bc8110d7a153c0c58923127247bc8d981c122aa496c036815b042607c2011c2e71022085c3228023024600dc0228135035a066407a87d8806f085c091802310221cbc32285fb0d7a16dc2d486d90b6a16c401b80a111464bdc72f40a18a9e151c25c80a111cd048e01182170c5a17ec408872f0a8e114c22292351eb2243403382732535008e10b88110046079439785470b52048c8d981a5034234cc47641238a8e12e436c85a90d7a19142fd812311461474100854f1eea2a1a0f2c0231022481c2298aa88047085c32285fb1022008c1788849236646f40f282010dee1c042a08127265e008436188d08403151c35e84b91146137c28e854f246e11720f2c0231022085c39781238c8a17ec2a386bd0fba1b642da84b9114614742a780a19eea3b9c22e4023842e18b42fd8811088a114c0118239024604dc8d98957150e1bdc38085e724a225c414e829f0142071a091c4530e5e151c54386bd0b521b6425c88a311a214742a7899480471cbc01140a1808a142c289851110820794343402388a6085c31688110a8e2a1c35e87dd0f7a16dc36c85b50da212e41e591b311fe14742a78f07132a0fa4100801f0046048c03380a111c224042f1842e842f085c8df84a7046e111c56b42378bf6194430f86190431085e40884a7042e08dc3978303088e2952181c48112a6295c2a342378bf611342298b630ca2187c30c878708a64134181890324c5085e38982172366212210bc713094e011c40882170a8e1af425c852d0d361474373823712a6120491a815b07a1254e54785fb088e) (ReplayFast.packedGroup 6 0x156449b921d060d099e13383070aad099e33d91910a41017600a86d91a9e005420c805d02ba099c00a86d90dbe17348868e551661099e29b84d91909052e8de8c84812f052c00a811f012e256a0a5c01500160ed48de912d1f32250c934830680bb005436c86df0baa1a0c2e6805d004604e417e865280bb2d9c00a86df0d063d9400a88550db21b7c34085cd00ba14048868e55101e052c2a3894a80bb477c00a86d9083219d42ef866d00ba14d42ab830712a2038403e89008297005436c84190cea17542e6866d23ea00d4329405d802a1b642ea85cd0ca632142ea805d077a155a02ec2730a95005600a805d0f5e017433a866d02961b9c80f80ef2819052e0a5805d00160ed42ee867b0b9a0f740e8802304ce11741ce834107b10e762a486830ad215bc1ce43d987b234fa1eec05d203e01ac02b87fa8297017400a814b0f4a07440d283fb0f5e0f721fdc6750d0222d21eec05d0cda19d40a586e50f4a07440d4856b0ada49fc35243d98d0615a42b7854b073b489c44a426780ba481c00a414b80ba005400583b50bba177c34185cd0cda47cc80f805701c603a407790bf04f23fac0e88765004606ac08f833727021ea2048cc6717aa099c646405d9912005433a866d0122028402e86e5190a1cbc2a493fd05e101e6323846a80bb005404880a10b420404005802f0baa177c341867b0ad615bc0ad91f326223d5c2628341063246bc8f8839d1db21f0464083fb07fa106c0c581b703620b9c159800d02960f740bf83d900ba01d403c852708d21d0c21a87590a921ca415885550416119405b8c008837002c1fe810121b2145c006871b08350fee00a8091014232048f9856b0ade3d5c8d7815b0cf64c441a08319073a1f0476c85a123e2131400583b50baa17742ef86830b9a117447a83fb0a921ca4158841b036e0b9c15984e4883743642ac84f107bb002c017862322210e762ef86830b9a1b6c886854905e212a449f839d113a0b9c67140a1820247a4494911f0b362432048ca7f01221e9400a86830ad215bc1ee9227212e0bec05043dd8122177c34183350ad215bc3ea80a985f638c49014091990a29fc648872f0122005464886db02b6002c1da85d50b9a15bc28180a90632151c08f80970b0e01148d6851107ba106ca0d86508b0f177c341833503824d548aa86c30f51140e2ef8683002a0cd42a387d5023e436404b8ab7124d0a7e2e6866d0e0900562ea85df0d06189400a829f0a061e940e8818b004606640ce819b0272255c15982fd0b0d140e31285d50b9a407c035805701e203bc3fd8650853f140c5d3800b076a17742e6870727fa11742a2829e8e0f00542818625174e002c1da85dd0b9a407c85f8545116d140e312868301d2407c0e88f65004500563128feb0c4a005433a86810d0619ec33681d1034a140a00ac6250cea1a0c336937d0dca07447b280148d8717542e693c48c4b189464246a58f6a1cb42aa41bb8376489c3eb4625974e324439785468c47052461946038baa173432945f9974a3142227d3110dc90a7e62f8be5030630a2032c07f0c361be434e890d26520a7c03287170822113c7668f5d10bd09be1379186889b03b422688008a3717e48bb451782f631fc7b8450fa37e07fa281c1d10d6606a43b444e998e2051c61944618baa177c23082af09cb082c639446180160ed42ee85cd248611ec2308b3c89c3187c82e44dd9cae24ac10944a7a1b220a2031c76f00c5120e241861d08f64a843294145a242051224ec5fb155a179a245c5f71ecd11ce3a484e888b319fc086939883a7002c1da92ef1d9a250a050c71103a6028222ac62d0c724942227c65325d217ec977444982521384829444588e60d12221c01d002e006c12a87d2885f17f430d930901da476a0a7c14f14fa39aa1eec549164a151a1cfd25508522abc57642458a8e048c2a442378c3618742ad41e18cd211620c4c547174e115a091d25509be439a07bcccd1806339c6598001187d008e091894d004503163bb833680f7238c0ba8026804701ec0118e96815302a40918811004603dc7498817018a320c0f08546818b46a494d40a981ee01ec09180231022205c35e80c5248602a440281e1048a1b8434b8236818b048c408807b01ee008c0c48e9324d20784304807d0d7a112440b844d088a151c34b86250dc2031409a91c283132044091807b0d7a008c40282450dc2087c34b8ad081ef048c011839f102101ee03d80f7033e048c7ab80230312205c94d40f781ee2044011812307ba1bec217894d105110be8e6815b0f06087a1eec07b11e50f1626e849a81ef048c9be80f70d2e008c091807b102e40d405440f7902203dc01183c481ef01ec4088123004647340ad80f7043e1e0c37d896280f701ec1ee819f02463d5c011818880f7204435e83dd004601ec37b8771244e1a5c14fd029265101ee1ee81231022008c03d87d483c312e414f407b902e320c129817300fe1af40d881b71eae0b9c8cc807b0f6619c4341805902c6203c37088e1233e07842a3862f12cd0f76091894d004646a4408812300460e7c1e2cad110523a4c25c869b0a5a467c2a443b7843e16a435e84b9246a14b47fc439fa39a056c8e1821e863b391c0c28de88247048c01188110d2e39543834305a75a38f214ec38903cb09648044123824620440f281351ee6))) (q (q (ReplayFast.packedGroup 6 0x11260058448885f002c21746d980164d3a051c00b014513ee00584fa8127002c0494201801608021e2c00b0789126e005849a8107002c04146c380162e62352c00b16f51a1e0058b5e8453002c114468380162ea2340c00b0e6519ee0058abc83bf002c0ef467580162bb2336c00b122d199e0058b1e868b002c1a2464f80162cea31bc00b21e90a3e005828e814b002c052434980160d22312c00b24dd188e00593088c07002c4aa45ff801624422fcc00b2645179e00589128817002c20545df801623822eec00b112d176600588d28bab002c9cc45cd8016221a2d0c00b10bd07be00581ee8197002c065435d80160d7215bc00b056d0ebe00583ae827f002c09f4591801616422c3c00b1449021e00580868adf002c33342a380160a8a08bc00b022d0fc600583f08adb002c2ff456b801620022b4c00b27e9157e00593e88a77002c7d9452f80164da2294c00b256d149e005929e8a43002c3af451780164b72269c00b09a50bde00582f68a1f002c9564477801611da281c00b0abd1406005926089f3002c9284475801611d2274c00b20510bd600582f489cf002c92c44e5801618da26cc00b0fc9042600581088943002c8a9446b80161eaa234c00b2279115e005845688c3002c29d441b801635ba20cc00b1a79040e005810287ff002c7a943fd801613e21fdc00b1ebd0f7600584e687b3002c2f343d780161a1a1e4c6bd08790ef648f8a48832f05ac0cb40c58d3a0b5406243ab85aa426496f8528873b0dcc8b6438386f60e0a17ec00b0c3a174c2f282fc8683174c2ed864c860f187c9e642fd8906123a178c00b0df21c7203dd19900f50ac62fb8650832f46ec8608196853f0d5c6f3429182420592139c16b118909c686c88a284d3002c0ad906d16f5099e00586fb0abe414a131c39703cd08ee78c85e884733cf400580e5052108961b48a08844726841a889b68443002c36682f6841308e446541919cf238e40c88db283a70d5c98741bb84e24c1a0c4c2590791052e69983aa827b1054110402f8a5e00ba094c5fd0c9d044e13485d881f322447b240c98d721d12050c69b0279024635b879280bb1284421403980862632018c983127100be51a88a0802b03cc20a87b6801b249c4db833f1349002e00586b30019002e00680152572002a00ac01527fa002a00ac00d204e002e017800d13ae00bc00a800d0c061b6400583b50bbe17342b79139237e09ec86f80a0802b00bc00689d7005e00340a585df0d0615a42e6856f227207448df827b03fe0bec8de8014805f00bc01887a50cda19d4372864719da0e8466b40319936003400583b50baa17742ef867b0b9a152422e9207031100be01786db001a1d2c90b875a802b003400a85df0d06200c197805c805f19d433686e1001a485c3fd400d82263244325811300621a0c00682fb283209842b4856f1c62024464886d90252011c024804307ad003600a81130062024464886d90252011c0e9804907fe002c0178039008a0034274873f0ec603e402c80c881f3012402380450d0615a42b582fd0272307446a88e511d208243e28cf301f230ba094cc85012204a401881bb0225074e0e98231044a32ba0e9ccf30446330a0ddc4d902ba1a0c2b4856f237a0bec718823b2832181c91382f10a9504a600583b5022600c417e8c1d0d0604e40488c910db200542b48beb140100c6089856f0ad646bc12080910dbe058c36e80150cea19b40dd80f300621e6409441bb8122052e36f86dd04cd04a62b587f510ed044e0488c910dba480a050c5df0b9a09dc00583b50ad2335c6a18ca324ca098a048c0910f4a19b433a86e50c8e480c048c625022647cc04880a11911024664886db1232002c2b48090822718948f9801500160ed42ef86830ad2324436d8beb066a288c19f833b14b6489c44640db8aae0e342aa40978226216202ec5df0d0617347a5827710b9016e0758652802b005402d92b900b6005434185690ade025c36e89d701b60bec02e89150a1d036e02d80a98046074204bc05b002a275c301405d80b644e400a405b802a002c1da86750baa177434085df0d0619ec2b485cd0ad615bc2b6805d082a025c054814b14fe24b408085a1181214b406d86dd0db2192c17d8ba321be3d9c02d8069055a009c91984310e5a0ac48aa8f7108c1036e00a8097015229fc056cc091d2502a604b801500ba321426c81ba812f01745b380db0bf101766428015012e074c296892d14fe0574094852f00ba002c1da86830b9a15bc05486dd05f64b0403490df244e027c2a540a9802a074c14f8a2e812f074c02e8015012e1b74642800b076a1a0c2e6856f09b246f4517889905f6489c86f4097812e00540e9829f145e3a3a04bc1d30bbe1a0c04b80a905ce29fc2d081b7121e31cc02a820b056102a604b8023002a09cc36e86830ad215bc0544097802a09cc0e9809714fe1684183855d0e36015204bc01503a6057400583b50bba025c0928f3300362a64056890883a7074c00a802300ba175434185cd04e61b7409c82fd0ca109ce02e82678baa173432641d39912005400583b50d06099c36e8b6704e614b42fc8f650682250c4c381d2868319d4341866d02f6151c671877d057a0c1c5d7427384ce1cb42ac426780ba1734133821f221a2b42133cb670cea19b402e86e3002a099c00a817b0aae) (ReplayFast.packedGroup 6 0xf2c44d4017993625fc02b8043008e1acc02281c325fa006400b92291336242c358816706c2012402288cd223625d441d939d0e7215844b285230a31015e9538047993601240f4899300ae242c0238249071a154c2a8838f124a251c4b2873b11990926023803900ae008c64d82490726166c1a988ba8493326c02380570cc60e243d4404799361acc022890b009207a44c9804700aa266c1b78e7d1ce639646ff8585061239ec36d8e6880af338c3b1804903d2010c64d889b008a1acc02b8993061e16144af8181008e1a7c1248259055a191c478430f808e010c022830e8ec7326c01c833d12490e8630d83d8861f37ec6d2818d1c590a2e30a828b07420c3a331c24f057e187c76546219f4226ea1a4c6af26e909264668993040e242a04bc2490cc500e601c8c9b10fd016630f83488073025c02180450d6600e41e5884680731acc01c8883012e010c022805903864bf443b816706c21ab4866886e8797338c11540978072220c02c88770d5a025c1e5886f20fe219a04bc0970072155204bc0391106016443b8fe5106a3f84430865b10dd016602481e880af01240218045131100e6310887700b2015c0eb803910d61d8c95385530eca21bc43193a5071e025c3ce47658ec606dc02a476380b2015c0eb884719c6010c02287628073016402b81d70032005c02180450072211c0bc87638e5a23c201cc019002e062c566855102fe00e20dec1bd01951d7e35a8880899b04344bb817685970b2c16684cd07ad1d6e34e87bb07ad1d2e17684d88e6704042ea4495892a010c1d94411842210443ea8a2688231f541a8833f13e50da62fd872d00aa1be41b480c8869317f445c91c50a2e0afc4068cc7082e208217ed1b105f902762088904803710b400d80d9013a0d22389c6790e251ca61ba8b508017002c4784089a16243640444713a16221a4044c4b901111c1e39788ad0d42146a34cc7e110723c72283c7291f8d042608485072185140634e8501104d1a164d88c9b06ae2a6a085c10b136119b6011816c8cbf0b8401146258cbe2c420ccc107033242922f4c4e92651110e2fe844281ab03546d945a78d621e322ccc3990d3e0ab22bec5fb0852187465584f90cda468a289c6310cd909be075826e86ff0dfc463450d91a246bc37342018a5205e20ddc5431a2d04260848f3a8127080404981ba8a17040c45744fd9baa18920a2c1451035050608481408997143c2ad437794820d5c5d94369995610a414743398d321af42d3859909fa1b8218ec399066506760ce930c82df1af434d84b907ad05b64f289db06ee27bc1b485e90afa0cfc4f6850b02de278c18e816d13b22da41c989e11dca40c42a784cb13bd0c761bb89ef0b721f8c44789e120623ec44ee416f8a16276c1bb89ef06d2279c2dc87d10f921f8c19f89ed0afa1abc81689dd20620ce44f0888f16d205bc18e450b93b60cfc8b844cb86ee27bc4f389db06d216e439c8f2913b90dde28589d90996278c35b837713b60b3c37a857d109a3d244ef89e509661c544f4856510321f7c9f1450b8e521c1a265c50d06ef276c1bb85e9072207444f2817b02da38ba18ec4b31f82149489184ca85530b5c3894215855201e20a1c4d10c6d00060a182151afa35946ae80011af508560c383a11c85050e6c081871c8d0196032819f0356008c90b91bf0d6608542fe850b02860c6c4a2924101e209ec5b286db02f9050e01180650a1606ac0cf821502860c747b29337257244e45b2431d8d6646fc90b87af02b249045b24143831601940d580550046067c86781a5035208544098079237e142c2fe9089028603dc35992170d3a0c747b287af02b2490413d825502fa19ec362874908d50c760c5806503560154011819f219e06940d48215102601e48df850b0bfa42240a180f70d66485c33c8685063a05649208ba2863b01948df80230a1606ac0cf81a9042a17f4844814300aa433c40980790d66485c18e87332482144a399c18b035606a40d280f7033e019c0b083030c5a15ac289c3a12629142e4eb90211ee605647b2839ba66e191c1814215a19e025664d87a880f3451410a40659936025403287330f51019664d85490bfa02549348c8700ca145c30f82bf276644cc2d0839a80cb02540328c870a1602543999269072601e2285c72d085d01e6643893900461a740e091ad026e144c285921107ae0bbc72a80790141019601180950e66326c0db8065102606dc3999071041639da399c0230b362522186c63507b1025604a8c9b0a92248c4828c87036e040402a8e7702fe1ea4838808d0a2e082a04acc9b00460b541738e490b3609742a489231ae606dc0da81b11cee36c470490e91cb60c341448aa3012a2b9a233cc9b0a9105b60b6816f133d0856105873281b3095410a400581b2119c00240cd838607141c780cc84e7265c514827317251d1e0be82ac89231874248436394520d8c50a474589d205e227ac61309e91d0e14786528e7f17f41fd46938aca1a4c048473395e60d8c583471d86063d9238dc8b90a2e3c2c8054717a50a0bea389c1f705f51c4635e877b0a051c1e4f6833f13b51c1681c82a70bb9120e073904a8017002c24144438016110a226c00b0899111600584448927002c249406580160192099c00b02651156005845488b3002c22c449d801612721cfc00b073d)) (q (ReplayFast.packedGroup 6 0x2d3c5c88b7709661adc030902d00be0d7c1e187df0d3610ec3e6885080c32ddc5c48b4f16d6004c45f40118d721cb43558391254e01845bb84230aae1c545ce85650d721cb4355861b0df200445b5876d169e041421d86b5031a4f74329859d0b6a16dc24b84a9010e0f44174877b079a10f440e8b2905be0b340b785c916f9063608282bf05820b0c1478ac70ef610ac0c685b5069a10f4594418d8c9a1ba42d18f3703de1472082c5a926321f74082880c80c30184008836916d5030e2d882b0812327cc50e874b1435004639686b9254a06348198715012229d45408a83150a40b435b86f309661f7c3f18011105e29c48498a890d46299a048c715031a40cc35c92a501222e045c280c317121c7c0bd935f1439030e5c090af02d62872048c715031a1ae495281bd16922e34096856501861a2434e869701220d4459040c3a0661ae495286290df210d40a08e0f03aa03a403580c301e21e8421b41bd8d724a9419c84350d2e1a6c2dd81bc8673063481986290d72411c952842708c2148c19c85350a661d941f186550dc6456423d927511f5118635c86f902820a94370882d0b6a470c44f815f0b65109e0c690330d7218a423086e1105a16d418d842688c3063481986b90c52148c19c85350a66109e3b283e30caa1b8c212c4a50ed10f8e3a484a5018621b47aa8746867312cc38a85611fbe41943e542cb887a01bc1f041bd8d121a7434b903d012106360c6843b0c521ae439192a5208e1be421a855706720b2c0de865900bf2ddc5c88b97173a017c5be41bd867212e434d8e550a5a05bc86581bd0e2621c41f184610a910b2e2ab8339086a1bf4165869b0a5a05bc2a4871285971bf421286fe831b18a482386b90e464a9437c85830596109c0c685570ace1bfc34683770a362db22b3c4b91caa087c296816f037a14740938f7505de48d228dcf290fd60d5c32d8a1e831b109c2ff86290d721c8c1b092a517122d3c5448b7717221ad43078b971e521fbc3f687eb0f7e1e547d08ea31fb246ec77f8665031a2df48638310884f146c165c69b0d2e1a74344866f0ace1ae437c86ff169e2ddc5be82cb1652109c5c846ff8be21bfc41787390e0e42845c58f2916e11c1e1bb8f2916d902465a78a89165202445c845ff89e218a482386b9254a155a2b0cb49168a1eb45a5435f8b3a16a446c843a825f2bf40978afb19362c142b088251e023f3c2ff8b071e3a0d7a2b0c56121262c048b78af520860d543c1456195f2326c5828561104a1df22b0cafd1e023f3c57c812f15f617fc58387fd06bf3f945628af6825f2bfc0978b050bfe2c1c3978659087618347f2883b0e7215842928af920622bf40b48af4825f04bc0b680230bfe2c1c357835f104a3f3c780870d0b82201c57e435f86be424c3834783954a1a3c3458ae121f62c023bec351170e2b841aa8707960243ec552412f94d62bf42ff8b07025e326c58385b90fc62c14972816c8bff17fc57b92a70aa601822ffcafd00aa4a9c38a8b0119362c142f5868b0722154432b8afa8a7338bc0c28dd2825f04bc5594099a7820262192c3250a7114462ac855b0a224ef21c0c6610cca0e047f645d382fa1df48ac45758c361cfa111c5db0ba6039c20d4115993626dc08a89b9044620947808b951345088e37e8355212626744d9822303f60032111c6fd044514ee35e84cd899a087a08ac72d02291326848930d0d3a1be42fe82fd8a5217fa106c07308d1045638381150c4e08344db800d06aa14ec4ce420da54e045438389b70a9a26b44d789a706a240f44d0800d06aa1a2c4ce81fb1365045608a8557254d045617e820d0b3a045438389b70df212e4360869b1caa14b4134923503e20ed426442fd841a045438386f9134e1ae417e89ad0a92133625c869b1caa09a415a42fd85fa26ba264c57513650bf638389b7207a1a2c38a89b2841b0454106821f135908365a092a6822b26ac08a89ad206626a44d787fd0fc620bc38389b70e2a2e1c4d941158d0a26ac2928707136e1be495387151366424c264882b105e269c3e687390bf6045479189a9092e08348d389b4822b143c24f857d05fa045200bc01709991d6e00b875a8037005c00d40d9802e0362388c0170e2101ee00b807a802b005c00a43c9802e0f22062c017018910f600b843c8efb005c46f4473802e11ca2d6c0170b591dee00b896c8eef005c4b341eb802e07aa3b3c0170ecd1dc600b8b168edf005c47c43e1802e0f823b4c0171289037e00b80de87a3005c1e84765802e2b2a3b1c01715750aee00b82ba8eaf005c97d474d802e24ca01ac017006903e600b80f88767005c1d94379802e0de22efc0170bbd04a600b8128841f005c1074607802e181a121c01704851d2600b87d88e2b005c38a46a9802e1aa2359c0170f7519d600b92408cc7005c3d145c7802e171a2c2c0170f3d130600b87968797005c3c2437d802e1df2187c0170ef50c2600b87768493005c3ab4073802e1d3202bc0170e91009e00b80268093005c03940398e5a00e2023c01709be047c1be40458df21b0426c85468073005c16a869d0bf6186c37c803904961b042b7878509820802021c3fd01b500e616a93510d3a17ec02a838d254e004c85e897d0df21ae4953872d0fba155c56190170ce9006608b8f64802f00e41ab8043008a326c3598047002e) (ReplayFast.packedGroup 6 0x294400188391fee1fdc37d8435098a13c425c86bd02de284c28182db016a07f452d85ef1e2215dc27a859d247e1d7c0f7413d8a8204d45138541026e0e0c50941378bf61bec2a08a5100be187c1078a3b02de0ef209ac31f018f15043d440b5816a27dc4fe8359140e326c50280c71f4e27d2063c9fd016a27dc1ac8a0719362814211861325e23e944fd85eb140245bc1db40b593fa0d64503810b016a27ec35784b3173e1fa4063911713f1031e4fe80b513f612cc1ac8a07078a04d40b680c7140a15044fa901d1f4220d41f140c7818e27cc1ac8a0713fa02d44fd84b3078a1abc5cf88250dfa424c2a4828f140104d61ac8a0713fa02d44fd84b3078a1abc5cf88250c2a4bc47ca8421107227d47fb8541140a424c500903f2082280c2ce88a513e1031e64d833f140902d64fe8359140e02d42a78115018e27cc39e83c2818f02d42a7811506b2281c1e28c9b140a1524214858702da0ee487b40b586b2281c4fe83c5016a045406389f90a8e151425884290c0a19844f9859103a20632063c0b5022a0d6450389fd1d5e280c7f28839106a3fdc7d0879b11460c04296869b079a20542ce882702aa085c1c089f2816b02d445183b6816b02d47578a02816b0d6450389f10d6204dc09583c51fca20e441b8ff70f2a02d41e685050a2a20541f2859d13e60b3c1bd8311062a209c0508368816b0d645038fe5106e1e544f886b102560f1405a82cf06f60c4c18082070a8a05b42148f30816b0d6450389fd1fca20d47d088370f2a27c409a91b30256062c1e2884f10a627cc05a8f31018e3e2c1718429091a03cc2a2813d046902d6358816d0706081c189866505a60b4419280b487cb3f9441c8ff70b161d7c10282e302d90ba617488a2878b0d6450383c507c72e544f843c587721c2450243b9906a1cdc4fe84ef21263e3c4fc8a0122de27d21acc72d07720d64377816c86b30d644fd83b926e627dc4f883c51406081c3ce89fc878b0ee49b989f70c2e0d64802838d13e627f412683c5002627d21e2c6f506b227ec81687e3083e280479c8210877304541ac89fb13e204b437c92a70d72074464d8a0507720504707435986b20f0e64d8a0486b31bf4396918104964aa41dc811503a20cfc78b89f30a8e12e41ac43b7993627e41db8a0713fa2814518907e876f326c30d872d1466151c1db43b993fa1a6c4fc86fd0a8e0edc2a989f70b7a1c5450043b783a20e9e3968e9286b30d6430d86fd0df215bc4f8836d1e5a15242fd824907b10d66129835886bb066c0e840cf819e187420d42859d5a3aec1428dc485971a7416542f58df210ba121c4a904850af63208680814b18cc05240e58912039215dc66f05e9074e01181d285430a8c1e2429b8546126a0c4c5fb03110a56215916a80c31bec030427380ae1dba121c0e912dd03960728602842f1bec2b441df8b42199a0edc08506b906e64a085b117a505462998535009104ee18186710cf2090c3714083a116020a070c671027503362a686f90e5a0bf41db407d8d661d6c26c81df061d01c61d3924300fa44ac03884a1057a1be46308cff04e60dd44934071874e490c03e912b019a01c407081510df201e467f40e1874e033403891ef248601f489580e10c4e01e47258185241a37b20a8d26923de10a4921802301c2075c80f81591261033664380cc80e3187c1d380711a82490c9348609004606e4070820d241a008c16c901f1ec903360388023074e490c03e912b1cee24e406681c480e30e9c921807d225606a473b815100e20a6c56a4071a48649a43048023225605440dc80c7035224e4643869d041a040c03886b90aa906e6844829503cd01c634e924324d2038403886bd0ada0bdc41385a9042e1e040ed850c80e3048425c8071057505463c48078819b1a7492180e124d246b40a8921105ea01c415d91ef247a01e2038c0710a561aa203ec3a7248601f407083b90046069c0df81b9261a03341c983a724d20ee40d392430046182414b82a104ee24e4179892e87733d3c25040cda6e60332111c47d0bba088c23a43a7874e248c0ac88ee85eb19dc25c82f4874f08741d381a9116d0e9e0e8821c839b205c0e6400587ea00121bbc8ab0a8d0da634b854686bf163427440fb8ea203ea1a6c3a707e60ee219cc0ed00910bf634d80cb1ca90ba635e84b9056a140c8d9410b85d205b44c0810b14b201541c58b56821726045ab8c9b13022934085837515ca0ddc19c82fd148d0ce653c82e902da187c39f841d13022934085824f0bfa3f4c25988351f1e3e84515853f041e059c19a42fd89721af41a642e993024d6c1748a2105aa0bf408582810316326c8c2937a85fb0ba45108c9b0c361ae419c84c926f5042e17e86850216260419c859b06aa273219cc9ff06a22602085c10b05fa260435e833909720d36281935a8673283c9538a5906de26045268c9b15ca0dda17eca2105d30cfc4c042df9cee06dc74742bb8576093c304896b04ee027c0fc804885831be434e909105fa4c32158c6c905ed0a3e300805e83df28ec1f28a5e83ab0b541f841bd9936292419f8a1c80f7221403d418d87322b72088c111004d04be24f861d0bf6147c6554105857e093c9c94087a1aa075a030c4bd05ba0f5a02fc4290b21004602f80111721017e95387150c361cb435c8551254a2c0c5cb8b89025e)))) (q (q (q (ReplayFast.packedGroup 6 0x36e17781432621006636386dd0031010602089c6815b2c6471f82891b4100f664d8b6106ae284201ac62d0c720f62017c00f005e0b5432a86fb006a1b2c36f8018806b003c017817d1ee20b5419a80ad006a4ba406d82d50d3a1bec35e816f09d200f423840db801e00bc01a86530bf64ba44a4817d1ee20b5419a80ad23361a7407380db0a921ae417882cb098604f407a40e78ca617ec95382d0806b003c01782d502fa0cd40898f70805f003c01a80e701e60d047b8802f02271a7c056c1b71d2d00be00780f30c9a17ec01a919b05aa1a7401786e10a920c92017c03501ce02b401740f3806a039c37d802f023e18f431885b101e63dc41ee8e9681e70b5437d858502261a9417d40e7801e0b5437d83350982176c1a086a50e56044c17d4035805e0b5400786fb006a0cd42ed83410e56044c11082fa806b00bc01a82d504821a744968c8f2622019c02181e301cd00d616a869d0df61af40b783d707960a8c227402f85aa00bc9a8861b1eca0904007803505921da42fe897a806b00bc30d82d5006a09040798f71001e1cac7a5838d058e4b7c0ff40f38656015201ac2d51e96003c01a8334805f0b547a5800f005e03cc19a402f85aa3d2c007802f1ee203ce2ed80358e56044a017c2d5065603cc0178e9705ce1af41cc82c3059500be07984f105aa3d94098809b001e1a7437d8163022e0ff427d8677097200bc3b280350732062c1bb8844822f1b3c1eb40f386560b54073ce9701b70b9c2ac40cf8df63c2c073852f019d00f616a86fb02f24b7c2e687030a5100561438db9050636fa007c00f0d3a005403780670636010c01e83c90c8a209a021c72d105900f60078015063615e40ac8121193600f424f8234807b005418d8579023a0b5417d800f007a07dc021853d0c66177c1dd40438bfa005418d82d505f61bec317864903be00da01ec15900da1bec01e862f0c9219142d881ff03ba0eec24e80de807b056403686fb0a7a18fc1dd80df0146111c12e90de802b00f418c800f0d3a16dc41382d50482010c5478579002a1ebc1ed4043807a0c642bc800f0d3a16dc41386e90e5a326c06d403d801e0b5434e86fb07a200f435e8309079605bc2e383d70ef212fc02180f31eca3d2c098811707fe0c54965823703d23cfc15683990e5a15342d192b50925045e1e885190812012425292b5068a3a5a079c6bd0df6139a021c663023500f61e88c9b001e0b5401e92a7008603cc0f18f71066a1de41684043807a4a9c1e88c9b001e0b540218f4b01b715243d780de808700f406d92a707a2326c00782d50d3a0bcc08b80490e92103c25187bd008645641f0815504f9036e01e92a707a2326c00780db022f03c416840db85aa0bec1e8800f00921d2420784a30dd21ef4021c6330df6010c0ff856b006d010e012801d03ba10cc1a2403d807a01242518014807b129400ac55501b60152007c2d50d3a1bec20a803d022e3d947a58163002a08f4024800f094a1b7c36e9159051a3dc434f82ad0732010c823411785aa057408b82410c0d045e08b82d50d9e0bec363828d0d7a1b2c35c81ed02ba00f420a915927620cd4080869f07324f741568b13010a120c1a1800f03ea14dc42d8494822f0b5437d811683db0b5437d90911ee24b9c08b86cf0d961b1c17d836922b100f616a86fb03da42447b890cf04be07cc08b8e530d961ef436391590d9e00f20f9c1ed1ee2176c8cc909105aa0e0a0f6c41505aa4ae40f681b703e60e04254837b99361a520f9c1ed065610540ae81f30bfa1d8c970827b03f20ce20f9c6fb05aa045c0f6832b1c921b1c367837b06d20bea0f6d2b91c92105416a869d0df64c3419a914b0bb6179412f838302ba0a8c08b81ed023e136c96983b303e613ec0e1913109c50e0e7b28f4b002a08f40ff86dd24e10906120884a87031da47b2437b85aa0b9c95c919b06f63d943b3869486f70b5495c86fb022e1b3c39a436981e6461a1b1c4a111e10d6e0748622844b0d8c1b7822486b305b41ce836b14290c96339816f0d72037a18ac2d506120b9a189c52d0d7a0ad486c8a64853f0a7c08a41cd897215ba0a2c15f039901de0a2865f00ed0c4634e86e70d76232a171c5cb131d073601181cc85a72c6472142d18a92037a147c71101bd09f60f082358a96037a107c5fb08b907f637c83a0807b05747ac88f7130a1c5a01dc03d007507be2fe827c82ab3dc41e78334827b4e9c04292db020211ca063c2ef09a5010609e89d50006031c38a8040818f1be439681368083031c4e28003027a275402089d3111a1a2c51f865713921be4396853a827b04f48b7888c827b000c06385710e12274c51f868b210a3e9484989c9138a20947578f011fca274209bc57d21cd04d6376857c818f000c09e870914a1010635093868007010400180c706aa2752020c04106b6031e06385411275031e2a0800314c6010601c80c6800704d40018137008227042f9916f14461a2c1b785a68083055409b800303de45bc51f8041111907be1aa800280831ac434585a71e1e0e0c1c28167008204520aac003027b0d544e5413780060d544df40038a8204d451381370a8204d451389d314a204f4001883710721bc40b68155149212cc48f8a3b22de296c50981ef0cba02d20f7c78b09da297c35d8503031b16149a441558a8204d44e9813d144e) (ReplayFast.packedGroup 6 0x5b4005837f0bfa0cfc12682dd06ce1854358870f107220dc3c58795106203cc1a040518dda187c04a85fd1172093c08e400b8016042a027c6bb0b5a1b8a005c09100a228a437c804f0d724a9c396854d0aa6074404a84fd02f604542fe800a812301445148597024e024434580d2824f165c2f580d38e2a288a048ca1901a6014451486b90df2013c2cb8a1f0b3e465432b8a1b095a06f404892a70e5a0bf429682e1043e1474152812681a728640288a290b2e1c549538a230aa2287c2f5868b0cae06f2028c59700a2285c1328a1901a6287c4128f8f08423f3c7f2880708763abc0de42658b2e014450b85f1068e184c3868839106a1ee439b843904ca0ed43de8a2281a7165c0288a17208609943478a23016a43ec04a405180a2165c8b78a230bd60d1c19c80d2868f165c35786ad037a10ec7578a191f4a287a19cca1f0b2e0ce4511868b2126421441281bd1e023f945624339a2de0142069c0510b2e2864309870d106a1cdc849916f144501462cb8a1b00a2034a11dc6b904750aae16c82d70d660ea41bc428985120dc41b68ae8851329b41b58a768493187c2fe824f117204cc082407d8df601f2055c0ab0c3e094c37d85fd023b04cc75940ab823a285437d82490a4202ac14442498b260afc30f86fb0a2e17f412480b50d3a4c3400791330abe0d7c183424986a20b7208ec5a9060d02ae53086fb0556148451e860f14a6145c12487ff1ffe1fe47d0841d057e187c3fe8a4506724ecc055846f02de047219ccf3f1e890aae15f85931e7e4b8a144c2bf0c3e298435a8a3d0c1e0a2441e93b324ce3aca144c2bf0c3e17f412986fb040a3cfc2c493930b3a04cc18342878bf61d9c328427585b20d1a044c6bd0d3602220eac1d514a508f671390ad1df106760ce909083ab0d5c143419388ce3a4a0c6c6fb03a9043e95d827516ea474c2df84170671032e6b381931abd031600681b5036e06c436486d50dba1b6c39680c50aaa032c28e8467021e0c6418d87670bf60634805861f179217e43b292bf080e21d20c6c5fb2292084c3ee8119121a08d2065c72d018a032c2aa410f8a06032e25c82f2818b1b24062850308ce063417940c58c3a1b2436a80c508ce17ec2fc40c5801a008430e872d036a06dc0cf831b0db6173c46b865118ea01e4087900b080e4afc92a8466801b1b2436a872d0ab61564006817b0a060b54184934908cd0036396855b0ab21b2436a86dd0db608f40628113001a0aac24280cb0a3a299433e82830d0e2a3a065cc75019500362ad80210ab2003406585e10a2100360e880c50302003211ec04d08cd03661798467097a12ec30480d907b108d6179919f08cd00862518424803b00740108262844307b4144823d04421a9c11a40039936000a1e9cc9b12790a7e64d829e8023326c008404599360112108cc9b04210f3e64d84108377326c0dd41d39936074a122cc9b0489003664d800c8797326c51743c59936208a1e1cc9b15690f0664d8b2a8533326c14c43bd99361d4a1ddcc9b20e10ee664d8878876f326c5ae43b399362c3a1d0cc9b15290e7664d8b0c870b326c5d6438399362a421c0cc9b14f50dde64d8a5086d3326c4e943679936284a1accc9b14910d0e64d8a428683326c52f4325993628ea18acc9b14590c3664d887c85e7326c2a342e799362a5a172cc9b15250b8e64d8aa085bb326c53142d399362bc2168cc9b16a90b0e64d8a88855b326c54f42a399362c52144cc9b15bd0a1e64d8bc4850b326c53942839936150a13ecc9b1519090664d8aa6847b326c567423599362b22111cc9b14d1088664d8ada840f326c54e41ff9936296a040c2dd004d0016279800480c7100c20283f8801305f40408d8e800b0014004806283eb18d4320852883e701c468b41ed993626fc1ab8ab883bf3c0c373404b9936008c05a82110095077635d859526b2140a0b5d30d02d64ce464d80030df60b540b7854903ba077c1ab8c9b06a62b220efcc9b0a9217ec8b786fb05aa05bc30e849f0a1e09742c285030d76017431b867b0ca20af49428245027101762fd861d00b907768b781dd06ae326c7588bc103be2eea0eecc9b1d62077464d93e30846247c3f08357162a2b7c5cd8bca83bf326c211869906ae2c345df8b9b159d05ae64d86fb05aa05bc986800303a2156471c81df02d60a7a0efcc9b261a000c64d930d03bb0d5c1a98ad2825f0e4c73e406b80ce01ac1b080790c3e1d949d1405d9956017409740978bea025a0edc6490dd1010602089c282c7088c3824155861a09ea0a1c093109104f61ca81130a7104c698681750e2101f6012801d00f9047651e8a6107a6292a08dc6790d9e3d9208bc6371ec9044e2c788fd06ce1ca2087c3610df6175c2f180790eca0aba079c2cf040e18447c240ad815a0b4a073cdfd1b52064c73440d18c3e1d0a04dc16f0ab1026600a8284806f187c32892c309160b8a00bd0b503a200dc04281790202043c0838f9b00a64c2c04d85490a8e1a6c27584e911920f0422886b924ae076c7cd8085002e05ec250832f20ae176c06886d90132419a04dc08502f204047cd801702f6014c250850706ba39e4193905706b100de042817902f6014c2508e8f10f6376c74b809b064e00dc00180e7016a0b9415b8e6e80071524001854681cf021438086f70e8a21ec16a86c91ec9)) (q (ReplayFast.packedGroup 6 0x114433488c90cf2000c1fd869f0661055e334914302ae085a0e9c1d10f9e074c0c4418f83a2001c0c88189031a436485a846705e604140c78003038a074e25c862a838b1a6c30488c90d3e0fea0c7d0b503120714315818d05e60624082846703a243640c741c5831a42d41798189020a119c0e890d90972063e34d919f1639033e31f80ce831b07446454189831207449538395019906260e8837b000e08ac06692a707320a5c0c4909882ab07443e7414b9e1615ca064cb3f1cf1028e03f8fc500fe1bec05186c70da61d1203fc5fd04a61bec046807f02a9028e0e8872d0296156406f81d10e5a001c12986fb25be119c17980a3002a0ca403980c9073101ce34d84e907ae10640398247041d052e39682530df61af40a5850f25be156c1e1801b07bd052e0e8872d25be119c74786bd04a61bec2ad84430c9e0c3c88a41158bc62e8a066c18f038a001a050c6bd0a5a0c0434d80a1019a41cc20685b10295033635e852d02de0c0434d80a111b6401c96687dd1ee90246179846708a648d201fc6db16c5005e16a869d007207341414007807a03341c086b106de02440ef82070aca00fc1728691000e0e8400b827d209e0b9a00bc4af0df603341b786b10de217ec0f68839106e3fdc3e688190d0a14947c084f7079a0c2c0f482ad0bda207c00b859d0c3a127c214805f151e149c2474007807e0b9404886fb0702075434e82d5000e07b441a8fa10d7a0c24173850f0ffa005a003c27d007e0b941c080cd06de001c173403f812200fc0c681d3022900fe1c0809103f207b441a8fa103be081c01f83a10ab20b9c25981f5050a0b540fd93e3002d07ee37d850f08ee0bfc2c2867b151d07e608a81d301221bec16a81f902de0e8425982e683f309f41c080cd06de224c17341f5819a1ac4378863b106a07b20efc1df053d07b65ca80cc83bf02440fd81d5850a0d3c08a41bf8752495c0ef41bd807a05b40df8241037a0e34151836100464c3403e816707660d241ce41bf86a605b20ded0910cd9020616d80808287050c49c41a7a0a20a843d3403384fe00ca00dc6090035049e36b8126832b12f413a4077831601da0bcc3c507a505a633e82ba829b12ec14a413186c2085200fc5fb073d006e00f801a824f1b34134411d8d7a233a086d3730e49041626b810881cf039c32140f3832a1dd43b985c10c41039e9cf90bb13320862072cded030a392a06ac44b02c502ae23380ab02f5034e25880070b720c543f1850f1fb20c92068c0e50471033601f82e281970c7c02440bb8bca4ea2055c32b0a1d00fe01f809185860cf408a4041893e0102031c72d0d821be4266869b0a16033201fc11503a6045435c861b09920d4c111402b84e20ad200bc03d0705005602a84671d2e17ec0c592db0e82059c00b8d33005605e463f8073040201fc0fa900901461174305861909be23b410d8e79002a1894144939b14dd00ae23380171a6617ec34d843503163e6c0bd8741021a040408384bd09d20adc0b7867b029a00fc6ed8e7909d608d446486bb01ce0fbc74a802b0196111c297823100c603541ea82890c4a230c2b190f30f39005e23385fb031605ec067801680af1a7402140418df24a9c39680550bf642f4068403d80ae0d441aa8357016a00f408a8e4902da02441c680ab03f601040ea8a0d149e1afc387404180ae0d441ab80b5007a0454055807d03f60d54048838d067e0bb4020833502ce02ec5258a5d23ba3df484940bb80ae0d441ab80b5007a0454055807d06aa024419f82ed00820cd40b383611416433203ec1310d7a01f2055c35700ae0d4405a803d022a0d54048838d067e0bb4020833502ce0d84724816d0df6272c0f689d50d62446c9ce8835139215ec0b789c680830d5c01e811500ae0d541a880b501220e34724816d04a6097412f89cb13aa1c4430a89c902d22d3402040919c9205b47b89199219e424412f8167139607b4388836b139216ac02a89d4807b024405d818b06ae0cfc1a88057016a0bb41aa909902ce00f44e581ed13aa0dbc78a403d831642640b3909d03f60d84527803d1e2a2972048c18b06ae0cfc1a88057016a0bb41aa80910176275484e80ab073102ee1ab8057067e0d4405a82ed26a205b41b8818b03a200e42338f2c81230d5c1ba868b0bd60244505878c8123015c1ab833f06a202d4176818b0e1642642b892df0d3a1bec0b786bd0e220eac1be807f1d660e6202bc3570091014625d84bd04c6015a025c027023e1d32024c0d30016012c05d82dd009219cc35e86bb0d8a06f4028834102da0cec1b483070122145c24b8325083a45f2076c06f00ce14c41e440d78d620d9a064c2bf0c3e22e436292c281771ae4024409182da093c15f85fd04c2187c1128307151e119c048813308ea1c9c082409188ca33fc6a28cd9072a0e8c117818b181a035c15c875d01750126025872d00a205b430f800b012a08442fe82bf049e09dc0248f3f107a164c9d98395034e06fc1ed86db050d01262fe82bf049e09dc0fc869d1d66187c2d481e9060e102409980ed0cfe1da402492251ec90146112800b049a034c16e83670d621c3c1678839106e1e2c3ca80f305160c841a0404b812a02442fe805101a64a9c02a861b02da002c064839106ce0c942a8804b037a1a7439d83410b52004c83a8ba081a70cfc005409180a2) (ReplayFast.packedGroup 6 0x16e00982f308ce17ec1de869d05de1d9c02683d70c6e05bc09386b91fba1552026c6fb0bae1be437686db0ca202541dd83072392082c63a403b848a1552016c02d0bf6481c0ac8f7300260ef401187af05e6137c02388751516120416b867a805b119c009c087240e021c009802d235a01c405381c30382155401d85fb026a02e424f842910b64ef40268833080e16a40df403b805a01c48d680a700ca070a016c0a700461af401686ed00b603b4273402d8d7a029c011869d010e321c081802d097214b4090907302de08a406382d70e9e16dc2da84550f621dc403280a0805b1af405380230d3a321c0818013010e484415884e70ada01c401d814f0382070c373806f00ce153c323862d0c8a16c42d484550112020c2b5820312121ddc130859b1dce07dc1c98227005a0a04059878f1cc502ce20083f71dd9029e00390d903e5016e376853a8027021c37c872d0026092c00390d906c5004e8d680d1235a1cb430d86f9010e008c0868055071e004c27c85fb00c9004e35c861b0df2004c17a80a6802717ec009883301ce02cc254805a81671a7408180830596079c1bc856c810f248c05985fb010e1ebc89f8888810f02cc065802302b23dcc34e87af010e0fac3aa845b085610b436286b309a611aa068c1f3000d02ce05980cba1b2001c0e881f28143070c90891ad01fe028205ac095022a4c02059c0651b16061c72740b1838e06f2055c079025d026e25d82f2812f1824127820d08d2115c0f381f70bb21fca048c0670ad1022690891b1075a0f1a03bc15b1ede01dc35e86cf01bd01de14d826702d2037a024c061127221240488558803b009400e403d979a2f3a015c353007a088200bc0950a2e0e4a008cb6f06960e12005c09b05e5000e01e8011000e002c16e837700921bec00b8369000600ac0b6838700ee02242ad82371d5e0d047da8839012e0c542fd90e7095602e424f81370a1e490c15e8c1509f214245b180810cf5022603b803d00160b740088007005605b41c3801700060ddc024806105d2059c447834280ef00f41bb800b05ba004403b8006805700f41bb8011000e002c16e802b00ef0d642ac806102ce03cc1b3402b811200ac03b4089807a002c06b82dc8057012412c8017000600f41bb86fb0022001c00582dd0bee14bc1ba80d306860c4c015847f0ab501de0248259007a1bec03b83250a1e00f418a80170006042c1bb8011000e002c16e92f3164e0d0c291808880ef005c001803d06ee0124008800b05ba11942ad82e912420d0a008c049007a002c16e801706d200440b6861506e62e3c41c878b0fb608141b384ed00ed0046724801080ef1f741a0400b8016004600b83d28017005c001803d001601241ac86b90a0601dc00381d1002204b43158e0880ef4674024400b80162b34024400b807a005c001800b064a153485a400b800e1a7401e8377002e000c08580cb00160bb401c81cd03a20c541a1801106da126473b846d0155005e0248105007a0ddc37d85fd00ee0b7430d85750d72467439680110e2a0b04068800703a208ec0ff80b50d260d6400b854d05e602cc1924077820a00f41bb82530df601dc094864f0a1e11fc18a81e906821ab430680fb1f3a0d640b7834280ef00f41bb83250846184c082870b063e0ee4186855b0aaa03ec0c5859b0d7a3e8c34c8367016a1efc3588b9506de0c5c16685c5116220dc83d85af068612d425b87910f2a059c09580770a5a202c1758a6503b20f3499e817108de02c40b64105807a0ddc01e92a705ba03ec1ac810500c207440518e96820b00f495382dd00fa0d9c05a86b1172a0dbc18b82cd0b8a20dc1a1879522f6228a07dc2530df600f448f83250c9e143c20e831525e2131c30a837502da4be400340ab871605b2031c3290df60bcc0b780ab0aad0176017817880831d8411f8654803f17f41278249057e22e438d8163051a4ee2008c01f000e0154020803d00220edc168838b05a6065c1b340178e5a4a9c37c8063002e14ea020c03d063e1cb4003888b076d007e39692a7003e154c0e88192803f4a9c2a9854d0e5a1be40098fdd195610a4020805d0a26007a06ac61b0d72102a068c5d101a2052a047cee108ce01840e584351dc20354262808f146e121c23c8e1b1c9a3b7c76e8149020a3b5c26f84531bde03ec6c341059dc23b7c0668e1b1c9a072c071901f0292131421a83b5241a03846f780fb1b0e1b0c0d180fd9eca0f3a047c0d5098a072c0c58435011e3b840668e1b1c9a3b7c07e81051db610fc279876b00ee1dfc6f7834d09be3b5a082c0e320ee485c0eb83e702b21a6c1d884ea81ab0bcc770408f87863b82030c189031a43640e88109028242d41798467020a035403083cf0d3a07440c4818d21b2001c0c8815509721bac26c82350722023c15541558d060f3a0a0c4a1163904260308048820b01840e88e8f0092041433b80d500c20f3c34e81d10312436411a84a70e320e52082c061009206340e88007032212840c490d91639035603083cf0d3a06240c6810880c307447478189031a0554082818d031243640c7815503a6055c281846701aa07c425081d1163a000c30481c50d3615a419880611192050403684ff1e560ebc0f540d5888e0354070833082af06340c784a103a2062486c8b1d0312063486c81d302aa055c233810503c2))) (q (q (ReplayFast.packedGroup 6 0x8c90b80430092007435983e923420f9a021c01b05e600fc01981d1001213540219299035206840474043806607440118009007646fc2fe8001005a006c01f844107b2186410c81e705e6133c229800d0086069459c401d801200cc0e88023001a012400e8044809300fc01981d1001217f42169299217e06a40d08e01011d011600d82f3007e00cc0e88023237e485c006802704e60a4c3e189d71c0222cc12140438d66044200dc01b000200b401f850f001200cc0e88023033a46fc01d85fd001a09ec8b180e923de407c07c842b03fa005c03c80e4803700340e7803303a2008c004800d204200fc01685fd000218d400d83d908561d3201fc467007e00cc0e88013001200cc0e88023033a00ec006839300f22c8a01fc00900660744011819d237e485c01d802d0bfa19d41ad926902a6186c1c98065039500ee01680090a2e00cc00681d1242e46fc0118043085a10ac359803b0cea057c7b2403b80660744011802d0012010c30f8001057e00fc2fe800d04f200ec0fb81d7041a054c0ca82f3116d010e01980010c3e002415f802d0bfa0d6c980403b801217f415f800104f200cc016851701c603c49dc832307d500b601d802d0bae00cc0048001057e074401fc1a903560aba016c6fb079e19fc2eb80330012003401d82bf1aa200b47b2403b8df21bec00680790726307c0c28c54806700cc01d80430cfe175c01f806100460024006804d0dd9010e0198467190d00ce00680450066119c10e4033801200ec0308045006617f4000804907b200fc011800d026649a42b983eb27721b6c2d4820880670114021803b00120184011930d00660e4c45440498086002401d806100464c3430f846700910116021800900760184011930d0002143c022861f12c200ca022c00d127200ec000800d08ae2c72021c03b254d00fe01d800900c2008c98682bf254e00fa01dc00900761cb4021930d008a0afc01f404580761cb4000800d00960bcc2338057008a143c22092350aa9011602b803b00860114025846705e60024986869d0e5a000400685170c9e00cc1c991ef0aaa114c4f586ea80af00ec021804b08ce002400685d70cfe01360268f64809301e4024404b801a24e2024c3931ced01160048043261a00ec396800d0279010e01d872d0012000401183cf00860e6419b81290ab5010e1e786fb001217f401d872d0002008c2ac8007001a187c2ad8039088a017c09f821d056a0c1c2b581bb0da2024201dc0430dda000401d804500460f3c18e800d0c36050a022c009058a0b1c006930d007e1ae4165815105e624e201fc009001a472403c85388077010c01f86ed0076010c0008023063a0f3a021c6ed0012003402c8938807f1bb401d8009261a02aa01dc001001a186c49c849d08cd004e30d872d0d721c82004c00102f2435c04a4001801a178c2ed8001002624e442480930cce422c0048b63018601a439686db009225040114033801a0e4c03c88bc802717942ed873f079e00042f1800d12722124135826d1262113418d8045021d00062f285db0bc600340008061254e008c8df80130e7e094412a851710ca0e4c03c87dd0086039401d846705e60364016804b077e053408b8931246a49541f680e08027003400080610046004c01d80950af2003c01f4013a04225e44eb8f6505f2324c99b4001800202540008013001a07440d581a9237e09640de897112f2273c0568033176e1fc40c189bc805b407c36d80f125850006006802d0bca176c39f872d0bc6145c03c91bf10ca07440d581a9034a008c0c5806500860004026c767008b1b6c96140018bc617942ed800d12620002021d021218900b62f285db005a1cfc1e7803b204204ec7b2403b82fa174c95c871c805b02a401690210ba500b68df81b8802703a4845400d802600b4030803b0e5a00341ca83990df6096401cc55b0a1e119a006c02d007200ec86c800d000e060439680610ce61af4362855d0c3a11ec34392c316c60ccc04a400d805a01840098039007601140068007008643640c083cb0e5a0ef428186e70226191c63a84a117460252022c039005a4364003818100260f3c37d83310cf2112403385c2808719c434e8331079d00ee009802d00c20ef4021855b002600b401d86ed09420912021c6ed0d720bcc1e5869b0f4e0f5c177850a807700b400390d911e200e60e8802d805a008c01c82ef00261a7401d804307ae119c2e787670099010e33e84d105ed00ee01d80390d923a5a01cc013004600e41e580568073008c009803907961a74372802300260bcc26880390a06137c0908467005a00ec1e5869d0dce16d43a4862d0c8a16a42c08043235a0c047738071041d010e0e180cd017e0e4a01cc02300260bcc08f8467005a00ec3398679007205bc0b591ad0392070c42b8393054e025c04a40398cf2008c00982f3023e119c016803b008a00e48d681c90e320434182403b802600b4011869d08ce0bcc1e585fb0242016c021806f0076127c32288270aa900ee00982f3005a008c1e5869d00b6010c0b584df0242119c01d866b10ea01c43a4403b802600b401184670bf60bcc090805b07961a74021806f02d6020c1e58043104e155401d861d01262a3a041c013004604842fd83bd0cf61d2416b804700e3027c04a406f87960bcc3748e550e92155401d80eb17dd) (ReplayFast.packedGroup 6 0x6f404c82190b520772004c00d00022434000800d02020024092801500260f3c34e817f011a022c042801100360d14249821f0016005c30e84a50946008402780650861005e0088001001a04040bf808d0116006c1a284930012049410f926b0f5e00540098555002e0722005c00100120034080817f011a0044045801b092604941a2821f24d613943d78015024612a49ee85550015006e0068011079e19cc33e86ed0c9602d2008c001001a04040bf8085011a0054009801b003e00440328490802300c4000800d020205fc046801b003e0024092801500260f3c34e80110ce619f400e852d20e6209c20988e6803b00542aa8052802300c4000800d020205fc046801b010a022c03a8009024a0054009818b079e1a74019926b0aaa362c7678ef51c4e372401480dd028e007435d857f21f23bc400880b7047a1d643658b471df500761e7869d00020034080817f011a022c018801d0bce00b200ec01d0dc900ce35e8e550a5a0072018c001001a04040bf808b0fce00b60f78094803f17ec22f401b800245240068101001204941e784670bf6011a006c00d0066006c029400d802a00341e7869d000200b40198031003e17a401a401f8c3e17ec00f403588ce00b41e7869d000200cc01884e90c3e002448287791ee6075c05e817e8067005400683cf000200843b38aab107e119c482402d802a00341e78079072600b40108767107e119c73b402d805a00c600d8015001a002436486cd1d2e3dcc32a402d806217ec0164031802a0e4c03c801b08ce3b82016c015001a007c00083cf0d3a13a40bf80850036023424885e90632452410987dd072601e4009818b00121d5c08c829905e623b493588c11c36371476d80050f8d006e1e78015001a0c6400980090d3a00040cf81b700ca17ec1e8801b003e187c30e80790aaa229c35e85e8803f0f3c34e80010baa17e415b86cd0c99006e1e78015001a0c64004801300ca0f4400081b5036e067c33f86ed18ea3d2c06286db00f2027401b401580024a9c8e88054801b003400a839b01f9005600680310fba004c00a8009079e00b400d801f0e9200ca00fc001036a01ac73c401b8026003400a801f005a00c4000800924d6062c1e7869d026203dc01a8e7d0c721b1400d4035801a0f3c019d3371ec900b60188001036600b2018c3cf006216dc1199337027100c61e788cb0b520c42016c3930c3e4ecc04a401f80120f3c34e80010d7a209c37286390b521d24104862d0c8e01ac00f8393035e06cc0db80bb04ad007e1e7869d104e1af437286450c8e16a410480090e92000400f8107035a4ca407a401f879e1a7441386bd0dca191432380090e9216a4000801f036a030408e401f8d7a062c1e7869d000203d407b85e8802b00340098009000206643bc8feb06ba3dcc00a81d6803718b42fc401583160f3c7b293370b5208240358364801b0034009c1d1000d00361e7800103160034009890503321de41ae92b913ae46fc01e807909ba2562009c3cf1eca0b649948000801b0f3c7b282f308ce14b426a867f079e046c34e80010bf611642f483c108c6155495c8326801302542fe8009079e1a7400080130c8e18c4376800d0d9617e2006c5fd0012004c32386ed000218c429483cf001a0afc03c831b06063d94080815902420bcc16f8176802717f400483cf06360004009866b266e1ba431a87331ec9004e00481610a6a17f400682bf00f247241798e76801317f400683cf06361a7400080090b52186435d86e702c214d41798c870bf100361e7869d01aa0002004c00d0a6a0bcc0048e8f0012001c006806d079e0c6c0ae88cb0a6a00040db81b505e604c473b400d8012001c0c583cf063601b4000800d036e06d40d8900b052201e410c82f312b10036004800700da000400681ad035e138403c8e78801b17f41e7831b00ce000414881650202002c1798c870ba9002e003861f0c3a1cc2004c3cf063601b400081990ef205647f5835d03a2232c1e7831b031601540988364800f001c0bd8000800f004c00d80070016003400480070016006c00080a31f6e019c56040078036004c00480010146001c00a80c91f6e019c94d8326802b004c00480010e82001c04280cf1d1e4b6c7cd846705e6020400a86c700e5006e0098001000e040486c801b223a032200dc00900260004080874125d6006c005c0010e82002c233832d0995006e0008077003619c433c832d0536007601a86e680374664000832f003a022c00c828e80270024000874106521a7c00981010036002c1ee80770c72007400c850101bd0076000918f23d605bc06f401b8026000408083990d3e0ca400480a30e82006c0bc800f1d1e0ef406d82010cf60bec320803680370004a10801380261a7c000832b0012028c3a08e8f064e000422b92ee80271a7c000832b065200240518741001624140188179094202942cc893501863d9a004c0010e82004c004805c80273a4c003802f00021d040bc8253003e42740949055002600e406440138cf219c40008dd51f6d00360008741000e2414250894e8013007c1cc4001801217f4006803303a2008c34e803f00360bcc000842b077e12ec85f80ae8003002401981d10046067401d800100260e4a000c00900660744011819d0076000400980788003006c1798001005a00fc287803303a2)) (q (ReplayFast.packedGroup 4 0x36c02840058012002c0178009001a4674000817302ea0014009850300120b5437d919900320042009c00b001200348ce86bd0d8e037c36286c9000a003417984670bf6002403d91991ee2003c8b383bf074a2d8a002c00b001200348ce800105aa1bec1c481b3036e00640de80050d761af406f84671a6600aa002c0010012003c00681b7036606bc005919d02e605d40c585030022009400983c308ce0ef469983970fba36cc7058e8b1d0e0fbc0028e8080270034000836100160b7a008c00b0012009c388809b01bd003600580070e5a0024017800b80021de40048001001600340098015002203bc1ae81d1237e008c0ce81e305920b5409c861f05663cfc2d28f6680230034009801500160024000835d03a246fc5e78010802b004c006800b000200240a2815f045a074434e82d522a2067c02082a51ee613840de86430131004e078901f257200340ed800d00160024000835d03a246fc0f2801180461374058400d801600240008011001a03c43198feb06ba07448df901f1ef6008c26e8099037900468108009001607442bc8022801b002c0048001001a0744011819f03360a740de82d5027225cc04c400d8012051436d8b631ee1002e0008feb000204040ac812500124fc416a86fb02de07440cd9217237e3dcc3d7829d04b6) (q (ReplayFast.packedGroup 2 0x6004800b000a008c00386b90df6000402a872d254e1a6c19582f100c613a4123890520b2069a002c00b00121bec00082d5000a17f4848800f005e0064051872d0b3601f41c480df05e6119c006857923160aa4023826f07b5003600486fb0016001401782d500320004051872d00fa037c179807f0c6e) (ReplayFast.packedGroup 0 0xc00580050046001c00082f3074d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30055 : (runProg 6 (evenMask 217) (s30055,get4 s30055 0) p30055).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z297 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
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
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3931 := (m.poolC true [38] [1, 2] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 38] [2] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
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
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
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
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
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
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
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
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 51] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h16 h30 h32 h46 h47 h64 h78 h91 h96 h109 h112 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u94 := (R u30 Z1500 30)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s30055 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3792,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z914,(R Z4793 u78 78),Z914,Z914⟩,⟨(R u4 Z1836 4),Z6066,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2785 117),(R Z7194 u16 16),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4046 u78 78),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1129,Z4970,Z1129,Z1129⟩,⟨Z2016,(R Z6330 u16 16),Z2016,Z2016⟩,⟨(R u121 Z2942 121),(R (R Z7471 u16 16) u47 47),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4340 u91 91) u109 109),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1339 u94 94),Z5229,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2222,(R Z6590 u47 47),Z2222,Z2222⟩,Z3196⟩,⟨⟨(R Z651 u109 109),(R Z4670 u112 112),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1569,(R Z5551 u109 109),Z1569,Z1569⟩,⟨Z2611,Z6830,Z2611,Z2611⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3866,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z976 4),(R (R Z4819 u78 78) u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u53 Z1879 53),Z6138,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2843 117),(R Z7275 u47 47),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4130 u91 91),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1169,Z5056,Z1169,Z1169⟩,⟨Z2060,Z6382,Z2060,Z2060⟩,⟨(R u121 Z2978 121),(R Z7521 u64 64),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z482,Z4404,Z482,Z482⟩,⟨(R u30 Z1450 30),(R Z5332 u109 109),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2241,(R Z6644 u47 47),Z2241,Z2241⟩,Z3258⟩,⟨⟨Z736,(R Z4735 u78 78),Z736,Z736⟩,⟨(R u32 (R u30 Z1617 30) 32),Z5580,(R u32 (R u30 Z1617 30) 32),(R u32 (R u30 Z1617 30) 32)⟩,⟨(R (R Z2691 u56 56) u60 60),Z6920,(R (R Z2691 u56 56) u60 60),(R (R Z2691 u56 56) u60 60)⟩,Z3613⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3931,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1013 68),(R (R Z4861 u78 78) u112 112),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1955,Z6202,Z1955,Z1955⟩,⟨(R u120 Z2900 120),Z7323,(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨Z316,(R Z4194 u91 91),Z316,Z316⟩,⟨(R u120 Z1215 120),(R Z5108 u112 112),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R u121 Z2125 121),(R Z6440 u47 47),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3037 121),(R (R Z7684 u46 46) u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R Z545 u91 91),Z4530,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u30 Z1505 30),Z5411,(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨Z2391,(R (R Z6692 u46 46) u47 47),Z2391,Z2391⟩,Z3352⟩,⟨⟨Z752,(R Z4754 u78 78),Z752,Z752⟩,⟨Z1749,Z5816,Z1749,Z1749⟩,⟨(R u53 Z2728 53),(R Z6981 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3686⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4004 u78 78),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1076,(R Z4897 u78 78),Z1076,Z1076⟩,⟨Z1975,(R Z6280 u46 46),Z1975,Z1975⟩,⟨(R u57 Z2922 57),(R Z7428 u16 16),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4282 u109 109),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1288,Z5194,Z1288,Z1288⟩,⟨Z2181,(R Z6490 u64 64),Z2181,Z2181⟩,⟨(R u124 Z3099 124),(R (R Z7791 u46 46) u47 47),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u68 Z590 68),Z4604,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1553,(R Z5497 u91 91),Z1553,Z1553⟩,⟨(R (R (R (R Z2477 u16 16) u46 46) u47 47) u64 64),(R Z6733 u16 16),(R (R (R (R Z2477 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2477 u16 16) u46 46) u47 47) u64 64)⟩,Z3412⟩,⟨⟨(R u65 Z849 65),(R Z4774 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1803,Z6006,Z1803,Z1803⟩,⟨(R u117 Z2749 117),Z7095,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3803,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z938,(R (R Z4799 u78 78) u91 91),Z938,Z938⟩,⟨(R u68 Z1851 68),Z6082,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2789 117),(R (R Z7198 u16 16) u46 46),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4062 u91 91),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1146,Z4977,Z1146,Z1146⟩,⟨Z2023,(R (R Z6338 u16 16) u47 47),Z2023,Z2023⟩,⟨Z2946,(R (R Z7479 u16 16) u46 46),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z427 65),(R Z4362 u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1349,Z5263,Z1349,Z1349⟩,⟨Z2226,Z6602,Z2226,Z2226⟩,(R Z3209 u94 94)⟩,⟨⟨(R u30 Z669 30),Z4686,(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1593,Z5557,Z1593,Z1593⟩,⟨Z2635,(R Z6875 u47 47),Z2635,Z2635⟩,Z3539⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3875,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z984 4),(R Z4825 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1900 117),(R Z6154 u46 46),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2847 117),(R (R Z7289 u46 46) u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z280 u78 78),Z4143,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1176,Z5072,Z1176,Z1176⟩,⟨(R u120 Z2072 120),(R Z6398 u64 64),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u121 Z2982 121),(R Z7577 u64 64),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z492 u78 78),Z4420,(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1485,Z5338,Z1485,Z1485⟩,⟨(R Z2266 u60 60),Z6654,(R Z2266 u60 60),(R Z2266 u60 60)⟩,(R u124 Z3291 124)⟩,⟨⟨Z740,(R Z4740 u78 78),Z740,Z740⟩,⟨(R u65 Z1689 65),Z5719,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u124 (R u120 Z2697 120) 124),(R Z6935 u16 16),(R u124 (R u120 Z2697 120) 124),(R u124 (R u120 Z2697 120) 124)⟩,Z3635⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z3978 u78 78),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1027 53),(R Z4874 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1963,(R Z6222 u47 47),Z1963,Z1963⟩,⟨(R u120 Z2904 120),(R Z7349 u46 46),(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨Z328,(R Z4228 u112 112),Z328,Z328⟩,⟨(R Z1229 u96 96),Z5146,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R Z2157 u46 46),Z6450,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u124 Z3085 124),(R Z7708 u46 46),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u4 Z555 4),Z4550,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u30 Z1509 30),(R (R Z5423 u91 91) u109 109),(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨(R (R (R Z2398 u78 78) u109 109) u112 112),(R (R Z6698 u46 46) u64 64),(R (R (R Z2398 u78 78) u109 109) u112 112),(R (R (R Z2398 u78 78) u109 109) u112 112)⟩,Z3359⟩,⟨⟨Z756,(R Z4759 u78 78),Z756,Z756⟩,⟨Z1762,Z5855,Z1762,Z1762⟩,⟨(R u53 Z2736 53),(R (R Z7031 u46 46) u47 47),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3713⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4014 u78 78),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1103,Z4919,Z1103,Z1103⟩,⟨(R Z1998 u47 47),(R Z6296 u16 16),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u121 Z2930 121),(R Z7435 u16 16),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z371 68),Z4296,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u30 Z1305 30),(R Z5213 u91 91),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2185,Z6502,Z2185,Z2185⟩,⟨(R u124 Z3103 124),(R Z7808 u46 46),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨Z602,Z4620,Z602,Z602⟩,⟨(R u32 Z1557 32),Z5527,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6763 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3422⟩,⟨⟨Z864,(R Z4778 u78 78),Z864,Z864⟩,⟨Z1814,(R Z6020 u47 47),Z1814,Z1814⟩,⟨Z2753,Z7119,Z2753,Z2753⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3823,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z956,(R (R Z4807 u78 78) u91 91),Z956,Z956⟩,⟨(R u68 Z1859 68),(R Z6092 u47 47),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2819 53),(R Z7212 u47 47),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z228,Z4086,Z228,Z228⟩,⟨Z1158,Z5010,Z1158,Z1158⟩,⟨Z2027,(R (R Z6346 u16 16) u64 64),Z2027,Z2027⟩,⟨(R u57 Z2954 57),(R (R Z7484 u16 16) u46 46),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z436,Z4374,Z436,Z436⟩,⟨Z1364,(R Z5291 u109 109),Z1364,Z1364⟩,⟨Z2233,(R Z6618 u47 47),Z2233,Z2233⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨Z719,Z4702,Z719,Z719⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z5564 u109 109),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2658,Z6888,Z2658,Z2658⟩,Z3566⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3880,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z990 4),(R Z4849 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1913 117),Z6170,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u120 Z2892 120),(R Z7299 u16 16),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨Z297,(R Z4158 u109 109),Z297,Z297⟩,⟨Z1180,(R Z5081 u112 112),Z1180,Z1180⟩,⟨(R u57 Z2089 57),Z6414,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3012 57),Z7605,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z515,Z4490,Z515,Z515⟩,⟨(R Z1496 u94 94),Z5381,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u124 Z2278 124),Z6666,(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3319⟩,⟨⟨Z744,(R (R Z4744 u78 78) u112 112),Z744,Z744⟩,⟨(R u65 Z1700 65),(R Z5736 u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u124 (R u120 Z2703 120) 124),(R (R Z6942 u16 16) u46 46),(R u124 (R u120 Z2703 120) 124),(R u124 (R u120 Z2703 120) 124)⟩,Z3645⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z3986 u78 78),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u117 Z1056 117),(R (R Z4881 u78 78) u109 109),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1967,(R Z6234 u16 16),Z1967,Z1967⟩,⟨(R u120 Z2908 120),(R (R Z7394 u46 46) u64 64),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨Z333,Z4252,Z333,Z333⟩,⟨(R u57 Z1250 57),Z5164,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2169,Z6466,Z2169,Z2169⟩,⟨(R u124 Z3089 124),(R (R Z7729 u46 46) u64 64),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u68 Z574 68),Z4582,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 (R u30 Z1513 30) 32),(R Z5430 u91 91),(R u32 (R u30 Z1513 30) 32),(R u32 (R u30 Z1513 30) 32)⟩,⟨Z2446,(R (R Z6708 u47 47) u64 64),Z2446,Z2446⟩,Z3376⟩,⟨⟨(R (R (R Z807 u78 78) u96 96) u112 112),(R Z4763 u78 78),(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,⟨Z1773,Z5958,Z1773,Z1773⟩,⟨(R u117 Z2740 117),(R Z7068 u16 16),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3722⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4022 u78 78) u112 112),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1118,Z4938,Z1118,Z1118⟩,⟨Z2004,(R Z6306 u16 16),Z2004,Z2004⟩,⟨(R u121 Z2934 121),(R (R Z7443 u16 16) u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4314 u91 91),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1322,(R Z5220 u91 91),Z1322,Z1322⟩,⟨Z2189,(R Z6524 u47 47),Z2189,Z2189⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7827 u46 46) u47 47),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z620,(R Z4628 u109 109),Z620,Z620⟩,⟨(R u32 Z1561 32),(R Z5534 u109 109),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2560,(R Z6787 u16 16),Z2560,Z2560⟩,Z3446⟩,⟨⟨Z887,(R (R Z4784 u78 78) u91 91),Z887,Z887⟩,⟨Z1818,Z6030,Z1818,Z1818⟩,⟨(R u53 Z2761 53),(R Z7164 u47 47),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3837,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z968 u91 91),(R Z4815 u78 78),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u68 Z1864 68),Z6114,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u120 (R u117 Z2833 117) 120),(R Z7261 u46 46),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨Z250,Z4114,Z250,Z250⟩,⟨Z1164,(R Z5035 u109 109),Z1164,Z1164⟩,⟨Z2032,Z6370,Z2032,Z2032⟩,⟨(R u124 (R u121 Z2974 121) 124),Z7494,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨Z462,(R Z4390 u109 109),Z462,Z462⟩,⟨(R u124 Z1435 124),(R Z5317 u91 91),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2237,Z6630,Z2237,Z2237⟩,Z3244⟩,⟨⟨Z732,Z4730,Z732,Z732⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z5571 u112 112),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2663,(R Z6913 u46 46),Z2663,Z2663⟩,Z3579⟩⟩,⟨⟨⟨Z88,Z3884,Z88,Z88⟩,⟨(R u68 Z1006 68),(R Z4854 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1945 u46 46),Z6182,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u120 Z2896 120),(R (R Z7304 u16 16) u47 47),(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨Z304,Z4182,Z304,Z304⟩,⟨(R Z1205 u56 56),(R Z5100 u91 91),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u121 Z2112 121),Z6426,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u124 (R u121 Z3026 121) 124),(R Z7656 u46 46),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R Z540 u91 91),Z4510,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u32 (R u30 Z1501 30) 32),(R Z5401 u112 112),(R u32 (R u30 Z1501 30) 32),(R u32 (R u30 Z1501 30) 32)⟩,⟨(R (R Z2316 u46 46) u47 47),(R Z6680 u47 47),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,Z3337⟩,⟨⟨Z748,(R Z4750 u78 78),Z748,Z748⟩,⟨Z1734,Z5788,Z1734,Z1734⟩,⟨(R u53 Z2721 53),(R Z6968 u47 47),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3675⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z3992 u78 78) u91 91),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u117 Z1064 117),(R (R Z4888 u78 78) u112 112),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1971,Z6266,Z1971,Z1971⟩,⟨(R u57 Z2914 57),(R Z7414 u16 16),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z341 4),Z4260,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 Z1271 121),Z5181,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2175,(R Z6480 u46 46),Z2175,Z2175⟩,⟨(R u124 Z3095 124),(R Z7775 u64 64),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4590 u109 109),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u30 Z1517 30),(R (R Z5474 u91 91) u112 112),(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨(R (R Z2450 u109 109) u112 112),Z6718,(R (R Z2450 u109 109) u112 112),(R (R Z2450 u109 109) u112 112)⟩,Z3385⟩,⟨⟨(R u1 Z814 1),(R (R Z4769 u78 78) u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1789,Z5982,Z1789,Z1789⟩,⟨(R u117 Z2744 117),(R (R Z7078 u16 16) u46 46),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3732⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4041 u78 78),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1125,(R Z4960 u91 91),Z1125,Z1125⟩,⟨Z2010,(R Z6320 u16 16),Z2010,Z2010⟩,⟨(R u121 Z2938 121),(R (R Z7458 u16 16) u47 47),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4328 u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1335 u94 94),Z5225,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2216,Z6570,Z2216,Z2216⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7843 u46 46) u47 47),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z4648 u109 109),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1565,Z5545,Z1565,Z1565⟩,⟨Z2585,Z6806,Z2585,Z2585⟩,Z3489⟩,⟨⟨Z901,(R Z4789 u78 78),Z901,Z901⟩,⟨(R u4 Z1828 4),(R Z6044 u16 16),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u120 (R u117 Z2781 117) 120),(R Z7188 u16 16),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3794,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z916,(R Z4794 u78 78),Z916,Z916⟩,⟨(R u4 Z1837 4),Z6068,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2786 117),(R Z7195 u16 16),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4048 u78 78),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1134,(R Z4971 u109 109),Z1134,Z1134⟩,⟨Z2018,(R Z6332 u16 16),Z2018,Z2018⟩,⟨(R u121 Z2943 121),(R (R Z7473 u16 16) u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4346 u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1340 u94 94),Z5230,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2223,(R Z6592 u47 47),Z2223,Z2223⟩,Z3205⟩,⟨⟨Z657,(R Z4671 u112 112),Z657,Z657⟩,⟨Z1571,(R Z5552 u112 112),Z1571,Z1571⟩,⟨Z2613,(R Z6835 u46 46),Z2613,Z2613⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3868,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z978 4),(R Z4820 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u53 Z1885 53),Z6140,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2844 117),(R Z7280 u47 47),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z276 u78 78),Z4134,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1172,(R Z5058 u91 91),Z1172,Z1172⟩,⟨(R u120 Z2062 120),(R Z6386 u46 46),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u121 Z2979 121),(R Z7538 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z487 u78 78),Z4414,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u30 Z1453 30),(R Z5333 u112 112),(R u30 Z1453 30),(R u30 Z1453 30)⟩,⟨Z2242,Z6646,Z2242,Z2242⟩,Z3259⟩,⟨⟨Z737,(R (R Z4736 u78 78) u91 91),Z737,Z737⟩,⟨(R (R u32 (R Z1631 u16 16) 32) u64 64),Z5586,(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R u32 (R Z1631 u16 16) 32) u64 64)⟩,⟨(R (R Z2692 u56 56) u60 60),Z6923,(R (R Z2692 u56 56) u60 60),(R (R Z2692 u56 56) u60 60)⟩,Z3619⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3971,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1015 68),(R Z4866 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1957,Z6206,Z1957,Z1957⟩,⟨(R u120 Z2901 120),Z7334,(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨Z317,(R Z4196 u91 91),Z317,Z317⟩,⟨(R u120 Z1218 120),Z5109,(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R Z2131 u109 109),Z6442,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u121 Z3039 121),(R (R Z7686 u47 47) u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z546,Z4532,Z546,Z546⟩,⟨(R u30 Z1506 30),Z5417,(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨(R (R Z2395 u109 109) u112 112),(R Z6694 u46 46),(R (R Z2395 u109 109) u112 112),(R (R Z2395 u109 109) u112 112)⟩,Z3353⟩,⟨⟨Z753,(R Z4756 u78 78),Z753,Z753⟩,⟨Z1750,(R (R Z5821 u109 109) u112 112),Z1750,Z1750⟩,⟨(R u53 Z2729 53),(R Z7005 u46 46),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3691⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4008 u78 78),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u30 Z1087 30),(R Z4903 u78 78),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z1976,(R Z6282 u47 47),Z1976,Z1976⟩,⟨(R u57 Z2926 57),(R (R Z7430 u16 16) u46 46),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z365 68),Z4290,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u30 Z1299 30),Z5207,(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨Z2182,(R Z6492 u64 64),Z2182,Z2182⟩,⟨(R u124 Z3100 124),(R (R Z7793 u46 46) u64 64),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u68 Z592 68),Z4614,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 Z1554 32),(R Z5498 u91 91),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R (R (R (R Z2478 u16 16) u46 46) u47 47) u64 64),(R Z6747 u64 64),(R (R (R (R Z2478 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2478 u16 16) u46 46) u47 47) u64 64)⟩,Z3413⟩,⟨⟨(R u65 Z851 65),(R Z4775 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1805,Z6010,Z1805,Z1805⟩,⟨(R u117 Z2750 117),Z7098,(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3805,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z940,(R (R Z4804 u78 78) u91 91),Z940,Z940⟩,⟨(R u68 Z1853 68),(R Z6086 u46 46),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2806,(R (R Z7199 u16 16) u47 47),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z218 65),Z4066,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1151,Z4978,Z1151,Z1151⟩,⟨Z2024,(R (R Z6340 u16 16) u47 47),Z2024,Z2024⟩,⟨(R u57 Z2951 57),(R (R Z7480 u16 16) u47 47),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4364 u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1355,Z5276,Z1355,Z1355⟩,⟨Z2228,Z6606,Z2228,Z2228⟩,Z3211⟩,⟨⟨Z705,Z4688,Z705,Z705⟩,⟨Z1594,(R (R Z5559 u109 109) u112 112),Z1594,Z1594⟩,⟨Z2639,(R (R Z6878 u46 46) u47 47),Z2639,Z2639⟩,Z3540⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3876,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z986 4),(R (R Z4842 u78 78) u112 112),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1903 117),(R Z6158 u47 47),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2848 117),(R Z7290 u47 47),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z281,Z4146,Z281,Z281⟩,⟨Z1177,(R Z5073 u91 91),Z1177,Z1177⟩,⟨(R Z2078 u112 112),(R Z6400 u64 64),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨Z2999,(R Z7601 u46 46),Z2999,Z2999⟩⟩,⟨⟨Z493,Z4478,Z493,Z493⟩,⟨Z1487,Z5339,Z1487,Z1487⟩,⟨Z2270,(R Z6658 u46 46),Z2270,Z2270⟩,(R u120 Z3292 120)⟩,⟨⟨Z741,(R Z4741 u78 78),Z741,Z741⟩,⟨(R u65 Z1692 65),Z5720,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u120 Z2698 120),(R Z6937 u16 16),(R u120 Z2698 120),(R u120 Z2698 120)⟩,Z3639⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z3982 u78 78),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u53 Z1032 53),(R Z4875 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1964,(R Z6224 u47 47),Z1964,Z1964⟩,⟨(R u120 Z2905 120),(R Z7366 u46 46),(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨Z329,Z4246,Z329,Z329⟩,⟨Z1235,Z5156,Z1235,Z1235⟩,⟨(R Z2159 u46 46),Z6458,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u124 Z3086 124),(R Z7711 u64 64),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u4 Z560 4),Z4551,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u30 Z1510 30),(R Z5425 u91 91),(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R (R Z2400 u78 78) u112 112),(R (R Z6700 u46 46) u64 64),(R (R Z2400 u78 78) u112 112),(R (R Z2400 u78 78) u112 112)⟩,Z3372⟩,⟨⟨Z757,(R (R Z4760 u78 78) u109 109),Z757,Z757⟩,⟨Z1763,Z5862,Z1763,Z1763⟩,⟨(R u117 Z2737 117),(R (R Z7033 u46 46) u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3718⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4016 u78 78),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1105,Z4923,Z1105,Z1105⟩,⟨(R Z1999 u47 47),(R Z6298 u16 16),(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨(R u121 Z2931 121),(R Z7439 u16 16),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z372 68),Z4306,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1312,(R (R Z5214 u91 91) u109 109),Z1312,Z1312⟩,⟨Z2186,Z6510,Z2186,Z2186⟩,⟨(R u124 Z3104 124),Z7818,(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨Z603,(R (R Z4622 u109 109) u112 112),Z603,Z603⟩,⟨(R u32 Z1558 32),Z5530,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6764 u16 16),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3424⟩,⟨⟨Z877,(R Z4779 u78 78),Z877,Z877⟩,⟨Z1815,Z6022,Z1815,Z1815⟩,⟨(R u53 Z2758 53),(R Z7124 u46 46),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3830,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z964 u91 91),(R (R Z4811 u78 78) u91 91),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u68 Z1860 68),(R Z6098 u64 64),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2820 53),(R Z7223 u46 46),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z243,(R Z4090 u109 109),Z243,Z243⟩,⟨Z1160,Z5019,Z1160,Z1160⟩,⟨Z2028,(R (R Z6348 u16 16) u64 64),Z2028,Z2028⟩,⟨(R u57 Z2955 57),(R (R (R Z7485 u16 16) u46 46) u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z440,Z4379,Z440,Z440⟩,⟨Z1367,(R Z5297 u112 112),Z1367,Z1367⟩,⟨Z2234,Z6622,Z2234,Z2234⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨Z722,Z4704,Z722,Z722⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z5565 u109 109),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2659,Z6889,Z2659,Z2659⟩,Z3574⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3881,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z999 68),(R Z4850 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1919 u109 109),(R Z6174 u16 16),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u120 Z2893 120),(R Z7300 u16 16),(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨Z301,Z4166,Z301,Z301⟩,⟨Z1181,Z5082,Z1181,Z1181⟩,⟨(R u57 Z2095 57),Z6416,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3013 57),(R Z7611 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z523,Z4491,Z523,Z523⟩,⟨(R Z1497 u94 94),(R Z5382 u109 109),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u124 Z2282 124),(R Z6672 u64 64),(R u124 Z2282 124),(R u124 Z2282 124)⟩,Z3323⟩,⟨⟨Z745,(R Z4745 u78 78),Z745,Z745⟩,⟨Z1706,(R Z5772 u112 112),Z1706,Z1706⟩,⟨(R u124 Z2706 124),(R (R Z6943 u16 16) u47 47),(R u124 Z2706 124),(R u124 Z2706 124)⟩,Z3647⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z3987 u78 78),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u117 Z1058 117),(R (R Z4882 u78 78) u109 109),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1968,Z6246,Z1968,Z1968⟩,⟨(R u120 Z2909 120),(R Z7398 u16 16),(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨Z334,(R Z4254 u91 91),Z334,Z334⟩,⟨(R u57 Z1251 57),(R Z5170 u109 109),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2171,Z6470,Z2171,Z2171⟩,⟨(R u124 Z3090 124),(R (R Z7731 u47 47) u64 64),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u68 Z577 68),Z4584,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u32 (R u30 Z1514 30) 32),(R (R Z5457 u91 91) u112 112),(R u32 (R u30 Z1514 30) 32),(R u32 (R u30 Z1514 30) 32)⟩,⟨Z2447,(R Z6710 u64 64),Z2447,Z2447⟩,Z3380⟩,⟨⟨(R (R (R Z808 u78 78) u96 96) u112 112),(R Z4766 u78 78),(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,⟨Z1782,Z5966,Z1782,Z1782⟩,⟨(R u117 Z2741 117),(R Z7073 u16 16),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3727⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4024 u78 78) u112 112),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1121,Z4950,Z1121,Z1121⟩,⟨Z2005,(R Z6314 u16 16),Z2005,Z2005⟩,⟨(R u121 Z2935 121),(R Z7454 u16 16),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4322 u91 91),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1328,(R Z5221 u91 91),Z1328,Z1328⟩,⟨Z2198,Z6526,Z2198,Z2198⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7829 u46 46) u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z637,(R Z4642 u109 109),Z637,Z637⟩,⟨(R u32 Z1562 32),(R Z5535 u112 112),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2576,(R (R Z6789 u16 16) u46 46),Z2576,Z2576⟩,Z3462⟩,⟨⟨Z888,(R Z4785 u78 78),Z888,Z888⟩,⟨(R u4 Z1822 4),Z6034,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2762 53),(R (R Z7167 u46 46) u47 47),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3840,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z969 u91 91),(R Z4816 u78 78),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1865,Z6122,Z1865,Z1865⟩,⟨(R u120 (R u117 Z2834 117) 120),(R Z7262 u47 47),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨Z251,Z4116,Z251,Z251⟩,⟨Z1165,(R Z5040 u112 112),Z1165,Z1165⟩,⟨(R Z2053 u56 56),Z6372,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u124 (R u121 Z2975 121) 124),(R Z7500 u64 64),(R u124 (R u121 Z2975 121) 124),(R u124 (R u121 Z2975 121) 124)⟩⟩,⟨⟨Z464,Z4398,Z464,Z464⟩,⟨(R u124 Z1436 124),(R Z5325 u91 91),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2238,Z6634,Z2238,Z2238⟩,Z3247⟩,⟨⟨Z733,Z4732,Z733,Z733⟩,⟨(R u32 (R u30 Z1607 30) 32),Z5572,(R u32 (R u30 Z1607 30) 32),(R u32 (R u30 Z1607 30) 32)⟩,⟨Z2665,(R Z6914 u47 47),Z2665,Z2665⟩,Z3591⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3885,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1008 68),(R Z4857 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1948 u46 46),Z6186,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u120 Z2897 120),(R Z7305 u16 16),(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨Z306,Z4184,Z306,Z306⟩,⟨Z1209,(R Z5101 u91 91),Z1209,Z1209⟩,⟨(R u121 Z2117 121),Z6430,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u124 (R u121 Z3027 121) 124),(R Z7657 u47 47),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨Z541,Z4520,Z541,Z541⟩,⟨(R u32 (R u30 Z1502 30) 32),Z5406,(R u32 (R u30 Z1502 30) 32),(R u32 (R u30 Z1502 30) 32)⟩,⟨(R (R Z2318 u46 46) u47 47),Z6682,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,Z3339⟩,⟨⟨Z749,(R Z4751 u78 78),Z749,Z749⟩,⟨Z1735,(R Z5794 u109 109),Z1735,Z1735⟩,⟨(R u53 Z2722 53),(R Z6970 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3682⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z3994 u78 78),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u117 Z1065 117),(R Z4892 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1972,Z6270,Z1972,Z1972⟩,⟨(R u57 Z2917 57),(R (R Z7419 u16 16) u46 46),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z346 4),Z4266,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 Z1279 121),Z5185,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2177,(R Z6482 u47 47),Z2177,Z2177⟩,⟨(R u124 Z3096 124),(R Z7779 u47 47),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4594 u112 112),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u30 Z1518 30),(R Z5479 u91 91),(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨(R (R Z2451 u109 109) u112 112),Z6719,(R (R Z2451 u109 109) u112 112),(R (R Z2451 u109 109) u112 112)⟩,Z3386⟩,⟨⟨(R u65 Z840 65),(R Z4770 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1790,Z5998,Z1790,Z1790⟩,⟨(R u117 Z2745 117),(R (R Z7079 u16 16) u47 47),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4042 u78 78),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R Z1126 u94 94),(R Z4964 u91 91),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2012,(R Z6322 u16 16),Z2012,Z2012⟩,⟨(R u121 Z2939 121),(R Z7459 u16 16),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4330 u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1336 u94 94),Z5226,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2217,Z6574,Z2217,Z2217⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7849 u46 46) u47 47),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R Z4656 u112 112),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨Z1566,Z5546,Z1566,Z1566⟩,⟨Z2607,Z6809,Z2607,Z2607⟩,Z3491⟩,⟨⟨Z908,(R Z4790 u78 78),Z908,Z908⟩,⟨(R u4 Z1831 4),Z6050,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u120 (R u117 Z2782 117) 120),(R Z7189 u16 16),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3795,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z917,(R Z4797 u78 78),Z917,Z917⟩,⟨(R u4 Z1838 4),Z6070,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2787 117),(R Z7196 u16 16),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z212 65),Z4050,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1135,Z4973,Z1135,Z1135⟩,⟨Z2021,(R (R Z6334 u16 16) u46 46),Z2021,Z2021⟩,⟨(R u121 Z2944 121),(R (R Z7475 u16 16) u46 46),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4350 u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1346,Z5233,Z1346,Z1346⟩,⟨Z2224,Z6594,Z2224,Z2224⟩,(R Z3206 u94 94)⟩,⟨⟨(R u30 Z658 30),Z4674,(R u30 Z658 30),(R u30 Z658 30)⟩,⟨Z1572,Z5553,Z1572,Z1572⟩,⟨Z2623,(R Z6852 u46 46),Z2623,Z2623⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3873,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z980 4),(R Z4821 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u53 Z1888 53),Z6142,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2845 117),(R Z7282 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z277,Z4136,Z277,Z277⟩,⟨Z1174,Z5059,Z1174,Z1174⟩,⟨(R u120 Z2066 120),(R Z6390 u47 47),(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u121 Z2980 121),(R Z7542 u46 46),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z488 u78 78),Z4416,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1473,Z5334,Z1473,Z1473⟩,⟨Z2243,(R Z6650 u64 64),Z2243,Z2243⟩,Z3261⟩,⟨⟨Z738,(R Z4737 u78 78),Z738,Z738⟩,⟨Z1659,Z5671,Z1659,Z1659⟩,⟨(R u120 Z2693 120),(R Z6933 u16 16),(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z3620⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z3974 u78 78),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1016 68),(R Z4867 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1959,Z6210,Z1959,Z1959⟩,⟨(R u120 Z2902 120),(R Z7339 u46 46),(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨Z322,Z4198,Z322,Z322⟩,⟨(R u120 Z1221 120),Z5110,(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z2136,(R Z6446 u64 64),Z2136,Z2136⟩,⟨(R u124 Z3083 124),(R Z7701 u46 46),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u4 Z548 4),Z4546,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u30 Z1507 30),(R Z5421 u91 91),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R (R (R Z2396 u78 78) u109 109) u112 112),(R Z6696 u46 46),(R (R (R Z2396 u78 78) u109 109) u112 112),(R (R (R Z2396 u78 78) u109 109) u112 112)⟩,Z3355⟩,⟨⟨Z754,(R Z4757 u78 78),Z754,Z754⟩,⟨Z1755,(R Z5837 u109 109),Z1755,Z1755⟩,⟨(R u53 Z2731 53),(R Z7006 u47 47),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3692⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4010 u78 78),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1088,Z4905,Z1088,Z1088⟩,⟨Z1977,Z6286,Z1977,Z1977⟩,⟨(R u57 Z2928 57),(R (R Z7431 u16 16) u47 47),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z366 68),Z4292,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u30 Z1300 30),(R Z5208 u91 91),(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨Z2183,Z6498,Z2183,Z2183⟩,⟨(R u124 Z3101 124),(R (R Z7795 u47 47) u64 64),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z595,Z4616,Z595,Z595⟩,⟨(R u32 Z1555 32),(R Z5501 u91 91),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6755,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3415⟩,⟨⟨(R u65 Z854 65),(R (R Z4776 u78 78) u109 109),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1808,(R Z6014 u46 46),Z1808,Z1808⟩,⟨(R u117 Z2751 117),Z7109,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3806,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z941,(R (R (R Z4805 u78 78) u91 91) u109 109),Z941,Z941⟩,⟨(R u68 Z1854 68),(R Z6088 u46 46),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2817 53),(R Z7200 u16 16),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z219 65),Z4074,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1156,Z5000,Z1156,Z1156⟩,⟨Z2025,(R Z6342 u16 16),Z2025,Z2025⟩,⟨(R u57 Z2952 57),(R (R Z7482 u16 16) u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4366 u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1358,Z5283,Z1358,Z1358⟩,⟨Z2230,Z6610,Z2230,Z2230⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨Z716,Z4690,Z716,Z716⟩,⟨Z1595,(R Z5560 u109 109),Z1595,Z1595⟩,⟨Z2648,(R (R Z6880 u46 46) u64 64),Z2648,Z2648⟩,Z3543⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3877,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z987 4),(R Z4847 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1907 117),(R Z6160 u47 47),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u120 Z2890 120),(R Z7294 u16 16),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨Z289,Z4150,Z289,Z289⟩,⟨Z1178,Z5074,Z1178,Z1178⟩,⟨Z2083,Z6402,Z2083,Z2083⟩,⟨(R u57 Z3010 57),(R Z7602 u47 47),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z512,(R Z4482 u109 109),Z512,Z512⟩,⟨Z1490,Z5361,Z1490,Z1490⟩,⟨(R u124 Z2271 124),(R Z6662 u47 47),(R u124 Z2271 124),(R u124 Z2271 124)⟩,(R u124 (R u120 Z3295 120) 124)⟩,⟨⟨Z742,(R Z4742 u78 78),Z742,Z742⟩,⟨(R u65 Z1694 65),Z5723,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u124 Z2700 124),(R Z6939 u16 16),(R u124 Z2700 124),(R u124 Z2700 124)⟩,Z3641⟩⟩,⟨⟨⟨(R u4 Z148 4),(R Z3984 u78 78),(R u4 Z148 4),(R u4 Z148 4)⟩,⟨(R u53 Z1038 53),(R (R (R Z4876 u78 78) u109 109) u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1965,Z6226,Z1965,Z1965⟩,⟨(R u120 Z2906 120),(R Z7367 u47 47),(R u120 Z2906 120),(R u120 Z2906 120)⟩⟩,⟨⟨Z330,Z4248,Z330,Z330⟩,⟨(R u57 Z1239 57),Z5159,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2166,Z6460,Z2166,Z2166⟩,⟨(R u124 Z3087 124),(R Z7723 u46 46),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u4 Z561 4),Z4552,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u32 (R u30 Z1511 30) 32),(R Z5426 u91 91),(R u32 (R u30 Z1511 30) 32),(R u32 (R u30 Z1511 30) 32)⟩,⟨Z2444,(R Z6704 u47 47),Z2444,Z2444⟩,Z3373⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R (R Z4761 u78 78) u112 112),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1765,Z5868,Z1765,Z1765⟩,⟨(R u117 Z2738 117),(R Z7038 u16 16),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3719⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4018 u78 78) u109 109),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1108,Z4928,Z1108,Z1108⟩,⟨(R Z2001 u47 47),(R Z6300 u16 16),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u121 Z2932 121),(R (R Z7440 u16 16) u46 46),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z373 68),Z4308,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1316,(R (R Z5215 u91 91) u112 112),Z1316,Z1316⟩,⟨Z2187,(R Z6518 u46 46),Z2187,Z2187⟩,⟨Z3105,(R Z7819 u46 46),Z3105,Z3105⟩⟩,⟨⟨Z609,(R (R Z4624 u109 109) u112 112),Z609,Z609⟩,⟨(R u32 Z1559 32),Z5532,(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6784 u16 16),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3425⟩,⟨⟨Z882,(R Z4782 u78 78),Z882,Z882⟩,⟨Z1816,(R Z6026 u64 64),Z1816,Z1816⟩,⟨(R u53 Z2759 53),(R Z7141 u46 46),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3833,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z966,(R (R Z4812 u78 78) u91 91),Z966,Z966⟩,⟨(R u68 Z1862 68),(R Z6100 u64 64),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2821 53),(R Z7224 u47 47),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z248,(R Z4094 u112 112),Z248,Z248⟩,⟨Z1161,Z5027,Z1161,Z1161⟩,⟨Z2029,Z6350,Z2029,Z2029⟩,⟨(R u57 Z2956 57),(R (R Z7486 u16 16) u47 47),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z459,Z4382,Z459,Z459⟩,⟨Z1394,Z5312,Z1394,Z1394⟩,⟨Z2235,(R Z6626 u64 64),Z2235,Z2235⟩,(R Z3237 u47 47)⟩,⟨⟨(R (R Z728 u16 16) u47 47),Z4706,(R (R Z728 u16 16) u47 47),(R (R Z728 u16 16) u47 47)⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z5567 u112 112),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2660,Z6892,Z2660,Z2660⟩,Z3575⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3882,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1002 68),(R (R Z4852 u78 78) u112 112),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1924,(R Z6176 u16 16),Z1924,Z1924⟩,⟨(R u120 Z2894 120),(R Z7302 u16 16),(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨Z302,Z4167,Z302,Z302⟩,⟨Z1182,Z5086,Z1182,Z1182⟩,⟨(R u57 Z2100 57),Z6418,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3014 57),(R (R Z7627 u46 46) u47 47),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z526,Z4494,Z526,Z526⟩,⟨(R Z1498 u94 94),Z5388,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u124 Z2284 124),(R Z6674 u46 46),(R u124 Z2284 124),(R u124 Z2284 124)⟩,Z3327⟩,⟨⟨Z746,(R Z4746 u78 78),Z746,Z746⟩,⟨Z1712,Z5778,Z1712,Z1712⟩,⟨(R u124 (R u120 Z2709 120) 124),(R Z6944 u16 16),(R u124 (R u120 Z2709 120) 124),(R u124 (R u120 Z2709 120) 124)⟩,Z3651⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z3988 u78 78),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u117 Z1059 117),(R (R Z4884 u78 78) u112 112),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1969,Z6260,Z1969,Z1969⟩,⟨(R u120 Z2910 120),(R (R Z7407 u16 16) u46 46),(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4256 u91 91),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1268 121),(R Z5176 u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2173,Z6474,Z2173,Z2173⟩,⟨(R u124 Z3091 124),(R Z7732 u64 64),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u68 Z580 68),Z4586,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 (R u30 Z1515 30) 32),(R Z5462 u91 91),(R u32 (R u30 Z1515 30) 32),(R u32 (R u30 Z1515 30) 32)⟩,⟨(R (R Z2448 u109 109) u112 112),(R Z6712 u64 64),(R (R Z2448 u109 109) u112 112),(R (R Z2448 u109 109) u112 112)⟩,Z3382⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R Z4767 u78 78),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1787,(R Z5970 u16 16),Z1787,Z1787⟩,⟨(R u117 Z2742 117),(R Z7074 u16 16),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3729⟩⟩,⟨⟨⟨Z175,(R Z4026 u78 78),Z175,Z175⟩,⟨(R Z1123 u94 94),(R Z4952 u91 91),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2007,(R Z6316 u16 16),Z2007,Z2007⟩,⟨(R u121 Z2936 121),(R Z7455 u16 16),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z384,(R Z4326 u91 91),Z384,Z384⟩,⟨Z1329,Z5223,Z1329,Z1329⟩,⟨(R Z2210 u47 47),(R Z6530 u64 64),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7837 u46 46) u47 47),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z639,(R Z4644 u109 109),Z639,Z639⟩,⟨(R u32 Z1563 32),Z5537,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2581,(R (R Z6790 u16 16) u47 47),Z2581,Z2581⟩,Z3467⟩,⟨⟨Z892,(R Z4787 u78 78),Z892,Z892⟩,⟨(R u4 Z1825 4),Z6038,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2763 53),(R (R Z7169 u46 46) u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3854,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z970,(R Z4817 u78 78),Z970,Z970⟩,⟨Z1871,Z6126,Z1871,Z1871⟩,⟨(R u120 (R u117 Z2835 117) 120),(R Z7269 u47 47),(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨Z264,Z4122,Z264,Z264⟩,⟨Z1166,Z5045,Z1166,Z1166⟩,⟨(R Z2055 u56 56),Z6374,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u124 (R u121 Z2976 121) 124),(R Z7508 u46 46),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨Z469,Z4400,Z469,Z469⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5326 u91 91),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2239,(R Z6638 u46 46),Z2239,Z2239⟩,Z3256⟩,⟨⟨Z734,(R Z4733 u78 78),Z734,Z734⟩,⟨(R u32 (R u30 Z1608 30) 32),Z5575,(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩,⟨Z2666,(R Z6917 u16 16),Z2666,Z2666⟩,Z3595⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3886,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1010 68),(R Z4858 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1952,Z6198,Z1952,Z1952⟩,⟨(R u120 Z2898 120),(R (R Z7306 u16 16) u64 64),(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨Z310,Z4186,Z310,Z310⟩,⟨Z1211,Z5106,Z1211,Z1211⟩,⟨(R u121 Z2119 121),(R Z6434 u46 46),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u124 (R u121 Z3028 121) 124),(R Z7659 u64 64),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4522 u109 109),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u32 (R u30 Z1503 30) 32),Z5407,(R u32 (R u30 Z1503 30) 32),(R u32 (R u30 Z1503 30) 32)⟩,⟨(R (R Z2319 u46 46) u47 47),(R Z6688 u64 64),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,Z3341⟩,⟨⟨Z750,(R Z4752 u78 78),Z750,Z750⟩,⟨Z1738,(R Z5800 u112 112),Z1738,Z1738⟩,⟨(R u53 Z2724 53),Z6976,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3683⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z3996 u78 78),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u117 Z1067 117),(R Z4893 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1973,Z6274,Z1973,Z1973⟩,⟨(R u57 Z2920 57),(R Z7421 u16 16),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z347 4),Z4270,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 Z1280 121),Z5186,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2178,(R Z6484 u47 47),Z2178,Z2178⟩,⟨(R u124 Z3097 124),(R Z7784 u47 47),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4596 u112 112),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u30 Z1519 30),(R (R Z5486 u91 91) u109 109),(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨(R Z2452 u112 112),Z6722,(R Z2452 u112 112),(R Z2452 u112 112)⟩,Z3388⟩,⟨⟨(R u65 Z843 65),(R Z4772 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1796,Z6000,Z1796,Z1796⟩,⟨(R u117 Z2747 117),(R (R Z7081 u16 16) u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4043 u78 78),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1127 u94 94),(R Z4965 u91 91),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2013,(R Z6326 u16 16),Z2013,Z2013⟩,⟨(R u121 Z2940 121),(R (R Z7460 u16 16) u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4334 u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1337 u94 94),(R Z5227 u109 109),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2220,Z6578,Z2220,Z2220⟩,Z3158⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R Z4666 u112 112),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1567,Z5549,Z1567,Z1567⟩,⟨Z2608,Z6820,Z2608,Z2608⟩,Z3495⟩,⟨⟨Z911,(R (R Z4791 u78 78) u109 109),Z911,Z911⟩,⟨(R u4 Z1833 4),Z6054,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u120 (R u117 Z2783 117) 120),(R Z7191 u16 16),(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3799,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z935,(R Z4798 u78 78),Z935,Z935⟩,⟨(R u68 Z1848 68),Z6078,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2788 117),(R Z7197 u16 16),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u65 Z213 65),Z4058,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1137,Z4974,Z1137,Z1137⟩,⟨Z2022,(R (R Z6336 u16 16) u46 46),Z2022,Z2022⟩,⟨(R u121 Z2945 121),(R (R Z7476 u16 16) u47 47),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4352 u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1347,Z5234,Z1347,Z1347⟩,⟨Z2225,(R Z6600 u64 64),Z2225,Z2225⟩,(R Z3207 u94 94)⟩,⟨⟨(R u30 Z660 30),Z4685,(R u30 Z660 30),(R u30 Z660 30)⟩,⟨Z1573,Z5554,Z1573,Z1573⟩,⟨Z2634,(R Z6853 u47 47),Z2634,Z2634⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3874,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z982 4),(R Z4824 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u53 Z1891 53),Z6146,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2846 117),(R (R Z7287 u46 46) u47 47),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R Z279 u78 78),Z4142,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1175,Z5071,Z1175,Z1175⟩,⟨(R u120 Z2068 120),Z6394,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u121 Z2981 121),(R Z7575 u47 47),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z491 u78 78),Z4418,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1484,Z5335,Z1484,Z1484⟩,⟨Z2249,(R Z6652 u64 64),Z2249,Z2249⟩,Z3263⟩,⟨⟨Z739,(R Z4739 u78 78),Z739,Z739⟩,⟨(R u1 Z1663 1),Z5707,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u124 Z2694 124),(R Z6934 u16 16),(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3633⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z3976 u78 78),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1023,(R (R Z4869 u78 78) u112 112),Z1023,Z1023⟩,⟨Z1961,(R Z6218 u46 46),Z1961,Z1961⟩,⟨(R u120 Z2903 120),Z7344,(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨Z327,Z4220,Z327,Z327⟩,⟨(R u120 Z1224 120),Z5113,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2151,(R Z6448 u64 64),Z2151,Z2151⟩,⟨(R u124 Z3084 124),(R Z7702 u47 47),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R u4 Z554 4),Z4548,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u30 Z1508 30),(R Z5422 u91 91),(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨(R (R (R Z2397 u78 78) u109 109) u112 112),(R (R Z6697 u46 46) u64 64),(R (R (R Z2397 u78 78) u109 109) u112 112),(R (R (R Z2397 u78 78) u109 109) u112 112)⟩,Z3357⟩,⟨⟨Z755,(R Z4758 u78 78),Z755,Z755⟩,⟨Z1761,(R Z5852 u112 112),Z1761,Z1761⟩,⟨(R u53 Z2735 53),(R Z7008 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3710⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4012 u78 78),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u30 Z1093 30),Z4907,(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z1984,(R Z6294 u16 16),Z1984,Z1984⟩,⟨(R u57 Z2929 57),(R (R Z7433 u16 16) u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z367 68),Z4294,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1302,(R Z5210 u91 91),Z1302,Z1302⟩,⟨Z2184,Z6500,Z2184,Z2184⟩,⟨(R u124 Z3102 124),(R Z7796 u64 64),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z599,Z4618,Z599,Z599⟩,⟨(R u32 Z1556 32),(R Z5508 u91 91),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6761 u47 47),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3417⟩,⟨⟨Z859,(R (R Z4777 u78 78) u112 112),Z859,Z859⟩,⟨Z1813,(R Z6018 u47 47),Z1813,Z1813⟩,⟨(R u117 Z2752 117),(R Z7114 u46 46),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3808,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z950,(R (R (R Z4806 u78 78) u91 91) u112 112),Z950,Z950⟩,⟨(R u68 Z1857 68),(R Z6090 u47 47),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2818 53),(R (R Z7201 u16 16) u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z225,Z4082,Z225,Z225⟩,⟨Z1157,Z5007,Z1157,Z1157⟩,⟨Z2026,(R Z6344 u16 16),Z2026,Z2026⟩,⟨(R u57 Z2953 57),(R (R (R Z7483 u16 16) u46 46) u47 47),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4368 u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1363,(R Z5290 u109 109),Z1363,Z1363⟩,⟨Z2232,(R Z6614 u46 46),Z2232,Z2232⟩,(R Z3233 u64 64)⟩,⟨⟨Z717,Z4692,Z717,Z717⟩,⟨Z1599,(R Z5561 u109 109),Z1599,Z1599⟩,⟨Z2649,(R (R Z6882 u47 47) u64 64),Z2649,Z2649⟩,Z3550⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3878,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z989 4),(R Z4848 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1909 117),Z6162,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u120 Z2891 120),(R Z7298 u16 16),(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨Z291,Z4154,Z291,Z291⟩,⟨Z1179,(R Z5080 u109 109),Z1179,Z1179⟩,⟨(R u57 Z2086 57),Z6406,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3011 57),(R Z7604 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z514,(R Z4486 u112 112),Z514,Z514⟩,⟨(R Z1495 u94 94),Z5371,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u124 Z2276 124),(R Z6664 u47 47),(R u124 Z2276 124),(R u124 Z2276 124)⟩,(R u124 (R u120 Z3301 120) 124)⟩,⟨⟨Z743,(R (R Z4743 u78 78) u109 109),Z743,Z743⟩,⟨(R u65 Z1698 65),(R Z5727 u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u124 Z2701 124),(R Z6940 u16 16),(R u124 Z2701 124),(R u124 Z2701 124)⟩,Z3644⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z3985 u78 78),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 Z1053 117),(R (R Z4877 u78 78) u109 109),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1966,(R Z6232 u64 64),Z1966,Z1966⟩,⟨(R u120 Z2907 120),(R (R Z7392 u46 46) u47 47),(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨Z332,Z4250,Z332,Z332⟩,⟨(R u57 Z1248 57),Z5163,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2167,Z6462,Z2167,Z2167⟩,⟨(R u124 Z3088 124),(R (R Z7727 u46 46) u47 47),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4558 u109 109),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 (R u30 Z1512 30) 32),(R Z5429 u91 91),(R u32 (R u30 Z1512 30) 32),(R u32 (R u30 Z1512 30) 32)⟩,⟨Z2445,(R (R Z6706 u47 47) u64 64),Z2445,Z2445⟩,Z3375⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R Z4762 u78 78),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨Z1770,Z5954,Z1770,Z1770⟩,⟨(R u117 Z2739 117),(R Z7053 u16 16),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3721⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4020 u78 78) u109 109),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1114,Z4936,Z1114,Z1114⟩,⟨(R Z2003 u47 47),(R Z6302 u16 16),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u121 Z2933 121),(R (R Z7441 u16 16) u47 47),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z377 68),Z4310,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1317,(R Z5216 u91 91),Z1317,Z1317⟩,⟨Z2188,(R Z6522 u47 47),Z2188,Z2188⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7823 u46 46),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z615,(R Z4626 u109 109),Z615,Z615⟩,⟨(R u32 Z1560 32),Z5533,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6785 u16 16),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3427⟩,⟨⟨Z885,(R Z4783 u78 78),Z885,Z885⟩,⟨Z1817,(R Z6028 u64 64),Z1817,Z1817⟩,⟨(R u53 Z2760 53),(R Z7142 u47 47),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3835,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z967 u91 91),(R Z4814 u78 78),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u68 Z1863 68),(R Z6110 u16 16),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2822 53),(R Z7235 u47 47),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z249,Z4098,Z249,Z249⟩,⟨Z1163,(R Z5034 u109 109),Z1163,Z1163⟩,⟨Z2030,Z6358,Z2030,Z2030⟩,⟨(R u124 (R u121 Z2973 121) 124),(R (R (R Z7487 u16 16) u47 47) u64 64),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨Z461,Z4386,Z461,Z461⟩,⟨(R u32 Z1395 32),(R Z5313 u91 91),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2236,(R Z6628 u64 64),Z2236,Z2236⟩,Z3243⟩,⟨⟨(R (R Z729 u16 16) u47 47),Z4708,(R (R Z729 u16 16) u47 47),(R (R Z729 u16 16) u47 47)⟩,⟨(R Z1603 u96 96),(R Z5570 u112 112),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2661,(R Z6902 u16 16),Z2661,Z2661⟩,Z3577⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3883,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1004 68),(R Z4853 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1937,Z6178,Z1937,Z1937⟩,⟨(R u120 Z2895 120),(R (R Z7303 u16 16) u46 46),(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨Z303,Z4170,Z303,Z303⟩,⟨(R u32 Z1184 32),Z5087,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u57 Z2102 57),Z6422,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3015 57),(R Z7639 u46 46),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z532,Z4506,Z532,Z532⟩,⟨Z1499,(R Z5395 u109 109),Z1499,Z1499⟩,⟨(R Z2290 u112 112),(R Z6678 u47 47),(R Z2290 u112 112),(R Z2290 u112 112)⟩,Z3331⟩,⟨⟨Z747,(R Z4749 u78 78),Z747,Z747⟩,⟨Z1729,Z5782,Z1729,Z1729⟩,⟨(R u124 (R u120 Z2710 120) 124),(R (R Z6945 u16 16) u64 64),(R u124 (R u120 Z2710 120) 124),(R u124 (R u120 Z2710 120) 124)⟩,Z3671⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z3990 u78 78) u91 91),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u117 Z1062 117),(R (R Z4887 u78 78) u112 112),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1970,Z6262,Z1970,Z1970⟩,⟨(R u120 Z2911 120),(R Z7409 u16 16),(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R u4 Z340 4),Z4258,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 Z1270 121),(R Z5177 u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2174,(R Z6478 u46 46),Z2174,Z2174⟩,⟨(R u124 Z3093 124),(R Z7773 u47 47),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u68 Z581 68),Z4588,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 (R u30 Z1516 30) 32),(R Z5472 u91 91),(R u32 (R u30 Z1516 30) 32),(R u32 (R u30 Z1516 30) 32)⟩,⟨(R (R Z2449 u109 109) u112 112),(R Z6716 u16 16),(R (R Z2449 u109 109) u112 112),(R (R Z2449 u109 109) u112 112)⟩,Z3384⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R Z4768 u78 78),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨Z1788,Z5978,Z1788,Z1788⟩,⟨(R u117 Z2743 117),(R Z7077 u16 16),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3730⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4032 u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1124 u94 94),(R Z4957 u91 91),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2008,(R Z6318 u16 16),Z2008,Z2008⟩,⟨(R u121 Z2937 121),(R (R Z7457 u16 16) u46 46),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z387,(R Z4327 u91 91),Z387,Z387⟩,⟨Z1330,Z5224,Z1330,Z1330⟩,⟨(R Z2212 u47 47),(R Z6532 u64 64),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7839 u46 46) u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R Z646 u78 78),(R Z4646 u109 109),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1564,Z5540,Z1564,Z1564⟩,⟨Z2582,(R (R Z6792 u16 16) u64 64),Z2582,Z2582⟩,Z3488⟩,⟨⟨Z895,(R Z4788 u78 78),Z895,Z895⟩,⟨(R u4 Z1827 4),(R Z6042 u16 16),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u120 (R u117 Z2780 117) 120),(R Z7173 u16 16),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3861,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z973 4),(R (R Z4818 u78 78) u109 109),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u53 Z1874 53),Z6136,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u120 (R u117 Z2836 117) 120),(R Z7271 u64 64),(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨Z270,Z4126,Z270,Z270⟩,⟨Z1167,Z5049,Z1167,Z1167⟩,⟨(R u120 Z2059 120),Z6378,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u121 Z2977 121),(R Z7518 u46 46),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z476,Z4402,Z476,Z476⟩,⟨Z1447,Z5331,Z1447,Z1447⟩,⟨Z2240,(R Z6642 u47 47),Z2240,Z2240⟩,Z3257⟩,⟨⟨Z735,(R Z4734 u78 78),Z735,Z735⟩,⟨(R u32 Z1611 32),Z5579,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2670,Z6919,Z2670,Z2670⟩,Z3596⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z3915 u91 91),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1012 68),(R Z4859 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1954,Z6200,Z1954,Z1954⟩,⟨(R u120 Z2899 120),Z7320,(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨Z315,Z4190,Z315,Z315⟩,⟨(R u120 Z1212 120),(R Z5107 u109 109),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u121 Z2123 121),(R Z6438 u47 47),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3036 121),(R (R Z7682 u46 46) u47 47),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z544 u91 91),(R Z4528 u112 112),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u32 (R u30 Z1504 30) 32),Z5410,(R u32 (R u30 Z1504 30) 32),(R u32 (R u30 Z1504 30) 32)⟩,⟨(R Z2320 u46 46),(R (R Z6690 u46 46) u47 47),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3351⟩,⟨⟨Z751,(R (R Z4753 u78 78) u91 91),Z751,Z751⟩,⟨Z1743,Z5805,Z1743,Z1743⟩,⟨(R u53 Z2726 53),(R Z6979 u47 47),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3684⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4002 u78 78),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u117 Z1069 117),(R Z4896 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1974,(R Z6278 u46 46),Z1974,Z1974⟩,⟨(R u57 Z2921 57),(R (R Z7422 u16 16) u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z353 4),Z4274,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1282 u91 91),Z5192,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2180,Z6486,Z2180,Z2180⟩,⟨(R u124 Z3098 124),(R Z7788 u47 47),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u68 Z589 68),Z4598,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u30 Z1520 30),(R (R Z5487 u91 91) u109 109),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z6728 u47 47),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,Z3390⟩,⟨⟨(R u65 Z845 65),(R Z4773 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1802,Z6002,Z1802,Z1802⟩,⟨(R u117 Z2748 117),(R Z7094 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z4044 u78 78),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R Z1128 u94 94),Z4968,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2014,(R Z6328 u16 16),Z2014,Z2014⟩,⟨(R u121 Z2941 121),(R (R Z7464 u16 16) u46 46),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4338 u91 91) u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1338,(R Z5228 u112 112),Z1338,Z1338⟩,⟨Z2221,(R Z6588 u46 46),Z2221,Z2221⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4668 u112 112),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1568,Z5550,Z1568,Z1568⟩,⟨Z2610,(R Z6825 u46 46),Z2610,Z2610⟩,Z3498⟩,⟨⟨Z913,(R (R Z4792 u78 78) u112 112),Z913,Z913⟩,⟨(R u4 Z1834 4),Z6058,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2784 117),(R Z7193 u16 16),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3791⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30055 ok30055)
