import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s37516 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3277113) (lf 7674701301061115166742) (lf 155653)) (node (lf 12416524455) (lf 116554675683335) (lf 12416524455) (lf 12416524455)) (node (lf 4899528773) (lf 13825212494) (lf 4899528773) (lf 4899528773)) (node (lf 909411) (lf 1022435873809694758) (lf 909411) (lf 909411))) (node (node (lf 1384581) (lf 3424613) (lf 999902482107170848) (lf 1384581)) (node (lf 97318524510375) (lf 7600896322462261133356) (lf 97318524510375) (lf 97318524510375)) (node (lf 1712209) (lf 1135026961187029068) (lf 1712209) (lf 1712209)) (node (lf 13577312605488510795824) (lf 1022435876628267088) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1812111379) (lf 981879282806915079) (lf 1153040263003439142) (lf 1812111379)) (node (lf 103916265447603) (lf 9298194936729743179822) (lf 103916265447603) (lf 103916265447603)) (node (lf 1761367) (lf 1135033558257041510) (lf 1761367) (lf 1761367)) (node (lf 16443416757) (lf 675618011176157198) (lf 16443416757) (lf 16443416757))) (node (node (lf 1548449) (lf 981886982408585274) (lf 8560262135479863541828) (lf 1548449)) (node (lf 139100906021045) (lf 116556286296118) (lf 139100906021045) (lf 139100906021045)) (node (lf 139652943790294) (lf 1022418280549646358) (lf 139652943790294) (lf 139652943790294)) (node (lf 17249042672) (lf 6493992585651732906004) (lf 17249042672) (lf 17249042672)))) (node (node (node (lf 1597573) (lf 3260741) (lf 1153049058022850582) (lf 1597573)) (node (lf 11611234467) (lf 1135024762163740679) (lf 11611234467) (lf 11611234467)) (node (lf 15638012101) (lf 119861129461846) (lf 15638012101) (lf 15638012101)) (node (lf 1859787) (lf 855785090914435128) (lf 1859787) (lf 1859787))) (node (node (lf 11476770955) (lf 3539307) (lf 999913477223612448) (lf 11476770955)) (node (lf 8781442908838841073806) (lf 94564443062316) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 131955422773448) (lf 954876377143345230) (lf 131955422773448) (lf 131955422773448)) (node (lf 132506789224625) (lf 639588114645499916) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 83418980840614172431630340) (lf 954858787440328750) (lf 1153035865627951152) (lf 83418980840614172431630340)) (node (lf 31339772796951) (lf 12080414772) (lf 31339772796951) (lf 31339772796951)) (node (lf 135804653068439) (lf 1022421578413490188) (lf 135804653068439) (lf 135804653068439)) (node (lf 66528440164409) (lf 122055320354830) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 1318945) (lf 14362001415) (lf 1318945) (lf 1318945)) (node (lf 4228309039) (lf 12482871354) (lf 4228309039) (lf 4228309039)) (node (lf 107598678076773038304280644) (lf 124806918242330) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3244301) (lf 8560145015501272629268) (lf 3244301) (lf 3244301)))) (node (node (node (lf 565253) (lf 3457359) (lf 936849882931986458) (lf 565253)) (node (lf 90673421238057828838834188) (lf 126452897726560) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 44535388921869) (lf 15435874400) (lf 44535388921869) (lf 44535388921869)) (node (lf 16980517101) (lf 1022424880169648188) (lf 16980517101) (lf 16980517101))) (node (node (lf 81605370723237347941498886) (lf 3408249) (lf 1153018272636338212) (lf 81605370723237347941498886)) (node (lf 97318524526737) (lf 8855419034664868462636) (lf 97318524526737) (lf 97318524526737)) (node (lf 14698586323) (lf 963886876543598676) (lf 14698586323) (lf 14698586323)) (node (lf 811091) (lf 7674566187574735667212) (lf 811091) (lf 811091))) (node (node (lf 117657945956486) (lf 98964099989511) (lf 1153030368606601272) (lf 117657945956486)) (node (lf 11511025036863824265240) (lf 981883682867068980) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 66526963769369) (lf 1022418280012775438) (lf 66526963769369) (lf 66526963769369)) (node (lf 2056379) (lf 7010591488410552565774) (lf 2056379) (lf 2056379))) (node (node (lf 88255274414891845003001860) (lf 1106040) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13624729795) (lf 7822347331036307374138) (lf 13624729795) (lf 13624729795)) (node (lf 9076870067985174806694) (lf 846764697520144416) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3244315) (lf 936831191234068502) (lf 3244315) (lf 3244315)))) (node (node (node (lf 204807) (lf 3277145) (lf 122060286918682) (lf 204807)) (node (lf 8707655931444491223180) (lf 1135039056553410672) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 122609573945543) (lf 139654083887216) (lf 122609573945543) (lf 122609573945543)) (node (lf 17114734831) (lf 972881979761164350) (lf 17114734831) (lf 17114734831))) (node (node (lf 3288604689) (lf 3408255) (lf 1153049058962374692) (lf 3288604689)) (node (lf 3959873587) (lf 119858445107246) (lf 3959873587) (lf 3959873587)) (node (lf 12544308436063486509076) (lf 1035945568885309526) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 1859763) (lf 8560117989505461846028) (lf 1859763) (lf 1859763))) (node (node (lf 14563877015) (lf 126452763508790) (lf 1153035866433257532) (lf 14563877015)) (node (lf 9224227824150620029098) (lf 14630469686) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1558312547386998810) (lf 1022418280415428628) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 141304358953183) (lf 140752387686414) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 1035920284480454790) (lf 131950321729612) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1630279) (lf 102262635266106) (lf 1630279) (lf 1630279)) (node (lf 108807456308923179341512744) (lf 846766896543399972) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3457325) (lf 7674593214670058078230) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 286727) (lf 3440955) (lf 999906879482658838) (lf 286727)) (node (lf 15637749925) (lf 1035944471588290644) (lf 15637749925) (lf 15637749925)) (node (lf 5436416069) (lf 13825409102) (lf 5436416069) (lf 5436416069)) (node (lf 811083) (lf 846773493613166640) (lf 811083) (lf 811083))) (node (node (lf 1646737) (lf 3408231) (lf 999903581618815008) (lf 1646737)) (node (lf 97318524477583) (lf 117659287601196) (lf 97318524477583) (lf 97318524477583)) (node (lf 62128917192783) (lf 139646433230924) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507192074449) (lf 140752723771472) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 82814444134824463330082835) (lf 1035922481221517356) (lf 7231952435987167510576) (lf 82814444134824463330082835)) (node (lf 99517816152213) (lf 954862082686631988) (lf 99517816152213) (lf 99517816152213)) (node (lf 48934106488855) (lf 124807724097604) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121147495) (lf 7010438366023221690382) (lf 8121147495) (lf 8121147495))) (node (node (lf 103364831641740) (lf 1080966174076698682) (lf 999917877820325958) (lf 103364831641740)) (node (lf 12685058221) (lf 1135024762163740726) (lf 12685058221) (lf 12685058221)) (node (lf 193520556769360) (lf 1022431474689376278) (lf 193520556769360) (lf 193520556769360)) (node (lf 3260675) (lf 1153011674492731412) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1597575) (lf 3211591) (lf 855771894291628058) (lf 1597575)) (node (lf 12550791339) (lf 119855827943514) (lf 12550791339) (lf 12550791339)) (node (lf 8560262142083443769540) (lf 131955757547606) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9224444023323630321834) (lf 936849884207251512) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1155085) (lf 3441009) (lf 8560262115688654241824) (lf 1155085)) (node (lf 1450033) (lf 7896134299634698403884) (lf 1450033) (lf 1450033)) (node (lf 1080978823360086160) (lf 113257751511118) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 8892402629997261095088) (lf 1152999579327774732) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 12147957909) (lf 12080685108) (lf 140752387964976) (lf 12147957909)) (node (lf 34638307581975) (lf 138550545711156) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076798002144061571222) (lf 972854491970469900) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13872496543863466164312) (lf 6789122473134578204686) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10805772432) (lf 14630838362) (lf 10805772432) (lf 10805772432)) (node (lf 140200551866543) (lf 119859250413626) (lf 140200551866543) (lf 140200551866543)) (node (lf 57731273252903) (lf 124807857881114) (lf 57731273252903) (lf 57731273252903)) (node (lf 3162383) (lf 999913476418306068) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1613957) (lf 3375445) (lf 140750105313306) (lf 1613957)) (node (lf 95119232770189) (lf 138546787385349) (lf 95119232770189) (lf 95119232770189)) (node (lf 12248998395249496195084) (lf 17046683744) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1957999) (lf 972880880249536572) (lf 1957999) (lf 1957999))) (node (node (lf 927820697673220230) (lf 3506553) (lf 999900283352317988) (lf 927820697673220230)) (node (lf 132503030833297) (lf 1135001672419835948) (lf 132503030833297) (lf 132503030833297)) (node (lf 14430134467) (lf 1135023662652194900) (lf 14430134467) (lf 14430134467)) (node (lf 2023669) (lf 6789140486433576091660) (lf 2023669) (lf 2023669))) (node (node (lf 2214797335) (lf 442375) (lf 999917876880801848) (lf 2214797335)) (node (lf 12416614552) (lf 98964100382772) (lf 12416614552) (lf 12416614552)) (node (lf 103972048137830297449857048) (lf 1022425976594284558) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 1711436586065756220) (lf 7674701296663068655630) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 774711505958748292) (lf 16912539772) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1613893) (lf 7896161328929044070458) (lf 1613893) (lf 1613893)) (node (lf 57731273498665) (lf 1022425977802244128) (lf 57731273498665) (lf 57731273498665)) (node (lf 3244321) (lf 6493974572352735019030) (lf 3244321) (lf 3244321)))) (node (node (node (lf 335889) (lf 3440987) (lf 8560027928508030550048) (lf 335889)) (node (lf 1433647) (lf 95669054717996) (lf 1433647) (lf 1433647)) (node (lf 122609439695047) (lf 113256409186380) (lf 122609439695047) (lf 122609439695047)) (node (lf 16040911055) (lf 1044959920871243838) (lf 16040911055) (lf 16040911055))) (node (node (lf 10805715087) (lf 3539327) (lf 7231952430489609371686) (lf 10805715087)) (node (lf 12550824099) (lf 131953073193006) (lf 12550824099) (lf 12550824099)) (node (lf 14295916693) (lf 119854821277786) (lf 14295916693) (lf 14295916693)) (node (lf 8389599349) (lf 1153025967607234572) (lf 8389599349) (lf 8389599349))) (node (node (lf 12416458905) (lf 139647037456438) (lf 1153049060572987452) (lf 12416458905)) (node (lf 1126004372998078634) (lf 16107044918) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 14967070923) (lf 1022425976996937748) (lf 14967070923) (lf 14967070923)) (node (lf 140204310257855) (lf 6789077440436839301140) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 2751782949) (lf 9060679756) (lf 2751782949) (lf 2751782949)) (node (lf 98531217821732469624815622) (lf 14362001484) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 132506789404873) (lf 1022431475628900388) (lf 132506789404873) (lf 132506789404873)) (node (lf 3260721) (lf 7969786155846221561878) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 548875) (lf 3244349) (lf 7969930271034297679894) (lf 548875)) (node (lf 1400875) (lf 981902375571374166) (lf 1400875) (lf 1400875)) (node (lf 7047094345) (lf 119860995244116) (lf 7047094345) (lf 7047094345)) (node (lf 1958125) (lf 1022431476434206768) (lf 1958125) (lf 1958125))) (node (node (lf 7379454317793767374980) (lf 3211625) (lf 8560172043696106668064) (lf 7379454317793767374980)) (node (lf 131403519221903) (lf 126455380754476) (lf 131403519221903) (lf 131403519221903)) (node (lf 53331750395921) (lf 1080990361923141708) (lf 53331750395921) (lf 53331750395921)) (node (lf 141303419347177) (lf 1044959922616074328) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 12013723795) (lf 94566053412871) (lf 7969840213335401267248) (lf 12013723795)) (node (lf 134702591025301) (lf 102266661453876) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311441748119) (lf 124803965206540) (lf 119311441748119) (lf 119311441748119)) (node (lf 8523800663) (lf 8559964868217642598414) (lf 8523800663) (lf 8523800663))) (node (node (lf 2214780943) (lf 1105996) (lf 999917878491414608) (lf 2214780943)) (node (lf 1135011022429913260) (lf 131948912345142) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 827491) (lf 138003608682518) (lf 827491) (lf 827491)) (node (lf 3383707) (lf 6936768486617095995412) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1335443) (lf 3342663) (lf 1044923081459761178) (lf 1335443)) (node (lf 1417261) (lf 1135026961791287386) (lf 1417261) (lf 1417261)) (node (lf 6107553867) (lf 14630518874) (lf 6107553867) (lf 6107553867)) (node (lf 7584194637) (lf 122058139525176) (lf 7584194637) (lf 7584194637))) (node (node (lf 81000834017446539126980612) (lf 3359091) (lf 1153049058693939232) (lf 81000834017446539126980612)) (node (lf 62125695672361) (lf 9298086849239174463532) (lf 62125695672361) (lf 62125695672361)) (node (lf 6107603027) (lf 1035941172046774350) (lf 6107603027) (lf 6107603027)) (node (lf 974965) (lf 1153002877862707212) (lf 974965) (lf 974965))) (node (node (lf 1237015) (lf 927840488210939956) (lf 999902483717783608) (lf 1237015)) (node (lf 93696104730988573316399126) (lf 1135006070465986612) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1777753) (lf 140752723214348) (lf 1777753) (lf 1777753)) (node (lf 13872496542763149099064) (lf 999887087736193038) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 11476983971) (lf 1106020) (lf 11476983971) (lf 11476983971)) (node (lf 139650796044462) (lf 131953878499386) (lf 139650796044462) (lf 139650796044462)) (node (lf 131407277777063) (lf 16846143514) (lf 131407277777063) (lf 131407277777063)) (node (lf 3178773) (lf 1153040261795479572) (lf 3178773) (lf 3178773)))) (node (node (node (lf 319495) (lf 3359063) (lf 1044939574134423578) (lf 319495)) (node (lf 103915728511117) (lf 131948912345095) (lf 103915728511117) (lf 103915728511117)) (node (lf 1695823) (lf 16912449636) (lf 1695823) (lf 1695823)) (node (lf 7584210991) (lf 1044938474623098940) (lf 7584210991) (lf 7584210991))) (node (node (lf 1187857) (lf 3391869) (lf 1153024869706203172) (lf 1187857)) (node (lf 1080961229026328720) (lf 927837185984872494) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 8043744303020015894674) (lf 1135023662652227668) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2056439) (lf 6789149493632830849036) (lf 2056439) (lf 2056439))) (node (node (lf 3825410069) (lf 113258623778870) (lf 140752388030520) (lf 3825410069)) (node (lf 1531963) (lf 12482723894) (lf 1531963) (lf 1531963)) (node (lf 977398781112287384) (lf 140752723230734) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 9445872513900345131196) (lf 1153029266276384782) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 56628540203047) (lf 17046757502) (lf 56628540203047) (lf 56628540203047)) (node (lf 97926090784102505085681668) (lf 9298122885732774887482) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 66527500754985) (lf 124809469231136) (lf 66527500754985) (lf 66527500754985)) (node (lf 3227941) (lf 7674566193072293806102) (lf 3227941) (lf 3227941)))) (node (node (node (lf 598057) (lf 3318163) (lf 7674638256163890004000) (lf 598057)) (node (lf 34637904994343) (lf 7822230229749414133804) (lf 34637904994343) (lf 34637904994343)) (node (lf 131405532684431) (lf 1144027563506122828) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040714415) (lf 124809469526084) (lf 16040714415) (lf 16040714415))) (node (node (lf 11879456909) (lf 11543814188) (lf 8560136018197622521894) (lf 11879456909)) (node (lf 31339638579221) (lf 1135002771931103278) (lf 31339638579221) (lf 31339638579221)) (node (lf 14564368533) (lf 1135026961187274842) (lf 14564368533) (lf 14564368533)) (node (lf 8389566565) (lf 1153040261258608652) (lf 8389566565) (lf 8389566565))) (node (node (lf 6107127819) (lf 12483354682) (lf 8560262132181328658494) (lf 6107127819)) (node (lf 68723570860077) (lf 8053686326) (lf 68723570860077) (lf 68723570860077)) (node (lf 2072789) (lf 1044959918052671508) (lf 2072789) (lf 2072789)) (node (lf 9445881521099197104318) (lf 720657306387431444) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 3288670245) (lf 113258623926350) (lf 3288670245) (lf 3288670245)) (node (lf 118211393151171) (lf 15435874380) (lf 118211393151171) (lf 118211393151171)) (node (lf 1080992019110232232) (lf 140752723410980) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3522869) (lf 7674674279463350894614) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3547567) (lf 8560262110191096102934) (lf 77978150488493595035746308)) (node (lf 3959808043) (lf 117656804687958) (lf 3959808043) (lf 3959808043)) (node (lf 14564270279) (lf 131955623329876) (lf 14564270279) (lf 14564270279)) (node (lf 1941675) (lf 140752723509296) (lf 1941675) (lf 1941675))) (node (node (lf 2885787659) (lf 3359083) (lf 999907979665391648) (lf 2885787659)) (node (lf 131403384938639) (lf 139649520484396) (lf 131403384938639) (lf 131403384938639)) (node (lf 101553901283135817486237712) (lf 1144046255204073548) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 141303419347121) (lf 17181728990) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 46732801122323) (lf 837765197128482862) (lf 1153025970023153712) (lf 46732801122323)) (node (lf 9002839869819446395028) (lf 116560312827956) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804250415255) (lf 1022413881831981068) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986667575) (lf 828740400520052750) (lf 7986667575) (lf 7986667575))) (node (node (lf 4228079639) (lf 14227767303) (lf 1153049061915164752) (lf 4228079639)) (node (lf 69823216705591) (lf 1135033558256894006) (lf 69823216705591) (lf 69823216705591)) (node (lf 1892579) (lf 124805307432986) (lf 1892579) (lf 1892579)) (node (lf 3260681) (lf 1153022669609173012) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1089541) (lf 3457357) (lf 140748628738074) (lf 1089541)) (node (lf 33538393350157) (lf 9060515936) (lf 33538393350157) (lf 33538393350157)) (node (lf 13893197963) (lf 14630715482) (lf 13893197963) (lf 13893197963)) (node (lf 7315693613) (lf 140749837197368) (lf 7315693613) (lf 7315693613))) (node (node (lf 774698310208405636) (lf 3506547) (lf 6936768495413189017636) (lf 774698310208405636)) (node (lf 11216124826914795126800) (lf 8855392013067104190508) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 5839151123) (lf 8043744303011894837332) (lf 5839151123) (lf 5839151123)) (node (lf 1007735) (lf 122055186137100) (lf 1007735) (lf 1007735))) (node (node (lf 118207768879251) (lf 98964972765236) (lf 7969849224932702535736) (lf 118207768879251)) (node (lf 66524279136309) (lf 954862083760619572) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332287332425) (lf 1022405085873045518) (lf 53332287332425) (lf 53332287332425)) (node (lf 1007675) (lf 1153011674090078222) (lf 1007675) (lf 1007675))) (node (node (lf 29140078338083) (lf 16107217008) (lf 29140078338083) (lf 29140078338083)) (node (lf 4765294659) (lf 927843783054819386) (lf 4765294659) (lf 4765294659)) (node (lf 135805189808295) (lf 1022407286104293408) (lf 135805189808295) (lf 135805189808295)) (node (lf 3293461) (lf 720658405899059222) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1368199) (lf 3490135) (lf 972891874627551258) (lf 1368199)) (node (lf 130303739076749) (lf 9060679780) (lf 130303739076749) (lf 130303739076749)) (node (lf 12322920481182758551566) (lf 138553901154406) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 8523735119) (lf 140754334220348) (lf 8523735119) (lf 8523735119))) (node (node (lf 5435957263) (lf 3506557) (lf 8560226089090658467876) (lf 5435957263)) (node (lf 3691421747) (lf 11677564974) (lf 3691421747) (lf 3691421747)) (node (lf 48933972254741) (lf 1135023662652391508) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056419) (lf 1153018271025725452) (lf 2056419) (lf 2056419))) (node (node (lf 5973155865) (lf 119855827861558) (lf 1153029269363392572) (lf 5973155865)) (node (lf 94905178124558541550600218) (lf 622646) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 119311240331416) (lf 1022405086275698708) (lf 119311240331416) (lf 119311240331416)) (node (lf 1720444884832141374) (lf 1153035863346249742) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 127005338443943) (lf 9060483148) (lf 127005338443943) (lf 127005338443943)) (node (lf 109964384813188) (lf 9298140900131284402234) (lf 109964384813188) (lf 109964384813188)) (node (lf 66527500738633) (lf 140754333990944) (lf 66527500738633) (lf 66527500738633)) (node (lf 3211559) (lf 6789140491931134230550) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1384583) (lf 3490145) (lf 7969822190140798730272) (lf 1384583)) (node (lf 34637770711055) (lf 8486313016404165951532) (lf 34637770711055) (lf 34637770711055)) (node (lf 8781587041621250719886) (lf 117655797940300) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 62129454063665) (lf 1022435875957178438) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14027202705) (lf 927836090164428844) (lf 1153025969352065062) (lf 14027202705)) (node (lf 33538661720085) (lf 8855401021365870575662) (lf 33538661720085) (lf 33538661720085)) (node (lf 16443416773) (lf 126451891093600) (lf 16443416773) (lf 16443416773)) (node (lf 7852564533) (lf 666610811921399822) (lf 7852564533) (lf 7852564533))) (node (node (lf 12684894357) (lf 954865384510095418) (lf 1153030369411907652) (lf 12684894357)) (node (lf 1423205656064114732) (lf 113257751363638) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 140202699612367) (lf 1022405086409916438) (lf 140202699612367) (lf 140202699612367)) (node (lf 141304291885296) (lf 6789122476433113088020) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 7046832169) (lf 113258624122958) (lf 7046832169) (lf 7046832169)) (node (lf 8486430125394151096454) (lf 17046683724) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 909421) (lf 1022420480646676518) (lf 909421) (lf 909421)) (node (lf 3473719) (lf 1153022669743390742) (lf 3473719) (lf 3473719)))))) (node (node (node (node (node (lf 286725) (lf 3309881) (lf 7969849206241004863510) (lf 286725)) (node (lf 15637749927) (lf 116557293027412) (lf 15637749927) (lf 15637749927)) (node (lf 5436416071) (lf 13825245262) (lf 5436416071) (lf 5436416071)) (node (lf 1007727) (lf 1044959919260631078) (lf 1007727) (lf 1007727))) (node (node (lf 1646725) (lf 3457381) (lf 1153024869437767712) (lf 1646725)) (node (lf 105015240155307) (lf 11543347244) (lf 105015240155307) (lf 105015240155307)) (node (lf 53331750412365) (lf 6711672908) (lf 53331750412365) (lf 53331750412365)) (node (lf 13577312605488242360368) (lf 124809469624400) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 3422724115) (lf 94566926254124) (lf 140752387883046) (lf 3422724115)) (node (lf 101716973740197) (lf 9298239972726016966702) (lf 101716973740197) (lf 101716973740197)) (node (lf 48934106587207) (lf 1144052852273938552) (lf 48934106587207) (lf 48934106587207)) (node (lf 138554908508340) (lf 5903633721598635327502) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 1220749) (lf 102261024309253) (lf 140752388128836) (lf 1220749)) (node (lf 12685107373) (lf 1135023662652096566) (lf 12685107373) (lf 12685107373)) (node (lf 139652943790286) (lf 846759199962005526) (lf 139652943790286) (lf 139652943790286)) (node (lf 3162371) (lf 6789140490831622602772) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1138823) (lf 3293509) (lf 738678302235164698) (lf 1138823)) (node (lf 12550774955) (lf 1135024762902249558) (lf 12550774955) (lf 12550774955)) (node (lf 14564335817) (lf 14362083414) (lf 14564335817) (lf 14564335817)) (node (lf 1859755) (lf 882806688678707256) (lf 1859755) (lf 1859755))) (node (node (lf 11476787339) (lf 3285391) (lf 8560226086891635212320) (lf 11476787339)) (node (lf 8781505959783715651726) (lf 94564711497772) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 114912791167120) (lf 954876378753957966) (lf 114912791167120) (lf 114912791167120)) (node (lf 141303419117745) (lf 5903597691702104670220) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10182981059645083369476) (lf 95666437914670) (lf 999917876343930928) (lf 10182981059645083369476)) (node (lf 34638441930791) (lf 126455917625396) (lf 34638441930791) (lf 34638441930791)) (node (lf 135804116066455) (lf 1022424876948422668) (lf 135804116066455) (lf 135804116066455)) (node (lf 66528306077753) (lf 1044913185855062030) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 6509830169) (lf 14362402902) (lf 6509830169) (lf 6509830169)) (node (lf 69823216672815) (lf 113262180548666) (lf 69823216672815) (lf 69823216672815)) (node (lf 107598678076773038304280612) (lf 103360737280026) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3260685) (lf 1153025968144105492) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1155205) (lf 3490127) (lf 122058139172890) (lf 1155205)) (node (lf 97318390292645) (lf 131950321729632) (lf 97318390292645) (lf 97318390292645)) (node (lf 42336231399437) (lf 16107044960) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175177901) (lf 891816086956720188) (lf 16175177901) (lf 16175177901))) (node (node (lf 113811198713999) (lf 3424633) (lf 7231952429390097743908) (lf 113811198713999)) (node (lf 132503030849709) (lf 1080958476085887020) (lf 132503030849709) (lf 132503030849709)) (node (lf 14295916739) (lf 9298122900026426048596) (lf 14295916739) (lf 14295916739)) (node (lf 811059) (lf 999887087601975308) (lf 811059) (lf 811059))) (node (node (lf 117657878806662) (lf 1135006071070359604) (lf 999913478834225208) (lf 117657878806662)) (node (lf 94300641405253634983526424) (lf 1135006070466150452) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 103971162662587912732344344) (lf 846754801915494414) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2072701) (lf 999900281875922958) (lf 2072701) (lf 2072701))) (node (node (lf 99517413499043) (lf 16912449541) (lf 99517413499043) (lf 99517413499043)) (node (lf 14161600707) (lf 927843784262795322) (lf 14161600707) (lf 14161600707)) (node (lf 1908841) (lf 1022420480244023328) (lf 1908841) (lf 1908841)) (node (lf 3277083) (lf 972859988789903382) (lf 3277083) (lf 3277083)))) (node (node (node (lf 335879) (lf 3342681) (lf 140751984590874) (lf 335879)) (node (lf 8707709976289488486540) (lf 1144046255204073479) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912858267791) (lf 16912449656) (lf 114912858267791) (lf 114912858267791)) (node (lf 16175194319) (lf 1022435875420307518) (lf 16175194319) (lf 16175194319))) (node (node (lf 5436088337) (lf 3441023) (lf 6789194543922755797030) (lf 5436088337)) (node (lf 12550840499) (lf 11677728814) (lf 12550840499) (lf 12550840499)) (node (lf 14564368595) (lf 117655798054998) (lf 14564368595) (lf 14564368595)) (node (lf 1728691) (lf 1153022669072302092) (lf 1728691) (lf 1728691))) (node (node (lf 10805780629) (lf 8926462006) (lf 999917877149237308) (lf 10805780629)) (node (lf 1126004373065261234) (lf 786486) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 12765696388194831515674) (lf 846758100450377748) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 141304358953151) (lf 1153049057485979662) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1035923583082487942) (lf 131948912148487) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 56630687948871) (lf 9298239979323086733370) (lf 56630687948871) (lf 56630687948871)) (node (lf 108807751456828358694338600) (lf 1022420480512458788) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3457327) (lf 999890386807996438) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 548871) (lf 3473723) (lf 1153029266813255702) (lf 548871)) (node (lf 12416589993) (lf 116556286296071) (lf 12416589993) (lf 12416589993)) (node (lf 5973286981) (lf 138552290541646) (lf 5973286981) (lf 5973286981)) (node (lf 811051) (lf 1022420481317765168) (lf 811051) (lf 811051))) (node (node (lf 1384601) (lf 3424615) (lf 1153025968949411872) (lf 1384601)) (node (lf 131403519221927) (lf 119858310889516) (lf 131403519221927) (lf 131403519221927)) (node (lf 53331750395977) (lf 126450683117644) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507192074417) (lf 140751448006736) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10134659219) (lf 1035922479140667399) (lf 999900284157624368) (lf 10134659219)) (node (lf 103916265447589) (lf 963869282075590708) (lf 103916265447589) (lf 103916265447589)) (node (lf 12618104419557713788998) (lf 1022395190134030348) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 8121147479) (lf 7674521152677973508110) (lf 8121147479) (lf 8121147479))) (node (node (lf 2214813719) (lf 1144016568994218042) (lf 1153040265150922822) (lf 2214813719)) (node (lf 139100905971885) (lf 1135026961187029046) (lf 139100905971885) (lf 139100905971885)) (node (lf 193520556769312) (lf 972859989528608790) (lf 193520556769312) (lf 193520556769312)) (node (lf 3293443) (lf 8560036929110215540756) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1204363) (lf 3227975) (lf 936836688792256538) (lf 1204363)) (node (lf 11745452171) (lf 1035947770123173978) (lf 11745452171) (lf 11745452171)) (node (lf 1663051) (lf 14362280022) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 1022431476971077688) (lf 1941613) (lf 1941613))) (node (node (lf 42334217707533) (lf 3457393) (lf 1153040262600785952) (lf 42334217707533)) (node (lf 62125695688749) (lf 927836087681400876) (lf 62125695688749) (lf 62125695688749)) (node (lf 131955422724240) (lf 1144027563506270286) (lf 131955422724240) (lf 131955422724240)) (node (lf 9445818464107209818288) (lf 6051198665889813790732) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 14295441557) (lf 12080021511) (lf 1153049059767681072) (lf 14295441557)) (node (lf 93696104730989123407855654) (lf 139650057355316) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076770979996205891734) (lf 1022435872064864268) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 13872496543863466164280) (lf 7010483402019495477262) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 2617548835) (lf 1089632) (lf 2617548835) (lf 2617548835)) (node (lf 12819316910) (lf 12483035194) (lf 12819316910) (lf 12819316910)) (node (lf 108203214782563847118798918) (lf 124808529051674) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3244303) (lf 8560226080294565445652) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1105927) (lf 3424597) (lf 936853181466918938) (lf 1105927)) (node (lf 103915728511141) (lf 138547391594592) (lf 103915728511141) (lf 103915728511141)) (node (lf 12249124497688531386380) (lf 15435874404) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7584211047) (lf 1022435875286089788) (lf 7584211047) (lf 7584211047))) (node (node (lf 7600842263877932630150) (lf 3187075) (lf 8560118002699601379364) (lf 7600842263877932630150)) (node (lf 797232803100295312) (lf 98967723868206) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14430134419) (lf 1035944469373681748) (lf 14430134419) (lf 14430134419)) (node (lf 2007267) (lf 7969732107153134878732) (lf 2007267) (lf 2007267))) (node (node (lf 3825410071) (lf 1105974) (lf 8560262128882793775160) (lf 3825410071)) (node (lf 101716906541208) (lf 8855473082258443518004) (lf 101716906541208) (lf 101716906541208)) (node (lf 119311441764553) (lf 1022431474152505358) (lf 119311441764553) (lf 119311441764553)) (node (lf 1711436586065690684) (lf 7969849201842958352398) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 810740302977712260) (lf 17046683653) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 55530505183301) (lf 954865383637680186) (lf 55530505183301) (lf 55530505183301)) (node (lf 66528037642343) (lf 1022431475360464928) (lf 66528037642343) (lf 66528037642343)) (node (lf 3277089) (lf 6789122477532624715798) (lf 3277089) (lf 3277089)))) (node (node (node (lf 598033) (lf 3473755) (lf 1153011675298037792) (lf 598033)) (node (lf 26941189349415) (lf 98967589650476) (lf 26941189349415) (lf 26941189349415)) (node (lf 113813078204559) (lf 1080977167783411788) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040911023) (lf 1022425980218163268) (lf 16040911023) (lf 16040911023))) (node (node (lf 11879456911) (lf 94566925910060) (lf 7674674288259443916838) (lf 11879456911)) (node (lf 12550824083) (lf 11677925422) (lf 12550824083) (lf 12550824083)) (node (lf 117112149942421) (lf 1135026961187078234) (lf 117112149942421) (lf 117112149942421)) (node (lf 8121131109) (lf 1153029266142167052) (lf 8121131109) (lf 8121131109))) (node (node (lf 14563942553) (lf 12482723845) (lf 1153029269497610302) (lf 14563942553)) (node (lf 1548349) (lf 983094) (lf 1548349) (lf 1548349)) (node (lf 1126021967331868874) (lf 1022431474555158548) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 9445881521099734106334) (lf 999881590580625428) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 3288670247) (lf 138547391594572) (lf 3288670247) (lf 3288670247)) (node (lf 98531217821735768226848774) (lf 14630469708) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 132506789404841) (lf 1022435873675477028) (lf 132506789404841) (lf 132506789404841)) (node (lf 3309873) (lf 999895884366217238) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 286739) (lf 3277117) (lf 999913476552523798) (lf 286739)) (node (lf 3154485291) (lf 117656670437462) (lf 3154485291) (lf 3154485291)) (node (lf 7047159881) (lf 14227865684) (lf 7047159881) (lf 7047159881)) (node (lf 1941731) (lf 1022435874480783408) (lf 1941731) (lf 1941731))) (node (node (lf 1138699) (lf 3260777) (lf 1153029267484344352) (lf 1138699)) (node (lf 96218744414351) (lf 131952938975276) (lf 96218744414351) (lf 96218744414351)) (node (lf 62127843418129) (lf 126451891093580) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507057856721) (lf 140751984681048) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14161207443) (lf 1135001673023848492) (lf 999902483180912688) (lf 14161207443)) (node (lf 6936804533563976614036) (lf 7600896326860307644468) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 122610110881991) (lf 1022405085738827788) (lf 122610110881991) (lf 122610110881991)) (node (lf 8523800631) (lf 1153003977508569102) (lf 8523800631) (lf 8523800631))) (node (node (lf 4228128791) (lf 13825531982) (lf 8560262142076933308496) (lf 4228128791)) (node (lf 1564735) (lf 8053882934) (lf 1564735) (lf 1564735)) (node (lf 843875) (lf 1044959918186889238) (lf 843875) (lf 843875)) (node (lf 3178761) (lf 1153018271562596372) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597587) (lf 3375437) (lf 140748226035738) (lf 1597587)) (node (lf 26941055131661) (lf 1135026961925505114) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107521091) (lf 14630551642) (lf 6107521091) (lf 6107521091)) (node (lf 7584194605) (lf 124809469427768) (lf 7584194605) (lf 7584194605))) (node (node (lf 9887797121270329483268) (lf 3391859) (lf 6789149506826970382372) (lf 9887797121270329483268)) (node (lf 62125695672337) (lf 7896161321232462676012) (lf 62125695672337) (lf 62125695672337)) (node (lf 5704933395) (lf 9298194954321929224270) (lf 5704933395) (lf 5704933395)) (node (lf 958563) (lf 999881590043754508) (lf 958563) (lf 958563))) (node (node (lf 3691175955) (lf 954862085975212084) (lf 8560136028093227171896) (lf 3691175955)) (node (lf 1515577) (lf 8486430114392524308532) (lf 1515577) (lf 1515577)) (node (lf 53332287348821) (lf 1022398488803180558) (lf 53332287348821) (lf 53332287348821)) (node (lf 1024123) (lf 8560009904213916385294) (lf 1024123) (lf 1024123))) (node (node (lf 12013854883) (lf 15435874309) (lf 12013854883) (lf 12013854883)) (node (lf 17047216302) (lf 12483231802) (lf 17047216302) (lf 17047216302)) (node (lf 135805324288167) (lf 127558583386138) (lf 135805324288167) (lf 135805324288167)) (node (lf 3195157) (lf 1044957169273602068) (lf 3195157) (lf 3195157)))) (node (node (node (lf 581639) (lf 3408215) (lf 140750239547418) (lf 581639)) (node (lf 130304812916909) (lf 131950455947364) (lf 130304812916909) (lf 130304812916909)) (node (lf 44535523106831) (lf 17046683748) (lf 44535523106831) (lf 44535523106831)) (node (lf 8523735143) (lf 1044959920737026108) (lf 8523735143) (lf 8523735143))) (node (node (lf 1140973581) (lf 3416479) (lf 1153025969217847332) (lf 1140973581)) (node (lf 1080961229026295952) (lf 1035923578652377134) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1744981) (lf 8855473099850629562452) (lf 1744981) (lf 1744981)) (node (lf 2023651) (lf 7674638245168773726220) (lf 2023651) (lf 2023651))) (node (node (lf 5972893717) (lf 116557292929078) (lf 1153049060304551992) (lf 5972893717)) (node (lf 34638710399003) (lf 927843783054671926) (lf 34638710399003) (lf 34638710399003)) (node (lf 119311374647448) (lf 140754333843470) (lf 119311374647448) (lf 119311374647448)) (node (lf 2089087) (lf 1153030365788028942) (lf 2089087) (lf 2089087))) (node (node (lf 88858040197222780681601030) (lf 113254932774917) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 97926681079912863791333380) (lf 981886980059775034) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66528037642341) (lf 138003608764448) (lf 66528037642341) (lf 66528037642341)) (node (lf 3260709) (lf 7969714098252183502870) (lf 3260709) (lf 3260709)))) (node (node (node (lf 79791760605869320014184452) (lf 3375457) (lf 999895885037305888) (lf 79791760605869320014184452)) (node (lf 26941189316623) (lf 8043591158634331406380) (lf 26941189316623) (lf 26941189316623)) (node (lf 131406606491791) (lf 981901273039798348) (lf 131406606491791) (lf 131406606491791)) (node (lf 1974385) (lf 1044959921273897028) (lf 1974385) (lf 1974385))) (node (node (lf 14026940557) (lf 11543085063) (lf 1153024869840420902) (lf 14026940557)) (node (lf 33538930286629) (lf 927837187461464110) (lf 33538930286629) (lf 33538930286629)) (node (lf 134704738771141) (lf 126450683117664) (lf 134704738771141) (lf 134704738771141)) (node (lf 8389566549) (lf 140752387670028) (lf 8389566549) (lf 8389566549))) (node (node (lf 6107389979) (lf 102263507484730) (lf 1153040264614051902) (lf 6107389979)) (node (lf 68723570810925) (lf 138546787221558) (lf 68723570810925) (lf 68723570810925)) (node (lf 16913219796) (lf 1130531059751780372) (lf 16913219796) (lf 16913219796)) (node (lf 9408965512754617893054) (lf 936830091722440724) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 3825541157) (lf 113256409186311) (lf 3825541157) (lf 3825541157)) (node (lf 127007486173379) (lf 16107044940) (lf 127007486173379) (lf 127007486173379)) (node (lf 128108541313192) (lf 1022413883576811558) (lf 128108541313192) (lf 128108541313192)) (node (lf 3359031) (lf 7969822184643240591382) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1138821) (lf 3178821) (lf 1153040261929697302) (lf 1138821)) (node (lf 3959775267) (lf 1035945571099918422) (lf 3959775267) (lf 3959775267)) (node (lf 15638012103) (lf 14228062292) (lf 15638012103) (lf 15638012103)) (node (lf 1958115) (lf 140754334122032) (lf 1958115) (lf 1958115))) (node (node (lf 5033271307) (lf 3391851) (lf 8560181050895361425440) (lf 5033271307)) (node (lf 131404458745999) (lf 927836086473424940) (lf 131404458745999) (lf 131404458745999)) (node (lf 101553901350691461298454544) (lf 138546787582028) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 132507057660081) (lf 17181925598) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 46732801155093) (lf 11678031918) (lf 1153029268558086192) (lf 46732801155093)) (node (lf 9002857884217955877012) (lf 117659824472116) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122609976631447) (lf 1022418279878557708) (lf 122609976631447) (lf 122609976631447)) (node (lf 17114783975) (lf 855761998686928910) (lf 17114783975) (lf 17114783975))) (node (node (lf 4228079631) (lf 14228185172) (lf 140752388292696) (lf 4228079631)) (node (lf 4228341807) (lf 1135039055815114806) (lf 4228341807) (lf 4228341807)) (node (lf 1859779) (lf 124805575901210) (lf 1859779) (lf 1859779)) (node (lf 3293449) (lf 999902481301864468) (lf 3293449) (lf 3293449)))) (node (node (node (lf 106501) (lf 3490125) (lf 828759092217905178) (lf 106501)) (node (lf 33538124849165) (lf 126450683084805) (lf 33538124849165) (lf 33538124849165)) (node (lf 14698504387) (lf 138553095848026) (lf 14698504387) (lf 14698504387)) (node (lf 8389501005) (lf 140752723574840) (lf 8389501005) (lf 8389501005))) (node (node (lf 1171471) (lf 3539315) (lf 7969786163542802956324) (lf 1171471)) (node (lf 11216124826914795094032) (lf 954857687056285740) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 6107586627) (lf 963886874932985940) (lf 6107586627) (lf 6107586627)) (node (lf 974947) (lf 140746883809292) (lf 974947) (lf 974947))) (node (node (lf 83573018345606) (lf 98964972798004) (lf 8560145035292481929272) (lf 83573018345606)) (node (lf 66524279136297) (lf 8855392017465150701620) (lf 66524279136297) (lf 66524279136297)) (node (lf 66526963769429) (lf 1022407284896333838) (lf 66526963769429) (lf 66526963769429)) (node (lf 2072827) (lf 1153012773601722382) (lf 2072827) (lf 2072827))) (node (node (lf 55528894341157) (lf 16107044871) (lf 55528894341157) (lf 55528894341157)) (node (lf 5033746499) (lf 102261024456762) (lf 5033746499) (lf 5033746499)) (node (lf 9076870068535266394310) (lf 1022408385615937568) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3326229) (lf 792716001010728982) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1630343) (lf 3178841) (lf 122059749982234) (lf 1630343)) (node (lf 130304812884109) (lf 126452897874022) (lf 130304812884109) (lf 130304812884109)) (node (lf 12322920480632667160590) (lf 139653412798566) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 8523735087) (lf 1022424880303865918) (lf 8523735087) (lf 8523735087))) (node (node (lf 2214731789) (lf 3539325) (lf 1153035864822644772) (lf 2214731789)) (node (lf 3959857203) (lf 113261375242286) (lf 3959857203) (lf 3959857203)) (node (lf 12544308436063486623812) (lf 9372081013107238862932) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2056403) (lf 7231952416195958210572) (lf 2056403) (lf 2056403))) (node (node (lf 10268893333) (lf 8926265398) (lf 1153030368875036732) (lf 10268893333)) (node (lf 94905178115550791936065562) (lf 13825065014) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1794139) (lf 1022407285298987028) (lf 1794139) (lf 1794139)) (node (lf 1720444884832075838) (lf 999917874062229518) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 127005338427555) (lf 6711508999) (lf 127005338427555) (lf 127005338427555)) (node (lf 954873085387358340) (lf 102261293056058) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 66527500738601) (lf 1022408385884373028) (lf 66527500738601) (lf 66527500738601)) (node (lf 3309863) (lf 999889287296352278) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1646727) (lf 3514795) (lf 999900283083882528) (lf 1646727)) (node (lf 91277957943850287122169894) (lf 810742498980167724) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8781650092566125297806) (lf 1135024762163740748) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13577312605488510992464) (lf 124809469542470) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 7674638256168252850316) (lf 954857687928700972) (lf 1153029267886997542) (lf 7674638256168252850316)) (node (lf 93091568025198314593337380) (lf 9298122879135705120814) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14295802005) (lf 126451891093604) (lf 14295802005) (lf 14295802005)) (node (lf 7852433461) (lf 5903624714399380570126) (lf 7852433461) (lf 7852433461))) (node (node (lf 1319061) (lf 954865384644313146) (lf 7969930296323065118788) (lf 1319061)) (node (lf 1423205656064065580) (lf 963886874261880886) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 140202699579599) (lf 1022407285433204758) (lf 140202699579599) (lf 140202699579599)) (node (lf 17249059068) (lf 999887088138846228) (lf 17249059068) (lf 17249059068))) (node (node (lf 7046897705) (lf 1135020364721520718) (lf 7046897705) (lf 7046897705)) (node (lf 8486466154191170060422) (lf 116562057658446) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 893027) (lf 1022424878693253158) (lf 893027) (lf 893027)) (node (lf 3522871) (lf 999902481436082198) (lf 3522871) (lf 3522871)))))) (node (node (node (node (node (lf 90119) (lf 3359035) (lf 999903580947726358) (lf 90119)) (node (lf 11879653541) (lf 116557158842452) (lf 11879653541) (lf 11879653541)) (node (lf 5973286983) (lf 126457662455886) (lf 5973286983) (lf 5973286983)) (node (lf 909387) (lf 140752723427366) (lf 909387) (lf 909387))) (node (node (lf 1253521) (lf 3506533) (lf 7674701306558673305632) (lf 1253521)) (node (lf 97318524510351) (lf 113261241024556) (lf 97318524510351) (lf 97318524510351)) (node (lf 62127843434573) (lf 8053850188) (lf 62127843434573) (lf 62127843434573)) (node (lf 13577312604388730732592) (lf 1044959922079203408) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 5570207763) (lf 94566926286892) (lf 1153049059096592422) (lf 5570207763)) (node (lf 101716973740181) (lf 1144009971320422446) (lf 101716973740181) (lf 101716973740181)) (node (lf 48934106587159) (lf 124805308178464) (lf 48934106587159) (lf 48934106587159)) (node (lf 2023543) (lf 6493929531958414721038) (lf 2023543) (lf 2023543))) (node (node (lf 1548437) (lf 102263507648570) (lf 1153049061109858372) (lf 1548437)) (node (lf 139100906021037) (lf 1080981565829988406) (lf 139100906021037) (lf 139100906021037)) (node (lf 139652943757518) (lf 1022424877619511318) (lf 139652943757518) (lf 139652943757518)) (node (lf 3195139) (lf 7969732111551181389844) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1204359) (lf 3342661) (lf 792721498568917018) (lf 1204359)) (node (lf 11611234443) (lf 119855827910746) (lf 11611234443) (lf 11611234443)) (node (lf 15638077641) (lf 14362116182) (lf 15638077641) (lf 15638077641)) (node (lf 2056363) (lf 1022424879901212728) (lf 2056363) (lf 2056363))) (node (node (lf 13624270987) (lf 3375473) (lf 1153035864554209312) (lf 13624270987)) (node (lf 8781505959783715618958) (lf 1080958476085723180) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1080978823360086160) (lf 9298113889528636407886) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 9445818464107210014928) (lf 6051171644292049518604) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10182981059645284720644) (lf 1080959577006932014) (lf 1153040263674527792) (lf 10182981059645284720644)) (node (lf 34638441930775) (lf 131953475846196) (lf 34638441930775) (lf 34638441930775)) (node (lf 9076798002144061571270) (lf 1022425976460066828) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 66528305946681) (lf 140747018027022) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 6509830161) (lf 14630821978) (lf 6509830161) (lf 6509830161)) (node (lf 8523341879) (lf 116560715481146) (lf 8523341879) (lf 8523341879)) (node (lf 107598678076771388835266596) (lf 124807186710554) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3293453) (lf 1153029266679037972) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1220741) (lf 3244369) (lf 1044936275599491098) (lf 1220741)) (node (lf 103915728511147) (lf 131948912312327) (lf 103915728511147) (lf 103915728511147)) (node (lf 44535388872717) (lf 983136) (lf 44535388872717) (lf 44535388872717)) (node (lf 16980484269) (lf 936852083230507068) (lf 16980484269) (lf 16980484269))) (node (node (lf 113811198697611) (lf 3449251) (lf 7674674287159932289060) (lf 113811198697611)) (node (lf 132503030849705) (lf 8855473077860397006892) (lf 132503030849705) (lf 132503030849705)) (node (lf 14295916691) (lf 116554944217172) (lf 14295916691) (lf 14295916691)) (node (lf 679987) (lf 8560009903114404757516) (lf 679987) (lf 679987))) (node (node (lf 1253401) (lf 102263507337270) (lf 8560226100085774745656) (lf 1253401)) (node (lf 11511308765289616048152) (lf 1035926877187637300) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 103972048106303450790821912) (lf 1022420479036063758) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 1711436586065756268) (lf 1153022669206519822) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 99517413531813) (lf 16912523388) (lf 99517413531813) (lf 99517413531813)) (node (lf 14161633475) (lf 8855364999165921312826) (lf 14161633475) (lf 14161633475)) (node (lf 62129454243941) (lf 1022421579755667488) (lf 62129454243941) (lf 62129454243941)) (node (lf 3359007) (lf 122055857225750) (lf 3359007) (lf 3359007)))) (node (node (node (lf 598023) (lf 3359067) (lf 17181687834) (lf 598023)) (node (lf 8707709974640019669132) (lf 138547391594616) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 122609573945487) (lf 17046683768) (lf 122609573945487) (lf 122609573945487)) (node (lf 16175194287) (lf 124809469476926) (lf 16175194287) (lf 16175194287))) (node (node (lf 5436219409) (lf 3473791) (lf 8560081975002093977638) (lf 5436219409)) (node (lf 12148170915) (lf 11677761582) (lf 12148170915) (lf 12148170915)) (node (lf 119311307530437) (lf 1135024762164019286) (lf 119311307530437) (lf 119311307530437)) (node (lf 9224480056518695862450) (lf 7969840193544191967244) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12416393365) (lf 8053506055) (lf 1153040264479834172) (lf 12416393365)) (node (lf 1126004373065261226) (lf 819254) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 12765696388194831515674) (lf 1022420479438716948) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 141304358887615) (lf 675621309711040532) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1035923583015338118) (lf 131950455947340) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 98530627489893313900199942) (lf 13825065036) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108807751488355205487591464) (lf 1022424878559035428) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3211569) (lf 1153012774138593302) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 155659) (lf 3506491) (lf 999907978994302998) (lf 155659)) (node (lf 15637815465) (lf 116557293224020) (lf 15637815465) (lf 15637815465)) (node (lf 7047028805) (lf 139651802185806) (lf 7047028805) (lf 7047028805)) (node (lf 614443) (lf 1022424879364341808) (lf 614443) (lf 614443))) (node (node (lf 1646745) (lf 3457383) (lf 7305793446681575456800) (lf 1646745)) (node (lf 105015240155279) (lf 11543511084) (lf 105015240155279) (lf 105015240155279)) (node (lf 62127843418185) (lf 131948912345164) (lf 62127843418185) (lf 62127843418185)) (node (lf 141303419363537) (lf 140754334384208) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 12013707411) (lf 1080958477495304236) (lf 8560118009296671146032) (lf 12013707411)) (node (lf 101716973625493) (lf 98962757828660) (lf 101716973625493) (lf 101716973625493)) (node (lf 12618104419557713788950) (lf 1022398488668962828) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 8121147447) (lf 7969669057857863204878) (lf 8121147447) (lf 8121147447))) (node (node (lf 2214813711) (lf 1089612) (lf 140752388145222) (lf 2214813711)) (node (lf 16980091061) (lf 138546787385398) (lf 16980091061) (lf 16980091061)) (node (lf 193520556703776) (lf 1022435872735952918) (lf 193520556703776) (lf 193520556703776)) (node (lf 3416479) (lf 1153012774004375572) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1335435) (lf 3260743) (lf 972865486348091418) (lf 1335435)) (node (lf 12550758563) (lf 119855693889626) (lf 12550758563) (lf 12550758563)) (node (lf 5302231115) (lf 138552827412566) (lf 5302231115) (lf 5302231115)) (node (lf 7584194661) (lf 972878681226281016) (lf 7584194661) (lf 7584194661))) (node (node (lf 9887652990688889487364) (lf 3482023) (lf 1044957170078908448) (lf 9887652990688889487364)) (node (lf 62125695688745) (lf 8855364991469339918380) (lf 62125695688745) (lf 62125695688745)) (node (lf 1728595) (lf 1035941170838798414) (lf 1728595) (lf 1728595)) (node (lf 9445818464106941382832) (lf 7231790286609372577804) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 14295670933) (lf 12080701492) (lf 7674692312553558081592) (lf 14295670933)) (node (lf 93696104730989123407855638) (lf 1035926877187440692) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798002144061472918) (lf 124809469067276) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 13872496543863466033208) (lf 7674566188674247294990) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 11208532131) (lf 1106016) (lf 11208532131) (lf 11208532131)) (node (lf 139650796044462) (lf 12483067962) (lf 139650796044462) (lf 139650796044462)) (node (lf 108203214782563847118798886) (lf 124809065988122) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3260687) (lf 1153035863748902932) (lf 3260687) (lf 3260687)))) (node (node (node (lf 122887) (lf 3473749) (lf 972881979022753818) (lf 122887)) (node (lf 97318390243469) (lf 138547525812320) (lf 97318390243469) (lf 97318390243469)) (node (lf 12249124496039062568972) (lf 16107044964) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8523751535) (lf 122058407960636) (lf 8523751535) (lf 8523751535))) (node (node (lf 927837190414786694) (lf 3219847) (lf 1153022670682914852) (lf 927837190414786694)) (node (lf 1080961229026328744) (lf 810743597149618222) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 14698569923) (lf 1080980466318475348) (lf 14698569923) (lf 14698569923)) (node (lf 2007251) (lf 999889286625263628) (lf 2007251) (lf 2007251))) (node (node (lf 5972893719) (lf 8926101558) (lf 1153040264211398712) (lf 5972893719)) (node (lf 12416516248) (lf 1035926878395613236) (lf 12416516248) (lf 12416516248)) (node (lf 119311441764505) (lf 1022435872199081998) (lf 119311441764505) (lf 119311441764505)) (node (lf 14020088513050675347516) (lf 999903580410855438) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 810742502000967812) (lf 17046741118) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 55531042054213) (lf 8855401027962940342330) (lf 55531042054213) (lf 55531042054213)) (node (lf 62129454243913) (lf 972865487086747680) (lf 62129454243913) (lf 62129454243913)) (node (lf 3178789) (lf 7010483406417541988374) (lf 3178789) (lf 3178789)))) (node (node (node (lf 335897) (lf 3490139) (lf 6789149504627947126816) (lf 335897)) (node (lf 34637904994347) (lf 810742496027377708) (lf 34637904994347) (lf 34637904994347)) (node (lf 122609439694991) (lf 113257751363660) (lf 122609439694991) (lf 122609439694991)) (node (lf 17114718415) (lf 1022431477776384068) (lf 17114718415) (lf 17114718415))) (node (node (lf 14026940559) (lf 837764097616855084) (lf 8560118003799113007142) (lf 14026940559)) (node (lf 837768498751226002) (lf 138550143057966) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 14564368581) (lf 1135026961187111002) (lf 14564368581) (lf 14564368581)) (node (lf 8121131093) (lf 999913475881435148) (lf 8121131093) (lf 8121131093))) (node (node (lf 14564139161) (lf 12483338298) (lf 1153035866567475262) (lf 14564139161)) (node (lf 33539064504365) (lf 16912449590) (lf 33539064504365) (lf 33539064504365)) (node (lf 1794261) (lf 1022435872601735188) (lf 1794261) (lf 1794261)) (node (lf 9445881521099734106302) (lf 8559964871516177481748) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 3825541159) (lf 138547525812300) (lf 3825541159) (lf 3825541159)) (node (lf 98531217821735768159698950) (lf 786508) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131957033582792) (lf 124809469263908) (lf 131957033582792) (lf 131957033582792)) (node (lf 3424565) (lf 1153018271696814102) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 548883) (lf 3309885) (lf 1153035863883120662) (lf 548883)) (node (lf 3959791659) (lf 117656804655190) (lf 3959791659) (lf 3959791659)) (node (lf 13490512069) (lf 14227898452) (lf 13490512069) (lf 13490512069)) (node (lf 2056429) (lf 124809469362224) (lf 2056429) (lf 2056429))) (node (node (lf 1006739467) (lf 3309929) (lf 7674737335355692335136) (lf 1006739467)) (node (lf 105015105904783) (lf 11543707692) (lf 105015105904783) (lf 105015105904783)) (node (lf 62128917192777) (lf 1135033558256894028) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507057856689) (lf 140752723837016) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 945853788350218387) (lf 1135001672419213319) (lf 1153024870511509552) (lf 945853788350218387)) (node (lf 9002857885867424759972) (lf 12080218164) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122610110881943) (lf 1022407284762116108) (lf 122610110881943) (lf 122610110881943)) (node (lf 7986798679) (lf 720654007852548110) (lf 7986798679) (lf 7986798679))) (node (node (lf 4228128783) (lf 14227767301) (lf 1153040265822011472) (lf 4228128783)) (node (lf 34638576148527) (lf 139646433263670) (lf 34638576148527) (lf 34638576148527)) (node (lf 811075) (lf 140752723296278) (lf 811075) (lf 811075)) (node (lf 3211529) (lf 7674674278363839266836) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597603) (lf 3391821) (lf 828752495148040218) (lf 1597603)) (node (lf 33538393350181) (lf 6711672837) (lf 33538393350181) (lf 33538393350181)) (node (lf 13893198019) (lf 126458467762266) (lf 13893198019) (lf 13893198019)) (node (lf 8389501029) (lf 1044959920468590648) (lf 8389501029) (lf 8389501029))) (node (node (lf 11610988683) (lf 3424627) (lf 1153012775078117412) (lf 11610988683)) (node (lf 11215841098488869093392) (lf 954857685714108460) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 6107619411) (lf 1135020364117508174) (lf 6107619411) (lf 6107619411)) (node (lf 958547) (lf 8559964867118130970636) (lf 958547) (lf 958547))) (node (node (lf 5838921751) (lf 954862082686615559) (lf 1153024871048380472) (lf 5838921751)) (node (lf 31339772813353) (lf 9298086853637220974644) (lf 31339772813353) (lf 31339772813353)) (node (lf 66526426882133) (lf 1022399588314824718) (lf 66526426882133) (lf 66526426882133)) (node (lf 1040507) (lf 1153009475066789902) (lf 1040507) (lf 1040507))) (node (node (lf 8338730055520019054755) (lf 15436128358) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 139650796044462) (lf 138550948364346) (lf 139650796044462) (lf 139650796044462)) (node (lf 128108608413863) (lf 17181728794) (lf 128108608413863) (lf 128108608413863)) (node (lf 3227925) (lf 140752387735572) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1171591) (lf 3424599) (lf 140750642249754) (lf 1171591)) (node (lf 130304007577741) (lf 8926462052) (lf 130304007577741) (lf 130304007577741)) (node (lf 12322920481182758551622) (lf 131956831289446) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 7449927759) (lf 140750105632828) (lf 7449927759) (lf 7449927759))) (node (node (lf 2214731791) (lf 3441021) (lf 1153029267752779812) (lf 2214731791)) (node (lf 1080961228892078224) (lf 95665565122606) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 48933972369477) (lf 1035944470581657684) (lf 48933972369477) (lf 48933972369477)) (node (lf 2023635) (lf 7969786150348663422988) (lf 2023635) (lf 2023635))) (node (node (lf 3825475609) (lf 117656670355510) (lf 1153025970828460092) (lf 3825475609)) (node (lf 94905178124558541550665770) (lf 963872580610506806) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 977398781112287384) (lf 1022399588717477908) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 1720444884832141422) (lf 7969930266636251168782) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 88859811084653856798556166) (lf 113254932774919) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 97926681115941660810297348) (lf 8855419042361449857082) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 62129454227529) (lf 1044959918857977888) (lf 62129454227529) (lf 62129454227529)) (node (lf 3309861) (lf 999887088273063958) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1187975) (lf 3408225) (lf 1153018272367902752) (lf 1187975)) (node (lf 61026184060967) (lf 810742497369554988) (lf 61026184060967) (lf 61026184060967)) (node (lf 8781650092566125297862) (lf 116554675683404) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129856716849) (lf 140752723673156) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 11879587985) (lf 94566926090284) (lf 7674701309857208188966) (lf 11879587985)) (node (lf 33538930286613) (lf 8486430111093989425198) (lf 33538930286613) (lf 33538930286613)) (node (lf 119311307415701) (lf 8053882976) (lf 119311307415701) (lf 119311307415701)) (node (lf 8389566517) (lf 1153049057351761932) (lf 8389566517) (lf 8389566517))) (node (node (lf 10404369013426299748362) (lf 102263641702458) (lf 140752388079678) (lf 10404369013426299748362)) (node (lf 1423171021246464044) (lf 954876376337989686) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 122610245099727) (lf 140752723279892) (lf 122610245099727) (lf 122610245099727)) (node (lf 141304359002353) (lf 1044916484389945364) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 7046766629) (lf 1080977169192976462) (lf 7046766629) (lf 7046766629)) (node (lf 127008023109831) (lf 983116) (lf 127008023109831) (lf 127008023109831)) (node (lf 1080992019110232232) (lf 1022418281623388198) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3408183) (lf 999900282412793878) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1204357) (lf 3195205) (lf 1044957169407819798) (lf 1204357)) (node (lf 3959775243) (lf 1080981567239487574) (lf 3959775243) (lf 3959775243)) (node (lf 14027399365) (lf 138552693194836) (lf 14027399365) (lf 14027399365)) (node (lf 1958091) (lf 846777891659677752) (lf 1958091) (lf 1958091))) (node (node (lf 1812062219) (lf 3457387) (lf 1153030366995988512) (lf 1812062219)) (node (lf 7010555477762724118670) (lf 963864884029259820) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 132505178595529) (lf 1144052852273938508) (lf 132505178595529) (lf 132505178595529)) (node (lf 141303419314385) (lf 140753059471464) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10182836929063844724740) (lf 11678048302) (lf 1153030368069730352) (lf 10182836929063844724740)) (node (lf 9002857885867424645268) (lf 119858847760436) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 118211661586583) (lf 846753702403866636) (lf 118211661586583) (lf 118211661586583)) (node (lf 17114783959) (lf 936826793187557390) (lf 17114783959) (lf 17114783959))) (node (node (lf 4228046863) (lf 14362001413) (lf 1153049062452035672) (lf 4228046863)) (node (lf 69823216705583) (lf 138546787582006) (lf 69823216705583) (lf 69823216705583)) (node (lf 1859747) (lf 124805710135322) (lf 1859747) (lf 1859747)) (node (lf 3326217) (lf 8560136008302017871892) (lf 3326217) (lf 3326217)))) (node (node (node (lf 172037) (lf 3359055) (lf 140749299908634) (lf 172037)) (node (lf 90673421238059478307651620) (lf 126452763508832) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14698504331) (lf 139652607492186) (lf 14698504331) (lf 14698504331)) (node (lf 8389500973) (lf 855787289937690684) (lf 8389500973) (lf 8389500973))) (node (node (lf 5301739535) (lf 3252619) (lf 999895885305741348) (lf 5301739535)) (node (lf 11216124826914660876304) (lf 963864886311043116) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 6107586579) (lf 963886875201421396) (lf 6107586579) (lf 6107586579)) (node (lf 974931) (lf 6493974566855176880140) (lf 974931) (lf 974931))) (node (node (lf 963853893275631750) (lf 98962757812231) (lf 1153025970560024632) (lf 963853893275631750)) (node (lf 66524279136281) (lf 963869282746941492) (lf 66524279136281) (lf 66524279136281)) (node (lf 53332287332377) (lf 1022408384407977998) (lf 53332287332377) (lf 53332287332377)) (node (lf 2089211) (lf 6789194530728616263694) (lf 2089211) (lf 2089211))) (node (node (lf 88253503491431971867082756) (lf 1089656) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13356277955) (lf 1080966172667117626) (lf 13356277955) (lf 13356277955)) (node (lf 9076870068535266394278) (lf 1022413883174158368) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3162391) (lf 828744798566563862) (lf 3162391) (lf 3162391)))) (node (node (node (lf 57349) (lf 3211609) (lf 1044949469739221018) (lf 57349)) (node (lf 6936768500368374268044) (lf 1135033558995271782) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 122609573945547) (lf 16107110512) (lf 122609573945547) (lf 122609573945547)) (node (lf 7449731119) (lf 936853182742134846) (lf 7449731119) (lf 7449731119))) (node (node (lf 3288473613) (lf 3359103) (lf 1153040262869221412) (lf 3288473613)) (node (lf 3557187619) (lf 116559910174766) (lf 3557187619) (lf 3557187619)) (node (lf 12544308436063486623764) (lf 9298140915524447191126) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2056371) (lf 7674674273965792755724) (lf 2056371) (lf 2056371))) (node (node (lf 10805780631) (lf 9060483126) (lf 999913479102660668) (lf 10805780631)) (node (lf 94905178124557991190806554) (lf 14227767350) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1558312547387064394) (lf 1022408384810631188) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 14093884496544902529086) (lf 1153040261392826382) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 783718705347707014) (lf 9060515916) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 116561454579844) (lf 1080966172667281466) (lf 116561454579844) (lf 116561454579844)) (node (lf 66528037642313) (lf 1022413883442593828) (lf 66528037642313) (lf 66528037642313)) (node (lf 3326247) (lf 6789149499130388987926) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1187973) (lf 3375461) (lf 8560118000500578123808) (lf 1187973)) (node (lf 91277957943850287122137102) (lf 11543167020) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8781650092566125265038) (lf 119853479051340) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13577312605488510992432) (lf 1044959921408114758) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1204243) (lf 963864887183458348) (lf 8560226090190170095654) (lf 1204243)) (node (lf 93091568025198314593337364) (lf 9298140893534214635566) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134704470204565) (lf 1135033558256894052) (lf 134704470204565) (lf 134704470204565)) (node (lf 16980549845) (lf 8559955861018387841038) (lf 16980549845) (lf 16980549845))) (node (node (lf 12684894349) (lf 963872583764852794) (lf 8560226106682844512324) (lf 12684894349)) (node (lf 103916399665325) (lf 116554944118838) (lf 103916399665325) (lf 103916399665325)) (node (lf 1144036915530088654) (lf 1022408384944848918) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 141304291885296) (lf 8560009907512451268628) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 11342766245) (lf 1135020364117164039) (lf 11342766245) (lf 11342766245)) (node (lf 8486466157489704943750) (lf 117661569302606) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 893003) (lf 1022425978204897318) (lf 893003) (lf 893003)) (node (lf 3178809) (lf 8560136009401529499670) (lf 3178809) (lf 3178809)))))) (node (node (node (node (node (lf 155655) (lf 3391803) (lf 1153025968278323222) (lf 155655)) (node (lf 12416524453) (lf 116554944118791) (lf 12416524453) (lf 12416524453)) (node (lf 7047028807) (lf 131955220676686) (lf 7047028807) (lf 7047028807)) (node (lf 909355) (lf 1022418282294476848) (lf 909355) (lf 909355))) (node (node (lf 1384593) (lf 3359079) (lf 7969849211738563002400) (lf 1384593)) (node (lf 105015240155303) (lf 116559775957036) (lf 105015240155303) (lf 105015240155303)) (node (lf 44535523155985) (lf 138546787385420) (lf 44535523155985) (lf 44535523155985)) (node (lf 141303419363561) (lf 140751447810128) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1812127763) (lf 94564711235591) (lf 6936804530807277813808) (lf 1812127763)) (node (lf 103915996995749) (lf 12080037940) (lf 103915996995749) (lf 103915996995749)) (node (lf 65426915254343) (lf 138001326563388) (lf 65426915254343) (lf 65426915254343)) (node (lf 8523817079) (lf 6789077437138304417806) (lf 8523817079) (lf 8523817079))) (node (node (lf 1548429) (lf 102263507681338) (lf 1153035867104346182) (lf 1548429)) (node (lf 16980091067) (lf 117655797940278) (lf 16980091067) (lf 16980091067)) (node (lf 53332287299617) (lf 1022425977131155478) (lf 53332287299617) (lf 53332287299617)) (node (lf 3227907) (lf 8560027921910960783380) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1335431) (lf 3162439) (lf 828750296124751898) (lf 1335431)) (node (lf 11745452195) (lf 119855693725786) (lf 11745452195) (lf 11745452195)) (node (lf 15638143177) (lf 126458199326806) (lf 15638143177) (lf 15638143177)) (node (lf 1663147) (lf 1022425979412856888) (lf 1663147) (lf 1663147))) (node (node (lf 909820592747806859) (lf 3408241) (lf 999917875270189088) (lf 909820592747806859)) (node (lf 8781505959233624260750) (lf 94566053675052) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 131955422773392) (lf 9298140911126400680014) (lf 131955422773392) (lf 131955422773392)) (node (lf 9445818464107210014896) (lf 7674485122781442850828) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 12147925139) (lf 98964972421172) (lf 1044957171152650288) (lf 12147925139)) (node (lf 31339772698647) (lf 12080578612) (lf 31339772698647) (lf 31339772698647)) (node (lf 8191327264458147414166) (lf 1022431474018287628) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 66527500640313) (lf 6493974567954688507918) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1297089471455625232) (lf 14630469639) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 8523341871) (lf 117660227125306) (lf 8523341871) (lf 8523341871)) (node (lf 1892455) (lf 124807723647002) (lf 1892455) (lf 1892455)) (node (lf 3326221) (lf 1153030366190682132) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1351813) (lf 3260753) (lf 140749836845082) (lf 1351813)) (node (lf 97318390292621) (lf 131950455947360) (lf 97318390292621) (lf 97318390292621)) (node (lf 12249124497688531386436) (lf 16912449632) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 138554573168812) (lf 1022431477239513148) (lf 138554573168812) (lf 138554573168812))) (node (node (lf 783705509597364358) (lf 3473785) (lf 7969822192339821985828) (lf 783705509597364358)) (node (lf 132503030833321) (lf 1035922480349102124) (lf 132503030833321) (lf 132503030833321)) (node (lf 14698602707) (lf 1035944469373648980) (lf 14698602707) (lf 14698602707)) (node (lf 111830139851395718072385586) (lf 1153009474932572172) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1677910037) (lf 1089590) (lf 1153035866164822072) (lf 1677910037)) (node (lf 12416614568) (lf 1080962874132430900) (lf 12416614568) (lf 12416614568)) (node (lf 103972048137830297584074776) (lf 1022424877082640398) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 14020088513050675347516) (lf 1153024868229808142) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 6641602578041397330052) (lf 16912449543) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8338874188302428700867) (lf 927843785873408058) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 66527500755045) (lf 1022424878290599968) (lf 66527500755045) (lf 66527500755045)) (node (lf 3211553) (lf 140747554897942) (lf 3211553) (lf 3211553)))) (node (node (node (lf 204817) (lf 3391835) (lf 140753058463770) (lf 204817)) (node (lf 8707709976289488437388) (lf 138547525812344) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 131405666967695) (lf 139654889193596) (lf 131405666967695) (lf 131405666967695)) (node (lf 17114718439) (lf 138003609010238) (lf 17114718439) (lf 17114718439))) (node (node (lf 9731956877) (lf 3506559) (lf 1153018272770555942) (lf 9731956877)) (node (lf 12148170899) (lf 126455514972206) (lf 12148170899) (lf 12148170899)) (node (lf 14295916741) (lf 119853479100506) (lf 14295916741) (lf 14295916741)) (node (lf 2007157) (lf 1153024868095590412) (lf 2007157) (lf 2007157))) (node (node (lf 14563877013) (lf 138547391594550) (lf 140752388063292) (lf 14563877013)) (node (lf 1126003273486450858) (lf 15435874358) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 14967070931) (lf 1022424877485293588) (lf 14967070931) (lf 14967070931)) (node (lf 141304358756543) (lf 5903633724897170210836) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 1384489) (lf 8926462028) (lf 1384489) (lf 1384489)) (node (lf 98531217785703672605851654) (lf 14227767372) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108807751488355205353373736) (lf 1022425978070679588) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3244337) (lf 6789194535126662774806) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 286731) (lf 3522875) (lf 1153030366324899862) (lf 286731)) (node (lf 15637881001) (lf 981902375437156438) (lf 15637881001) (lf 15637881001)) (node (lf 5973352521) (lf 117661971955796) (lf 5973352521) (lf 5973352521)) (node (lf 109412288176133264657432618) (lf 1022425978875985968) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1646761) (lf 3178857) (lf 7674728328156437577760) (lf 1646761)) (node (lf 131404458762415) (lf 11543543852) (lf 131404458762415) (lf 131404458762415)) (node (lf 62128917192781) (lf 8053882956) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507191877809) (lf 124809469689944) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14161191059) (lf 1080958476085460999) (lf 1153022671488221232) (lf 14161191059)) (node (lf 134702591025317) (lf 98964100005940) (lf 134702591025317) (lf 134702591025317)) (node (lf 103367511405016791359471638) (lf 1022399588180606988) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8523800679) (lf 999881590177972238) (lf 8523800679) (lf 8523800679))) (node (node (lf 4228128795) (lf 622599) (lf 1153049061244076102) (lf 4228128795)) (node (lf 16980091053) (lf 126450683117622) (lf 16980091053) (lf 16980091053)) (node (lf 1585320401054597152) (lf 124809469149206) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3514795) (lf 6789194534027151147028) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597579) (lf 3293511) (lf 122056528363546) (lf 1597579)) (node (lf 12550758539) (lf 119855828107354) (lf 12550758539) (lf 12550758539)) (node (lf 6107537483) (lf 139652339056726) (lf 6107537483) (lf 6107537483)) (node (lf 8389533805) (lf 1022435875017654328) (lf 8389533805) (lf 8389533805))) (node (node (lf 9887797105876965343236) (lf 3506545) (lf 140752387833888) (lf 9887797105876965343236)) (node (lf 62125695688721) (lf 927836089292013612) (lf 62125695688721) (lf 62125695688721)) (node (lf 5839167571) (lf 113257751543886) (lf 5839167571) (lf 5839167571)) (node (lf 9445818463007429755056) (lf 8559955859918876213260) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 7822230218758660702340) (lf 98964972601396) (lf 7969840217733447778360) (lf 7822230218758660702340)) (node (lf 93696104703966975552176150) (lf 98964100186164) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9076798001593970114710) (lf 1044959917515800588) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 113643491687329514818043960) (lf 7969714093854136991758) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 12013838499) (lf 1089636) (lf 12013838499) (lf 12013838499)) (node (lf 17047216314) (lf 126456320278586) (lf 17047216314) (lf 17047216314)) (node (lf 108203214782563297027211302) (lf 15235530778) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3522835) (lf 999917874464882708) (lf 3522835) (lf 3522835)))) (node (node (node (lf 188423) (lf 3490133) (lf 122058541875226) (lf 188423)) (node (lf 130304007577765) (lf 126452897726564) (lf 130304007577765) (lf 130304007577765)) (node (lf 12249124497688531337228) (lf 983140) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 7584211023) (lf 124809469460540) (lf 7584211023) (lf 7584211023))) (node (node (lf 927837190347636870) (lf 3375485) (lf 7969840206738331500580) (lf 927837190347636870)) (node (lf 8855234388183685070992) (lf 11677384750) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14698569875) (lf 116556286427220) (lf 14698569875) (lf 14698569875)) (node (lf 2007219) (lf 1153011673955860492) (lf 2007219) (lf 2007219))) (node (node (lf 2214797333) (lf 9060319286) (lf 1044957171689521208) (lf 2214797333)) (node (lf 101716906541208) (lf 1080962874669400116) (lf 101716906541208) (lf 101716906541208)) (node (lf 119311374647496) (lf 1044959917650018318) (lf 119311374647496) (lf 119311374647496)) (node (lf 17249050813) (lf 1153025967741452302) (lf 17249050813) (lf 17249050813))) (node (node (lf 1368103) (lf 17046683655) (lf 1368103) (lf 1368103)) (node (lf 55531042086981) (lf 963872582892437562) (lf 55531042086981) (lf 55531042086981)) (node (lf 62129454243881) (lf 1022435873407041568) (lf 62129454243881) (lf 62129454243881)) (node (lf 3195173) (lf 7305631311597431685142) (lf 3195173) (lf 3195173)))) (node (node (node (lf 598041) (lf 3539291) (lf 1153012774809681952) (lf 598041)) (node (lf 26941189349391) (lf 7600869300864496861228) (lf 26941189349391) (lf 26941189349391)) (node (lf 122609439662223) (lf 1135020364117164108) (lf 122609439662223) (lf 122609439662223)) (node (lf 17114718383) (lf 1022435875822960708) (lf 17114718383) (lf 17114718383))) (node (node (lf 10805715085) (lf 837764092583575559) (lf 1153022670817132582) (lf 10805715085)) (node (lf 1482805) (lf 139649654702126) (lf 1482805) (lf 1482805)) (node (lf 16443449557) (lf 9298194960918998990938) (lf 16443449557) (lf 16443449557)) (node (lf 8121131061) (lf 1153035863212032012) (lf 8121131061) (lf 8121131061))) (node (node (lf 6107127827) (lf 12482723847) (lf 999917877283455038) (lf 6107127827)) (node (lf 68723570860085) (lf 17046683702) (lf 68723570860085) (lf 68723570860085)) (node (lf 2072795) (lf 124809469132820) (lf 2072795) (lf 2072795)) (node (lf 9445881521099733975230) (lf 1153003977911222292) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 7046766631) (lf 963883578881130574) (lf 7046766631) (lf 7046766631)) (node (lf 127008023060679) (lf 819276) (lf 127008023060679) (lf 127008023060679)) (node (lf 131957033582760) (lf 1044959919126413348) (lf 131957033582760) (lf 131957033582760)) (node (lf 3473717) (lf 7010591492808599076886) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 548899) (lf 3350935) (lf 999917874599100438) (lf 548899)) (node (lf 3154468899) (lf 117654455762951) (lf 3154468899) (lf 3154468899)) (node (lf 14027399367) (lf 126458065109076) (lf 14027399367) (lf 14027399367)) (node (lf 1941707) (lf 1044959919931719728) (lf 1941707) (lf 1941707))) (node (node (lf 1812045835) (lf 3342697) (lf 7969885240535582031904) (lf 1812045835)) (node (lf 105015105872015) (lf 138550008840236) (lf 105015105872015) (lf 105015105872015)) (node (lf 62128917192721) (lf 131949449314380) (lf 62128917192721) (lf 62128917192721)) (node (lf 141303419347153) (lf 127558584352872) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1220629) (lf 1144008871808172039) (lf 7969849220534656024624) (lf 1220629)) (node (lf 9002857885867424759956) (lf 113261777895476) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311441649815) (lf 1022408384273760268) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986798647) (lf 792711602964217870) (lf 7986798647) (lf 7986798647))) (node (node (lf 1812127759) (lf 14228168788) (lf 140752388227152) (lf 1812127759)) (node (lf 4228341815) (lf 126451891093558) (lf 4228341815) (lf 4228341815)) (node (lf 811043) (lf 140754333909014) (lf 811043) (lf 811043)) (node (lf 3227913) (lf 8560117993903508357140) (lf 3227913) (lf 3227913)))) (node (node (node (lf 7158066364012550996100) (lf 3440973) (lf 1044926379994693658) (lf 7158066364012550996100)) (node (lf 26941055082509) (lf 6711672839) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698537163) (lf 131956025983066) (lf 14698537163) (lf 14698537163)) (node (lf 7315693645) (lf 1130531062167699512) (lf 7315693645) (lf 7315693645))) (node (node (lf 11611021453) (lf 3473779) (lf 6789194542823244169252) (lf 11611021453)) (node (lf 91882494582086001678942224) (lf 8486457131592242069548) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 5839151171) (lf 1144027563506466894) (lf 5839151171) (lf 5839151171)) (node (lf 958515) (lf 1153003977374351372) (lf 958515) (lf 958515))) (node (node (lf 84023517546404981246148614) (lf 981883683739484212) (lf 7674701319752812838968) (lf 84023517546404981246148614)) (node (lf 31339772813337) (lf 954862083492184116) (lf 31339772813337) (lf 31339772813337)) (node (lf 66526963769431) (lf 124804099424270) (lf 66526963769431) (lf 66526963769431)) (node (lf 1007707) (lf 6789140487533087719438) (lf 1007707) (lf 1007707))) (node (node (lf 1351717) (lf 15436144742) (lf 1351717) (lf 1351717)) (node (lf 1597507) (lf 139650460008506) (lf 1597507) (lf 1597507)) (node (lf 131407143297191) (lf 17181925402) (lf 131407143297191) (lf 131407143297191)) (node (lf 3277077) (lf 1153049057888632852) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1237127) (lf 3473751) (lf 140750776483866) (lf 1237127)) (node (lf 103915460010125) (lf 8053882887) (lf 103915460010125) (lf 103915460010125)) (node (lf 12322785372643846045710) (lf 15436021862) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 7449927727) (lf 140752723607612) (lf 7449927727) (lf 7449927727))) (node (node (lf 3288473615) (lf 3473789) (lf 1153030367264423972) (lf 3288473615)) (node (lf 1466419) (lf 102266258800686) (lf 1466419) (lf 1466419)) (node (lf 48933972369429) (lf 1080980466855444564) (lf 48933972369429) (lf 48933972369429)) (node (lf 2023603) (lf 999895883695128588) (lf 2023603) (lf 2023603))) (node (node (lf 5972959257) (lf 119855693643830) (lf 999906882032795708) (lf 5972959257)) (node (lf 94905178124558541550665754) (lf 981886979388424246) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 119311374549144) (lf 124804502077460) (lf 119311374549144) (lf 119311374549144)) (node (lf 14093884496544902529086) (lf 999913476015652878) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 88859811120682653817520134) (lf 117656804573260) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 97926681115943860034904068) (lf 981886981401952314) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 62129454227497) (lf 140752723378208) (lf 62129454227497) (lf 62129454227497)) (node (lf 3162407) (lf 1153009475603660822) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1253511) (lf 3440993) (lf 7010591498306157215776) (lf 1253511)) (node (lf 34637904994319) (lf 810742497637990444) (lf 34637904994319) (lf 34637904994319)) (node (lf 8191291231262545068174) (lf 1080981565829988428) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129722695729) (lf 1022431477910601798) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 14027071633) (lf 94563100622855) (lf 999903582021468198) (lf 14027071633)) (node (lf 31339638464533) (lf 8855364992568851546158) (lf 31339638464533) (lf 31339638464533)) (node (lf 134704738771093) (lf 138546787418208) (lf 134704738771093) (lf 134704738771093)) (node (lf 7852564565) (lf 5534689832924518449166) (lf 7852564565) (lf 7852564565))) (node (node (lf 10805747853) (lf 927843786745823290) (lf 1153049060707205182) (lf 10805747853)) (node (lf 1423205656064114740) (lf 963883575726948406) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 140202699612375) (lf 124804636295190) (lf 140202699612375) (lf 140202699612375)) (node (lf 141304291885296) (lf 140747420680212) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 3825606697) (lf 1080977169327194190) (lf 3825606697) (lf 3825606697)) (node (lf 7896134315035445444742) (lf 16912449612) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 131957033337000) (lf 846767996055027750) (lf 131957033337000) (lf 131957033337000)) (node (lf 3424567) (lf 8560117995003019984918) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1335429) (lf 3227973) (lf 140752387751958) (lf 1335429)) (node (lf 11745468587) (lf 117656804851798) (lf 11745468587) (lf 11745468587)) (node (lf 14564270277) (lf 139652204838996) (lf 14564270277) (lf 14564270277)) (node (lf 1958059) (lf 1022420481854636088) (lf 1958059) (lf 1958059))) (node (node (lf 9597722763) (lf 3506539) (lf 7969930276531855818784) (lf 9597722763)) (node (lf 8781505959783715651750) (lf 981879282807177260) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 132505178595473) (lf 8043735292514105196622) (lf 132505178595473) (lf 132505178595473)) (node (lf 141303419314353) (lf 140754334580840) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10182981044251920580612) (lf 95666437718062) (lf 999913478297354288) (lf 10182981044251920580612)) (node (lf 34638441930803) (lf 12080382004) (lf 34638441930803) (lf 34638441930803)) (node (lf 122609976533143) (lf 1022420478901846028) (lf 122609976533143) (lf 122609976533143)) (node (lf 16577781975) (lf 972855590743392270) (lf 16577781975) (lf 16577781975))) (node (node (lf 1288063580436086798) (lf 14362386518) (lf 140753059430504) (lf 1288063580436086798)) (node (lf 8523341883) (lf 1144052852273938486) (lf 8523341883) (lf 8523341883)) (node (lf 57731139018789) (lf 124806381305882) (lf 57731139018789) (lf 57731139018789)) (node (lf 3195149) (lf 1153024868632461332) (lf 3195149) (lf 3195149)))) (node (node (node (lf 303109) (lf 3408207) (lf 855785088431357978) (lf 303109)) (node (lf 90673421238059478307651596) (lf 126450683084807) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 981897982089117834) (lf 819296) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7315497005) (lf 882808887701962812) (lf 7315497005) (lf 7315497005))) (node (node (lf 5301985295) (lf 3375481) (lf 8560081973902582349860) (lf 5301985295)) (node (lf 97318524526761) (lf 9298122878036193493036) (lf 97318524526761) (lf 97318524526761)) (node (lf 14430150867) (lf 8486466160781729382484) (lf 14430150867) (lf 14430150867)) (node (lf 974899) (lf 6789122472035066576908) (lf 974899) (lf 974899))) (node (node (lf 963853893275631750) (lf 1035926877187244039) (lf 999906881764360248) (lf 963853893275631750)) (node (lf 66524279119913) (lf 981883681256456244) (lf 66524279119913) (lf 66524279119913)) (node (lf 66526963769417) (lf 1022413881966198798) (lf 66526963769417) (lf 66526963769417)) (node (lf 2056411) (lf 1153018271159943182) (lf 2056411) (lf 2056411))) (node (node (lf 88255274378863047984037892) (lf 983047) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13624713411) (lf 1135009369000869946) (lf 13624713411) (lf 13624713411)) (node (lf 9076843046387410583718) (lf 1022418281220735008) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3277079) (lf 855766396733440022) (lf 3277079) (lf 3277079)))) (node (node (node (lf 139271) (lf 3227993) (lf 140751447654426) (lf 139271)) (node (lf 8707709976289488486564) (lf 1135039056419192944) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912858300559) (lf 138554572243056) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175194343) (lf 1022431477373730878) (lf 16175194343) (lf 16175194343))) (node (node (lf 5435957261) (lf 3383707) (lf 140752387866660) (lf 5435957261)) (node (lf 3557187603) (lf 117659421818926) (lf 3557187603) (lf 3557187603)) (node (lf 12544308434414017740820) (lf 117654455844950) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1859795) (lf 999900281741705228) (lf 1859795) (lf 1859795))) (node (node (lf 12416393367) (lf 8926298166) (lf 8560226102284798001212) (lf 12416393367)) (node (lf 105016045559987) (lf 14362001462) (lf 105016045559987) (lf 105016045559987)) (node (lf 1558312547387064346) (lf 1022413882368851988) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 141304358953199) (lf 1044957168870948878) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 8486285992611741450374) (lf 126452897726540) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 116561655931012) (lf 1135009369001033786) (lf 116561655931012) (lf 116561655931012)) (node (lf 66528037642281) (lf 1022418281489170468) (lf 66528037642281) (lf 66528037642281)) (node (lf 3440941) (lf 7305658333195195957270) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1253509) (lf 3391845) (lf 1153022670414479392) (lf 1253509)) (node (lf 91277957943849737030778894) (lf 102266124582956) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8781650092016033906830) (lf 1035947767908483148) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 111225344864161882050265136) (lf 140752723689542) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 1543675923) (lf 981879285692973100) (lf 1153035864956862502) (lf 1543675923)) (node (lf 93091568025196665124454420) (lf 1135002771931267118) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9002984002601856041108) (lf 138546787582052) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16980549813) (lf 1153002877996924942) (lf 16980549813) (lf 16980549813))) (node (node (lf 1319053) (lf 981886982274367546) (lf 1153035866970128452) (lf 1319053)) (node (lf 12685107381) (lf 1035944469373550646) (lf 12685107381) (lf 12685107381)) (node (lf 122610177982670) (lf 1022413882503069718) (lf 122610177982670) (lf 122610177982670)) (node (lf 17249059056) (lf 1153009475469443092) (lf 17249059056) (lf 17249059056))) (node (node (lf 11879653543) (lf 963886877550231636) (lf 11879653543) (lf 11879653543)) (node (lf 1646665) (lf 119860592590926) (lf 1646665) (lf 1646665)) (node (lf 892971) (lf 1022431475763118118) (lf 892971) (lf 892971)) (node (lf 3227961) (lf 1153024868766679062) (lf 3227961) (lf 3227961)))))))
set_option maxRecDepth 524288 in
private def p37516 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x378a970c1e91c054afe95f8072a5bf0a141468368a5bb01cc95f80b2a5a7088c96950e980fa020416550b3808e012485990ed0b3e43a296dc65f0b794b6627f85310b114b5e2b68a3090cb219446f88730b114b5690d8446a5a70e0c13252d1915a220a967c3a516a11e5e45e879700e54b3624d92a7a54e01ca955c073255606f2965c881118a2352964c28703bd1ef646587bca56705a495948b391a622cc36352c7a58e29fc1b78a6aa58f0dc41b98b10a58b13643ccc79900e54b0e42e87b3919a1eca960c073015a4afe3cf879490bf217c45e92bd8f92069a95dc16102751fde46287f6a5731be445ac8c5116a1b1a95bc8bd10bd1ea646587a8a5634ac45da479f919a1e7a95ac16b256703d404852b187322db2957c0f7012136de05b8262945336dc0c58d96944f28a45138090a55b01cc0df92ab8f9e1e52954c8070fe90f7e02483de8f331e6408f88a30f6d482e039920b10c14a9e3cb88bd10891f4645e87d0a54b05b404852a38586199415152a1a34e1bcc2fe87448acb0d644078564a53f03dc0d4808d095146de1c191b6a48f1cf43379246a53b1cdc17081732392157c407c80f103221ba94dc73d0e36199c3b652998e720e6443c51d7a3ae219293fc71924fd49ce07a81a8a45749cc3b64855918a215244cc60f0cf648ac44c484390f6210a94bc819101d4a563fc888d915a223290fc7390732487a46ec73905c20e5c1aa475791ba201439a87570d7e0d52949c8750b154a468ed88cea51f12d42ae528d8e7205cc2b0528b81f212ac944c08f05a94a1e3a087510d9e0d8241ac835250b234c43a52358e820ea43378629087a10ec91a8368907b237c41e52838e1e194c3aa528181d6032291ac2e9246949fe09a8330a4fb17bc93dc20b069d49e62108090a4ef482c03947ff917a1ffa44dc89b11a620fa401c871100549d625a850ca4e71b5c1b052718c9a1d5244ec89d0c1d49be330876aa4db199414f526b826a407a934c71d0ed548ee3a086e305d20bac91d856a8f1b1e344685267890a1a02913c737085e18ec9135265845218a2931c8df10c91d6e39a875aa4c31d041178366a4bf21d42c6525d8c82198c352525b8cb21d6a92cc66323f521e638987588f1f1e3c43c520d80e648341a252578c9a1d722a9c5330a19153e2a7808d0aa514b626184c5006d0b4610682ca859b0b4404382cc8a4f14b436a8526a4ab196c39a871307461d5a929c6630c51494621c8435006d493e39a87452446493639a870f0ca61d5a2d7c5930b5d492e2cc866907ea1c7c2e052498eea1db2923c3a90ed949162cc859d03bd46b68d687548f231e4444c860ea487183c46788df11314906321909104be0b0c0ef486d8f1e21b28e5c63b094f1cd42538745119e1e4443288dd2395129e21886590e6a1ac435a8755094e157291fc8d310cd48f621e923b887600da91cc755094f129c4335237870a191412f523585d600da445c88b11c548ce2cd859d006d48c63888754907322b441c522f91a2234c453522da34a2292915c8df114948a62178735244f23843c6886711ba1e4446787450d6a1572912c7350ead488e90a88dc9117231444543498692183a910c0f105a5487e170835484df17fc306868104de11623aac7350ea948762ae844b2437219446f8832a43305b41a7521790ca485646f88ce8fc722b43f152138fc622b4472413d819e0334015808502794846085812ea41f01640ee866b23c94836400920b91461e62904c3bd07f10a2e02c85b10516077a18ec04703fa06b40e5431386261b3c18e520780b207fc14381dc821f1ecc46687c6821b043c08686e4a40b0b8c1b050978dae1b8c2925095a12a425c201909ea407480c8548411213d480e209840f21454256202840f212948060228165012147fe2da841b23e947f62cc85b70c51426e0d681c8a12307fc0fe825ea11f423c848840921454236846909b08024242846c407081a4232234c46907820fda847c411081a423a8fdc741044618a28fac05923e947e602c8201012147de1d5866f075d47d60f0803507f547ce20b8461095147c602d841b012147be85891ed8cf24292128c25105a947ae2cc873d0e361b928f4c4250d3a17d23e7c8cd0f9d47960fe91e4a3cf05a40d451e580b206b40f048279196209a3a6c791119e1d328f1c733100a20343c8878f119e21b42af85610d6a17f43a6475d8e6a1c4c1d2875ca3c3109404851dfa3be1d344678791100a22c41aa860b0d8d477e2fd85ff0d8e0d548eec8b5118a20228edc8df100947668e38588a3af237c43944a78f1a2382250c4a10112129a8eac483085a112a266c4cd0ad5474e241858ca37b164437c863923794746171831aa39f02a40db8264a39b14cc2c451cb8e6a196421887550d7a15728e4c17306b9471e8d28872a38b1cfc2638575086e15aa8e1c6f50c7a0dcc3a351c191c2201e4698806a37f0b6c1aa51bd837616928ddc4830b1146e639a886510ce1e443c688cf11c21d142fc8754a36f088c1b251b382e608648d9855ea36b0ce439651b38d8a0d728d8c53b0e5946be39a865b04261d5c8d6c60f11c20d26469889a868f0d240458346a3571ba431d8746a3530ba40f051a78e6e12c42ae51a591be2372266c4cd099e00da8d1c3c107f9468621683e308a917be042808b05a917b62f6808f0bdd) (ReplayFast.packedGroup 6 0x1d1a9adc63d0e8d4d6691f878d11894d5e1e78533095e1bdc26d5355870e0eaa9a9c1370f7a1e229a8c66f24d14d3e3378770a69b16849a5c4db110b213c44253498c761d129a3d28d242e1d2245bc483116d4d1637493438c764cc49a0d2170e894cfe07680cca67b2014435533b8cda49a299cc53b0b114cde0c6858ca66b144c2ab53338f1e1622998c4b5265f10bc2ae532d91ae201497e532b88621572994c4db264f212c434530b8dda14ec39452df885e158296ec7950fd60af2927c63b249d4b362938525099604ea964c3cf0b414ace29b8728a54308641ae529d841a17d2947c66d0ed5492607580cca483084c44e44778c3a11da8c5d1010b52462a91ad1510e4e466a915c3bd07f548a63c18788a43b14d439451df885e469a8e4c053259946fe01d92dca36708a491a45658e721592137c65d04dd468639b921c91bf0e6c8d948d38e66477a466c055264d232e1cb929c918b1ccc95048c380b24902266c73f09991d761d0875c917b1cf491548bb8c5e48a245cc739239122de32a91a09163164c98548ad8e824b7a455c739237d228e02c92c89143082c95948418e6a2102449c737251d04f602b813c910f1cf492448798e6a21e2128c0f104a10d6639c83588b4316442d0411d807a04722d5c5930b5506fe01f81be838300fc0e041bd807e06f21e9c04107a50f4602083d087ab01041ea40b1807602c2056c03b015902be01d80ae816700ec0594137809e04da090c03d0241030602680c083ab01440ea41d780a2075a0e9c05103a5049601e812487af01041eb4123807a048a08fc03d023d0f9e02983e687d3014c1f443e580a60f921f6c05307d90fae02983ea8eb31cd43ac45ad8b2616b243fc8d310fd1e7646f879c90f7237c443485191be21423f9c8df0fe51f1646f87c48033228c00c4821914620823e9c8a30fa51e8e45187a2908f228c44947e991461fa23d6c8a30f5920b645188469057228c4164787917a1e1a40fc8bd103d1ed645e87b4903322f44154109903204223fdc8190ff51fc640c87f090b321ec42c484f90f6213a41dc87b10752276456889c912f22b44554881918a230a3f6c8c50fd9212e462884a904b23144404817902e209244ac817112d218e40b88629063205c418487190e2225240ac87110291fae43887ea8fb721c43ed47d590e21f523c2c8cd0f092076466881c8f07232c3c147d791961f5a363c8bb0d8d227e45c86c68f5f22dc363479d91621b1a307c8a10c1d1e6e44f860e82131ebc08440738f3a01ca3cac79b00e51e4e3ca80728f131e4c03940198f1200623c5c78b00311e1e3c380188f0b1e1400c4867873e05cc1ab86c50e6a0d6430686bf0c0e489447088d310ce158a92dc73524b50d5639c835486bb1ce41ae43578e720d5a1adc73906b51d1639987448e971ccc3a551ab8e6646aa2b0c7370ac1157639b855c8abf1cdc2af45638e6e158a2d1c5910b4516962c885a4a60f016c983530580aa4c1295dc05725754a0602a9280a5b7166496d51b78e8246da951c21f254549be39e926ea4d31cf4934428b83fe0a2a907c1fd241d48460229210a413016c9045237844648da902c741240911a602d8468a13707f484d51ff840647fa8f4c20f23d1077602c81dc83bf01640ef41e180b207820f2c05903c90fee02d83fa87fb016c1fe43f980b60fe21fbc05b07ed468e02d91a28edf1cf43b7476d8e7a1db23b8c73d0ee11dae39e876a8ee71cf43b941e380b2078a0e4c047039146a602c91a886d31d041b4456b8e7e15aa0dac59d03690f1e2cd83c68197015406540cf80aa033a2e0c5990b8104fe02b813e8287015c0a1414180ae0502066c0550199031e02a80c68193015406440b9808602e2097c045025d04ee02b813a8b7f16642df45bd8b3216f22ddc5990b75071e02381c68397011c0e541cd808e07321ecc04907b10f7602483dc87b701241ed43618e820d821b1c74106c50d963a0836486cf1d041b351c38e66470a3a8c73b0ea14c2602a9308a4271ccc90952f9808e4be2974c64325d1491602c92449137226c3074ecf847208d476747838f060062966c40325994c9e06380a3264b0294314532380e604743d98794a6431c9c8ca5039a07241bc0c68f3aa1ff441433c90fea63f3d8c0c69066a63b14dc80d531b98be2bb41558a96a6330fec2cd83c30dc94c5e3728115261d4c56311822f045a1b94989c4c9099600da988d08322c2161c8b2530f8c4618840539232a61b00cc015843ea617194c2d6530981da117c982530787820fe2982c0a501914c0e02a80590541484e39b873917b11d7632d80bf0eba484c13f53018c7206ec11e52ff8b3a188c0e58260a5fb10b42418458a1f743ec8c252fb897e13fa97cc079004e072a3a6c7330e994bde2c986570e2e4bda97ac6f104324a161ce92f491a34a1446852f783a216b297ac65b0eaf1ccc3ab52f38de218d43a3c7330e8d4bc611182608fdf1fbc3f0c8ad0fc14bbe8688f9f05ee44d2976c431234d1d263998748a37f08648df5215848a18a28bcc65f0d4d210625a855e8eaf1d1c90a8756900b22b4420474d8e9a201287dd0fb0b5245e2975c73904320e541aa52d38086011c969488385f6220c45687eea5d3010c02382c3043e09823efc881118a1f7a973c61f0d554b963f1880aa3bb477436352e38376)) (q (ReplayFast.packedGroup 6 0xd9c9f1836285bb088c16e94aca993088c1b242dd8d9e0d9a0dcc2dd03720bfaa5ec4af09b951860ae81409e5703a40664c6b832e3caa42bc85718d64b662b78c3690af53142bb85790ada215c3b38c5f288a46dc96c88d90f1e310c6148c0718322fcc9c2c4832399215ea62856d0af252f462f8c1917e6215c42986f30c7620143c6938528c1531e1149462a98b31ac61b54678752519aa61c6e90e914b6659d92d8a97b31ac5b494c3186e15b4a5e54c38aee30daa30d40d28c15306257944ea97f1bcc9ad54bd98863064a108c28a9770d8c1b286d70c3e1db2a5cc63728dd52de3d187b6a96b021416954b3885e1132a57d277295d52c63838758a81b0ea4a0654af90c21512a56c645070a1d42a55c63b0e9552a635e86050ab9529e16c832ca94b08a41b454a384460e0c1b054a191ce23643ad87590bf21ac43a2549f826a0cb25decbc509062ef2a4ec39f176131aea4e949f10da239c635949318c1527ea4091df17e5527662f8c6b18c22fcc9139492a9371c1ca2d54998e021b92a4bc71316d15256437886d252e239ca425493a9162da2a48c6690e3e0fd42dd548f884e17daa46c1bb0df2168aa45c3a510f1522616c88b4a90f0e9c3ac5485873e1d6c3ac86070d7e0d72a07c3a7281d51961b788aaa81f196c3ad52d9a8921d1263bc6f30e9131ae63b8bb102e631aca0792d8a8831bfc3a852d998ee2ec40b98c6b16d2317c63b8bb1072e0b840b9941506de2c94435886f24c620e494b8873117217fc30692d90af6519296ccc070ab615fc6219441097e1c040968bf30906111c1e492d8a883156c2b94c7798ee5104a428c070af630a49988bf2a90b4bb4a40544198ee503e5b4926310e6310c62e9485180e15ec614944117e531de3a98c7718bd22f6a0788bd0ea15216a4093392907120c5f954818ae23062a3fc39b043222e2a3ec21f04c551ee10f82a2a8f3087c314547782e60d6aa3ac1bb05f5512631d9448a8e712c42af54718cde0ea43b9546f879e169263bcc7718c151b61bf93e585c64f94a22546386fe481263bc78128c531ae63b85610af631aaa22c37f28894c5617193152409500e0969402a8d710c432e845aa8c72da462194630af61c74603924708622fcca30883f247e1e342ae94698d6a4d22a33c229248e1b5c1b454659886518e6148bf328823172a30cc43180e2fcca128ae8a8bf10bc946545da4a218a2a2dc74524461d62a2cd31506cd4f2633493c8a8af18242ae5455813e00daa29c63d0e892cee37a86f31675514631d8746a89f04d4a26c5350a19512e2fd8746a89318f455254478e3e16f294ad295065551161718362a483197492054438e0204b427f54418e1a04d425a8537287750ec998543f845e0d92a1ec18b065931de2b0855f085e12d463b543ba6d21432635c431085e31aaa1cc39705c250de0b9835d0c1a4a32a1ac21506e22372a19c8810e5950c60c5818f200550be40887b5023950b63ce88cea8571e5c3d55429811e022c2ac5427877a13fa9b7c70d26dd509605f865d25f9508e9c5850ca84304d438c8553895e154aa0fc6e92691507609a9274a837189c1315419826a1c6493a541785c20d5aa0ad1e306ad504e0b08140a82308040f148bd8c22186445e540f8d921b3c3b6861f06c1503633782291179502e0b58559281302240d454078c021d52a02d2170ac1500e3808316a80305a41a653ff90da23649a453fd8f1e23229fdc08509554fe61718316a6eb0e0c9ba53f782ba04ea9f4c65924b6120c9f492fca7eb1ecc3c953f3810a15629f8c6f32692485c8ef53ef842a0b6c1ad53ed895e136a9f5c22306c14fa60ca858ca7cf0b8c37253e586ce4f8e11483b2a7c3212c44088b509ba0bc439653df882207ec953d2a709314f7643688e70eb14f6e38386e927814f6647093d78f1a1d129eac6350de21d129e9c0a3019d4f461119204a79f08b49e6c22f0a594f2e0e1825ea76b12c49da53c987ea11d29e3c56d0a9d4f169dd858aa7871c6c333876aa78346e42ae85fd0c0a1d149dfd2230ea94ef637d88b4a76b1bcc9ac91b90aba23849da53bb90ea21cc3c691a527731d142fc8754a76f46942ae93b58c0a1d52426c3cf0c6e1bdc25784db109a212496888510b42142c9d9c5c307c216ea9d8d2230e8d4ebe33585baa75b213c46c53a985b60dbc9d453ab877a0fda999d34909064ccc46c53a98e8e4a441ab53a78c6e14cc37b84af079e136c223883910994e2e42c889ea6d71ba4385936b0a6a469c1f08869271616ea9d2c6670e36106421385baa747199c38d85c10b764e8610185f6a73f062c803539d827614aa9cdd0a5213a114c79a53999e8a3d8c3938f5ca72f080c0ee5395a47e15729c9c6f326914e461e8881700e54e3e4668478a71b21ec45f538b91024e262e18728a70f1e34429538586d61d1a9c1c86d113d4ca61e79328a703042c09d537f8f1a23029bec15f02754dee0b68556a6f305b42ac53778dd6171c395537584460d9a9b9c20f0be94a4e9ac9292a6e30dfc1b3536f8dd214ec9ac88c10e594db63ca87db03a54dae25a8535234e142c9b4c85510d14d9e3f58794a2e308a41b050a9a6ba158280cd0a92032064c8b85365a16242ac393907ea6c71e543f582baa6c3171c964c63725914ca699491dea6bf238491f91dea46b48d48cf535da42e) (q (ReplayFast.packedGroup 6 0x281c6a98d510d9e555c18e8f451e7213f47ae84e509ee3d44afc8efea7033d8c7a895ef1e7147d60288f3b00a63d4c6a98d512702078401881b32bea14748fa813eabeb014c7a980511e764e040f080312a3e3d748f28f392be6281caab8f4509fa3d8c20d85f289fb57bc3938f51128213f417b8efea703014479d91e51e72014c7a9808f01164e047ae851707f600cc09f538180a23cec1008f4504063d8c04595f30e4e250417b93811dfd57ceafa80511e76014c7a989bf2be6057c0b091f51e8a3d742da87271ec557ceaf98a070e02014479d80531ea6354c6a895f6abe757cc0298f53083210540468a070e0213fcafdc4bf098a04faaf9c12d140d57be393859f14ad281e0298f532be6281a505c82110c1281e0288f3b00a63d4c8ff8f632bf63d74503808d011e105409f8f5102163bfc26c8a0b0e4e0d347a24a07abf63d740298f5300a23cec8ff8f63028657bc019810b1dfe57fc1ed8f5109b2282c50387270b3e3d141878f38abff014479d95571e8a1c9c50584d92bfb0f6c7a855fb80a63d4c0b084190aa957e617b859f127957be0288f3b00a63d4c6a98d512bde058428b84192bef04fc01981130b720fea291c1130275147628e85230dc957beaf795f580a63d4caf9c51f1ec157be0288f3b00a63d4caf785b91aa2354caf8c113028557be7ae80511e76014c7a9922b1ea247948ff8f391ec6167c5038a170a6a295a8fac08d011647d2af6c20103c157ae085815b027d48460ad9210abd306b40e355e783fe08342df4acd8dea1bc456655e585d208b41b053978b824e5c2dd55838dd6560a91dc6e3247508be313822d045e1332a19d43311c5578e1078169069d57863899224aaf355e445f559d8eea5672949c53b2525510632083812881526625f9498abbf22fc39655dd8e2212d49e055dba7621d52357c4b52ba91ab635786110d59576619c914cabaf057409f55d58e8a485c99555d3a3ae4ce2ae8c70b0a6e573e3a2937f0e514cde24484310c9e18bc3a288d7119e236440292630f1e116499b8560ab9b0fd4a4895bf0a5e170495d82032b9700c40ee55c98aee1dcaae3c8a90cf557160af814090f721ec46755c391ae225c33d523b8ad610f491d55c1898e1492adfc3f50e3e1492adec78d0e8d4af63cb92bcab7710b422a55b98ba61ca2adbc8e311021ca2adad29711d24892ad9c7750ea156c6ac085a2ab5b081416542b7815a56b415b55af81ba0ad405695ad8f3e1f92ad5d5810e5156a6394938d0b55569e173810d06355696912860706a9135e3f68881116a0bf426b872cab471cac454c8811151568638f85baab3f111c24086a4ab3b1984934559b8e4e136a3d7c89d0f5d5666a6b9224ab2f4b44435559588420f7aac9c2d90f39564621083d8ab1f21b446c874aab1b1934318848f0cf5562e10a8354ab13083c1a655878c9a1c1c2e9957524494f363719565279a0d9a43fc87f114d56162e985a32b021caaac1c5d30b41560643f88c0aaff03dc0d4557d8c9a22ec3aa557b85ce049c18b5579a34a1d52abbc6f506de1d1a916d22d0ea94c563a09314aaeb48b433d55738de61d12ab8c4a1095603b423f556f85ee06f2ab6c13f0227044c08886e4aad7089c0ed866b053d547e0b0951eaad3136407f8120aacf00541e9556585d208b41b35563823a55861a0955f90061ee2aaec4010772047ca9e83d0aab716a40ea555981b600ec0a781250f6e1e8c93b8005015d555e0af820106951f762d481d507d620c43ee55558076037c3c4555381b600ec02780ff0f311a2634986890c515546038806d00d2217c2a1554f89b20ee41e8447d822e0bdc26c84ff06322ce223bc47708f95536029804f2019552e3338772aa931e543f582b6aa57161c8cd47cdaa561f323d3c3d1102e1e9aaa3c5f52a8b022c2ab5543811e5362aa0c0f9095546760428556a317462c8ce54b5811652d2a9fd53d023d2af655e853b0a6e2aca55ecabb0a662af2a9ec8170f7554ee0b58556aa7319e48cf5537880e1e5aa9ac08f05a554ce30b862704bd54c60ad9380aa5f07cc01f804f029649daa96c20f291d139627284f30dc954ae3eb81d4a9e7039ca79552981fe047aa93c5f30e3e155a0d7c1af039554960fe81dcaa4701bc0358071037a1f543dc87a52a43047400680acaa3301bc035800f00265462a8fc517027d54762808550aa371e840565519815a52dc08f55178202047aa8ac4610a3e0fdaa89c7b3023d54463ea87b8aa1f0c9c0d581d6aa1b0254060550b80d601c411c82b4aa13027c07380c8aa0f1aec3619505a44a540e8e08354aa03088c9ba838305c60ba4131826529ff08140e554fd8e0204b418b831b29f7081c0e454f981ea479a93cc04924f153de3a0873b29eb4b1c5948a9706da2ed2a79c09f017133d667a8533199d53c654a8371176553be3ce88bea9db1afc1aa54eb852e0ecaa74c40f1d09539e0b2831aa9cb39e470085a91d21179e3ca88710bcd538e2fc8744a9c3057c1a654dfa6fe1d22a6ec0850699536e04f80c6a9b302341a6522b882a48aaa6bc88111c553560d581bca9a709340e454cb9ae20be46f754c5851a03ac1654b3b8e26516a42bd4c50ada15bc42b94cb28da317c59d94d3119e4694a4954d3a6922fcaa68c75b299f471c2c654cd8c762fcaa65c85718c152b629d9332a7c7) (ReplayFast.packedGroup 6 0x59441868127168e394c6d28e411a3e387c020840d01b6599c0aa81fb0f421e5c028804b1bf24c3c14481de968f19141c78623118609943ff94ff0e8615c4177859b07ba08c45a38da71a46036c04b837b015a1e8c4094b478e8608c41c787ff0b321914365875129b2188c4618265040a53fc2b89651061a5954177965f06f6204c3d18b4704621a8c0c79668acbf1d0c118838f0ffe166432286cb0ea2536431188c304ca0814a7f85712ca20c34b2a86e126ea0bbc5a387750d460b0c1bd88130f46597cb34cd111b56036c22280b2acbf0eb4b338d20acab59a46d95651834206225a3cb470b32313c6268cd58b96312a64bc4232a81324e2118558968f16645a38cd5079e325c648c5c519252d1e2e985c719220f3c66948c38b321914365838f0ea21ffca6c859b0ae20f74311966f0dc208c43a180b50306093418d88c32ca24ab45a3965b2caa394c7208b450b3e378a5a2c59916895956b2d86cb0dc20c6cb3680fd125a48ca5a3c5991c3e38d46ef8a3f05f22d165a28b490b962d1ab28c59b07ba359c36586e106364ab46b0965b2c514ab636f86e104160d3c03b815f127f045491948c38d961b841c787ff049a19140c1831b0b321d44a6c85710c4616741188743058e1a8c461893f028a05540a7834f1ac124fe2cd83dd12824b84b23893f1ab635c46b38d5d255a35aa49fc59b07ba2504970965f0d961b8418d967d2cf6014449f82f91bb52506b288e7308123a1249fc59900a2250449e893f0b8e380a970d65525c237bab3ec59b07ba038c6f48e6d05f258a2b3dd6470f2a49dc3ea87b72cf60be408e8013802606f2b3dc6cb0dc20c6c6cd81012a2e59b46ef834f02da379426c8deaacef0be4a6a565fac8e394c6f18d651c8237e472396552ca2053c956c59f00a206ac07192aca9b31a7c2f647ff8c8a1b2c1c7859b0ae20f74311966f0dc21664118874304c6097c05a81832cea1ffcb088209062e53642f952c582ae053c6b647ff8ffe597c6f9967b258a38d46b882072ced59ee0ab8149029e35b46aa854f0a2a35ba962d647258a35846b38d5d1abe4e04206805101c20bbc3cb967990220dea962d6472cee023c03c808b040e48cc2ac8e071c4a37d407e92c51c5d59de2ce81cb05de59dca17810101fe35dab3bc057246603f4a1756758c4616642ce9673a1220782b2fd6470b3216747298e0b1c3e36946b28e4103f203841039381029e040420682ef023a1edc93b805103c237e23ffd6470dc21674365833302aa0c5c0e592f9063a023c04581e72466156407e87ff1ca6382c6b28e411bf2392c962c0e1081a014496256598f6e047a3ffc1550666591cb3987ff05ea59645a78d5f00a2104c07092dd0ce657ccb2f47ff86f620443ff87b5068a04743938d6cace70554b238e171ce635c47018e9101c20bd408e805108164fd2b38c0e729b559be023804304c959b60a7965b285f50bc1bd566ba4ee1c9c4008344acd3394c370859d0d960bbc18a837b29a6204c69787a32ccf036cb32c097015953fe2ce94feacc7059c2788558acc3039406b8d4aacbf591c2cc85ed02b25964028965f1ad635c46af841101ca19e496e565f8b3217b417a8e531c821c9c26c8cd4969f38bc72582f51ad92d365a78b4cacbb0c9c584565bacb635941798d5aacb70bd417b8de2acb337e417a8d5cacaf391c2c38e4aa9cf0d1ca73834cacab07d40f78ddaaca7010401f8de4aca310442068e6ca55706ac955564bac961e4ab27c0db01c6349ab26c7970f261e84a90c7b32a41592e3d98124ac9313ec1ee4cc1997e3302b23c03d0082359ab22c0eb2c870a341695323807a4c8ab20c30d270158fe74285871d2158f604f80ca915322a433e4df39be6385c0f58e029be707e40f78df2946f014451b8e02ac031064b00563b9ba258e674185871d1d58de6b685871ad558d66b485091aa958ce44e880b06b558c60438085069d58be046808f069d561e316958699ab166466b8ccf999e171466a562d8b8a315ab15c599183630542e38c16969f17145a74b4b8b8e2d2ab14cb1916420f3c58a562788061e4ab12c599041e17cc046834ea70316749c05623888a34c2b10cda11b360bdc6ab561f88c60fe2b0ec59f1b8d361e029804f1b0d586e07092dc997f166465f85c71979586636986df0b32166c295852908c20fe2b0bce9d1d2a1c9c71d56158ece1dfab09c60d0ac558462ce960f8412072a9a6c637079e4d32b06ce7509b23a52b05cdc709b2373ab04c4652a11581e25a855eac0b166c27683daa5ff01f404380f301f24bfab01c8710f2958062cc859b0a260feaaffce951d12161c6eb55f9883a0f62afbc3271af157d66f78d7105ee38d2522c41d2be528fe6ef859f1c4928de2cc8a37147e171452255f381e612aa9b3d367056957be18e829eaaaf03cc2515381840e072a905c6f90b3e0bea8facdbf1b720bdc6ac4e7b9cf63a3c2848d8e94af0b0c3534a078b32023404585f08b731dd493744fd8c9a1c1c91244eb809e13ac78944f7a416150a275d5f300a23cecaab8f451aa2354c0298f5323ea16e427b81130b6a3d8c503831d1e7213f47ae93810e4e250452b82f705e606ec77f8f47122213ac1c186e505db06cc17644fd80a23cec6a88d5300a63d4c8fa85b909ee044ca8f44f780a63d4c0288f3b23ea16d47b185b92be6)))) (q (q (ReplayFast.packedGroup 6 0x15c957569b82a25a6ab54c40d2d5102c606c80b0acef07a4b3b568581d65a12bb4c14f023d553e202954eaad30534ab4555b83de556aab7c1f32add4dde3849376aeab03c4baa574d82c25d32ba4c2092e915d9e232933eaecb10941ec569384125a4ab70c2032dc15a7638e969ca9ab07a4a6a52ff8c264bfaac1c62d2b05230e30988c2aa2b105ca8a42dd870a0b72a86c0d32a19534e10294d2a89318bca2448b18e1e22c2451c1ff1145221e330888684a3082c128574581ce5d12275c04d09d558f6073963cac0b107cb02554b8e36552a9d5c4152755483e0d6920ea4131054904509b808e426aadac3992b6a487abb1c21507320d52bb0c71b272d57860c88f42a7b34f64af0572785ce5c9abafd3b12bc14b0e0a992c2aebb0b0ca3e575ba52e236c3a457598bf217fca82445b817e19741d3922511ca1f8c402827f84fe183422d52a584164a92babc3d9005e02e2baac205049a0b52ba9c205038d5d4621286a12e9f08342fb4a0b829a0ee428483d514161512ba6c519027d5d2e45987f506555d2621085f2ae8f14240838136ae8b027ca848671018d5d0e0f7859f035606faba0c66305a55cfe00880c0ae7b08ac14c9324ae7719c423c5739841652d41a657378c861aa2a91c041103e1e5c00583d0aa335464a91573585ee0492b99d3a30bd95cc614a8628ae5f184430f825eae5b0124079809100520f62b95c0ed01955ca607980b8a3c308348f0572785ca00dab92c035039154960d69524ae471194b90c0ed09455c7e31d842f088d4abe0ae92aea5530b8419892a906a94f9e3a093e6ae3b0b941739250ae370a14b8cc0eb11995c5e2168446a33b105c1fc42a58112467214ec2a50c3e0a7235cc66d0cde199c57a460f8d761ae430747918b26192c3c8571591ae4b442d25713891202fc7ac57118c5e55dab87c6e92bb55c3611280a69eb73d6c8c88453231154a60a39528ae17147c09f5709a4ee21842a35707846207323eec0c9018e114413487dcae070254b8157058116021c0d4570381a602bab80c3b92d995bfe020840924ed5bf620b846307ed5bee2379508adf320c403956ed81da5bb2b7bc67309415bd6b529508ade7025cb6956f18f32134c1ed56ef812e037c95f96d2addb118c06456eb90060d12133c16b0ab1097612e861904cd5ba62138558aa271514a89885cadcf16cc0f056e5816e5a2ab71c1a72a421f1ab50c3e92d420f52b70c5b503c15b7e0b6834cadbb109c2ab56db904e5b661f4850102815b5e1de841507b55b5620f8550ada7037c22280aeada3025c05756cf8e3a15ecb4f56cd88060f92b65c20f01215b260b596c781d206a2b62c7c7034d5b0e10491f08ee319b43b856c1841e0d3ab5fc7b502495af62118556aa6f014ca9b56bb803a009404856b98036008c048430f861e0c0c37255218f3e5482aafd55f02495ade21180f709455ad61df83d8ad67014c1dc93908623083c2f94305825e0c1418886e4ad63053ca8b56af8846058428a8550ad5b00f40d387c70f921ecc3cb8007023d57a621083da83fb07f4af44799807a1e62b55c03d02a6103c3cc56a9877216a41f340b1812a111405856a7897e14bab52c45f08ce18a2b51c42309555a8640e8828ad3f19b43b9569d8af651c299dc57b26750a4623584710c510a1614282910c515a6e08082f702395a66042808d09455a5e2da85f4ad2b106c2da9306ad2710842fb569182c2145409f568f8f2a200c1a0568d806a072a961c11f2586150ab45c46d260954ee23783f6a81305aca04953aad1307a40d581c0ad0f105423793aaa3c303e48f056858512077c01680caad0701042059276ad031bfc0e5567f9aba16a46b4567d8a12364ab3dcd270b0e34aab3ace630b0e397ab36cdad0b0e36aa461c623118559a615382d2acbf4b3c5db839716dd4b3e1cf92ceacb738ac2c38e2eacab596c6ef8e1f05f23582b28c0d51a9550be080942e91870994a7f82628fff19e46e5437b9ab2054c6e7404b8c8a1b2c1c787510c46166c118857107ba012c1bd87ff1b8e230c0c18d9904c6344c04b9323015a372c06986a3094234e42328dd09187012c1c787ff1b86356446182ef05f20bd46dc93811b7d58ae2e58ccaa647111406f80b29187012c3ff8d590c8a1b2c1c7859b0ae20f746e387510c4616646cc8101118637542f6869d29b2372c12f8dbd081259d410480e51b7617cc02881eb084e373c0a9932291871ffc1c78189016a012c322859b0ae20f74311966f0dbe1b84461962b022a48cc03d80770ab158ae2a785151ba1230e6ac960b2c551ffe32286cb071e188c370817f02f60994131820529fe500418b437b809619141c7862304621d0c3d2881511862d1c1328263040a53fc1bd94010ffd0dee177837a968f05fc6cc48c38f421ed40258645071e230c0bf80b50306370c6ac8101168e36fc956c2f502a204725a3c6232cde2d1c9c092ad04bd2d1e6ac81010f421ed437086cb05de0c6c0e2811d028e53846bc48c391861e9440a804b0c8a0e3c311826504c6344c3ff82052801230e3d288150c8a0e3c31180a904ca098c10294ff0ffe0c34a0081888fff1914311838f04c60994a7f82ef0d961b8402582310e860c5c0bd837b86f6370a025c6450d960e3c2cd857107ba188cb3787510b32167411887ff29b2230c132820529fe) (ReplayFast.packedGroup 6 0x22c2c46c64304c5622e2e3948c8b5f194c2d7528586e2085431e9284b1131e1441483e4b10f1bb46188c01151a18f4c1f58858ba633cac41c70b0a6a12bc42a88810a164ecc90e5881a6922fb2c3fc39b017e3d2aa5fc371297d22ae1b788aab0fb485ca39587ba3b651dac3cc78125355a160ff9684b0e30e6ca32530381d203222f4c8e310f104e632185770e3a131c1c4821f05864ba4131930304be02dc0e281c30306619c8e2923d260a61c4150811502724794b5d85e907de60cac3bc21f2f0961d68b291690e4e44d2c39c63728dd61c6313843b087a59bc01b586f8c3a619ac36c71d0dc961aec2391f724d161a610a977eb0bf1dbcc2f8772b0cf131c2bb856ab0cb19bcae458638af25a7ac30d8031011572638e95c8b0bf19843c0546f86660f3c3768825109651bc96481b70e4e0c4c08b84e0b0bb0fd438f8669272d4d7e9af8758b0b70da436b8772b0b312c439b88d5116a0b5c1b35239a472477aa4ac173292a157aacfc637079e10bc330864123be21ac96888392592170cacf585790da477ac2ac1d10b5d614e45a923f28ad1b1e39a86c6b0a3196c912584fa34a13f2c26d0ab2036062c83157dd8f1a1d22ad2c8092b491b1ea8386c7116a4a5cad2c8e32b495d6e92697dd11c1541e305950691575d6c45552658cca4992c25d16522b213647cf57758cca5dd2c24c1ff05955fde29485270db61b7c26584c900b65fdac23c71d0aee1dbaa9ac0892a6961167ae81912035610e2bc928eb083135c46a583fa6824bb2934c57724d15fdebfb8628b07b203ca39583b85c60dfcc1a5839883a0f7a902c3812409574e24495d325d960de0b581a8afd35ba421397e8b06b0ea48b855938e1a564ac19c6670b7560c638594ef243951e6322804b28f160be20f83dea69714ec37697ed0ba64d2c96886bd118e1ca2432c48310ca477a902c3a9240960b638e8524a6971bb41e7934b2fd9475e8eb91deb05703a4466582984ba609e0c18312a65312c49945379ac5e4de2454c65111516096257944cb04708a49b8559ba5920f3cacd5821839e4b6ac0fc05b2626147408a581d82be49eac0dd21727a9606691e98178c421b92c08c2e10de6604291ec2e5247960462579810a6e30b8c9b8549f8e32527ac0ac42d1139604e32e889cb0231c64469580f8e521354ac1580d80b2016c2e0580b8b964872c04c08f03bd600e3869802b00f18ecc02c42f0895600e16c84d68b5b192c2e587090b59570638e95c0b003124c06d86810c0a112abffc0410076113abfec10102395fee01e804109bd2116422881f07a55fe62e587090e551c562c98714afef08ac1138036910b1214b8b45a5910a1692bfac0a903115fce08b84dcafe3136c427889eafdf131c372521d8dda48721acc5630c1a0d62bd5c6ed2f555f7637697dcafcb193cbf257ed879e560a90ec70b24395fae04697e9811617dabf3c62d0ba619eabf2c4850cf55f8e32785d30c5a0f3c242958310ff21fc33d57e18bde5ebabc6c5bd2f1a1702befc0db24511c5638a88b4915318b42e988a92ed95f762c987092f2d1e2e3ea878a836b0b940da57db8cce1c6c2de57d98e7221a443788b5252e182c1ae44d78dda135a0dac22103695f5e30b862704c95f56023804304b95f4e33385bcafa3073c2de544d8e165132be7c1db2f955f3630b86a8a9131c34a4457cb8e3e4b6abe4c08b010a0b2abe3c0f101715f1631f889caf87082c16557c1877e10faaf0d07b2bc23fd29e8c37d27a15efe0c58feea4cf193c933579b83a25e6aa6ec08729b95ef61d497bb84520d92117c22f24760d9a680c5d31a015ee636a856aaf6f0ea4a5255858c5a5612bdac62d0ba6560c43f867caf671e7443e57b1877e0f72bd7c20b06995eb6328867caf571c2c29a872ca3130f8c8c457a9a1360a7c15382052f214e3e30f86230c4e4e3abd3c20d05a95e962588562af4703e416a57a1878a1342bcfc29f25020a9a84bd097257614babcec02f01915e6e384864b0b9616b49c6872aaf3338b446097978e6e12c44595795869a0c62bc9c2a72f2303ac16a578f845e48ec1b45395a46212d49ca88e0af1b106c2fb578b8c861aaa9e5c221279548161149204af13033c0518366af0f57140a0815b062d5e1633282c30c861a9c12f85c3036e5e0a5c0c7070e262e02bc1c6350de2168a91ec6e305ce48f42b55405885e50149ea5761a9ce0c521e1c03507865d820dac1c303695e061719374aeff1d1c94888dcaefb088c12f577baaca4dd40e457798c82221c3648750ac671ce4b195777841e17da94ac1d1252a4bde2e392f6aeeb087c32186288acb05cc3ad87590c0e181435e8564aee7106c1fb57718e8e488ca45576fa386488ca07576d8df2174cbb552598c8610dc92c50a9885e42a2ad1d5a30cf94a1e3228223250d4ec69d89224a8cb55dc9489464ab170b6c1b6958aac57174cb15576b86721c3439556ad829e5ab2a2cc74128b14f6631793d8aebf18bcbaf551382a6544ab59c4012d650c160b28304aac70544ab15527883e549aa27c719289d4c6602d9318a34310bc8d048df8e72237aadac7132b69282e2028a0aa7db1bcc9f6570f8e0e5c3aaa9c1492aa5551e2139546aa0f1804a8354c18e325302994c6f726515d8e1709762aec3199cbb05747829a5d1ab9ac1512e695cb620e972ca55f)) (q (ReplayFast.packedGroup 6 0x4b0a9d8d50706d61bb49d8839905c25d2c62f95c118a15d2e1b586ed2762541c386839905c21b1c2588c3b095e30b4ba595a51102541457687530cca04bc3bd853b0e52170c3218a56ae970dac54b82152b6a19648e28c0aaa0f0e34376836b07321c3417086c72a0e12c42b78b1ca94f0fd429753b18e1a487e17083992eb21d1c90f93b0a86b087c15048bd8c2e187435342438486093c314489f8b220f3cbf8487d87c21152404cb63025f30fc43e8c31025e308c29a932917d904be43e8c31113e04bc40486ed267630045f697e32b3e310a44fd43510fb22f409745bf8672529a097c87d189216fc1b58c470dda227c618812f0e91227e43e8c491012227c6119577b0de49a244fcc473102530243ec89f072621e42df836b188e1bb4bee88e08b7f2fb42df887d1892311c4d689ab0dda4d2446a812f10aa30c4abb8577045d55dea608c22825f202446a88cf10aa498c09792ed315a308a43ecc470b7e1c3444f83930dda2fb49a488d5119e21548d2975b244a2b8c300865904523004c2c8c312982471461148098b7e20241c385bf10120dfc3768c4717da4d2446a889f0ef61d9c399880906d62c7c1a383391c62600a404c809186221f4abb877518865d2cc088b1eae972fb425887370e1a0b6461f86ed0b225d2ac08cbed10fa55dc3ba8c430b7e227c3b182e30dfe30fc2df89ad13561c34641853528b2308aabbc809286b30c4624870d113e0e4c9af8bec90fb20242698572901322f42df89ad1356227c3bd8767045d16fe2df8c3109622eac386889f07261bb48ee45bf8ade2eac386889f07261bb440485bf06d6227cabb8c47310e2eac1c9986b3022308a2dfcbab0e1a227c1c986ed0b7e2026c4b8c308b7f227c1d59577188e621c5d582e10e1a1bb4c358c23095e20242df8c42901330fc17087390b2222d43ce880910fa50d4c3b8a8caaef311c3c08bab05c2227c1c98e61151a62741b58389163e0ce439c95770bfe17ecc3088dcb13b2eac170889f0726398454686430dda0eac10f82c304be2fb40db934911ae4b44a5c8c3eb10f0ebc44f53b1aeb24ec290fc8cf0c0e476c90f582191ae4b44bc246718ce251e2ad0c66b2b415ee691193d4aeff0b841ae412f8e1a14d4a0e4025804a04ba8eec2e10e6e477293fc579086e5ee4c2151178222050a710c74d06a933ce1b8986899071bb41e78e208bd3530442a85e88b7f1c3488b889f07261bb46418cdf269212bc29a813511aa1fdc42a888124fe143c90e8cf3039e0f842e1871b0b7d55de39986ed06720dbcabb977f11aa182cc0151178c5e1ccc3768745285a235c46a92d11102445abafc64d2ebd5f46333871b2fa1603e3f682faaff3197cc4157d38c5e1d12097c077025d50b62c8942d27a95ece1f883c6af331c7cc10575b87466142ba5d7b32fd9541e19c839905c21c1c39c95a52a0e600ab09d6f92d995706c5184fca90f10b433d93b308a9515e46a88cf116a498ca2b544d8b26172cc1853d7a7ae23029ecc42509454a1e32693d8a4bb15dcae05139ac260d7288bc6ed0ba6603a730c21506e252fc94883549c43174cad59582913f621c44f88bd8ab6627244fcb63117a31241d288bd1892388461884b10e6e62c4c438b630e1a1bb41c39139250e2fb45468c3f085e18fc2c883cf2f2e227c3ce88e110da20ec43e84fd25da111c9648c43180212042e1925c917b3884c589887070e22f2710cc3109621cdc5b1870d0dda134c88b8c49290e38842a78c230a6a398443c88e310aa220445a944d06425eaaa43cc31222e4c5662483a516c538866189117189262c4c438b630e1a44e488b877f189212c439b98b1310e2d8c38689ad13561bb4bad8c410e3e4c5458f834706723884ba59797039e230496d85c32ed544e61c382d722e2521c5715117b162621c26987752fa6153c61185352f322d8c1c39139222d5e66611853509a6153c5b1870d0dda0b5c1718b1f068e0ce4bcc97aaa27360d41d08ae2a22f2d8c88b82e32271445e621983529462b8c54682cd0556445abe9cc432fa662c45b19887070e0e84bdd8ae2afa72d8cc4389ab135a1c74c589315163e0b6419c834709621cdc38686ed1c425e5cba588c1039e5dacbfc85c32fa63102be2c42d2f8944e658f8347067244e2c5bd29911c622d43009852a6c31bb49b058b18dda2d8c3868bab316230c42b79886b16b07442d658b1872e625e1708739096247760b998b10ac6183430491dd1171621e6238b63310e31243769897291562ce19c913ca89f214ca275887b10e308c62384af16c6513cc40c8530f1a1bb4c405887988e1ccc5b1870d0dda1c74b67985f180215dc61884b125da21a443688d931622eacc43874527a217eca448b1eb1630e5c17081732fb162be3839270a62b1bfc1c09314b0a71cdc3aa88e330a62382c56d33b180160c637684af306162ae2cc98a98bda3a723efc62d055652343ef9300aa0b0e7432d82192a0948e632d9238a90f521c470923f23be2fb2c05c0ed2d4533ce66f980b19e5629e45a98a590d21572993c4dd264e1572c51c5d30b221c1c39a86ed11ca238c9688881301e22d2c50d1db10f9627e37f838d0ea162762b78c30b02710c4c09589b8eda1dbc336857eb133187c131589791c21e34c4058958cb65c3ac49c64304c1624621e856ab11f19643aa48b18b8e) (q (ReplayFast.packedGroup 6 0x53c3cc57c18c6e6322a77c0a52f8116e636485b8a40f0ce45954cf38846128a474c71b30652246434886f116a4a5c305835a8edf18f467943ef8ed647dc3b7412f912212bc25883ef1842481c25688e90dda04bc5f493490c76235c41c8c25319253bc2bc8bfca9df63242b5843717f9513e0d881e4a40f0fbc44884af096230b42b78c209b170a1cc2448918dda481c730989d0e1a1ce4170942d0e860fbc269854f289e164c2fd8e930e8a1e0446a86731096220426e84db0e5a1ca4206833d0676178444887b3023a03f407f81431b15513e37692070e1a1ce4170942d116a23549a48beea89b0384c005207a40e51342c88c50a89b0fbc9038c2d0dda1c3417087391166513a903ce6111d2481c1f784d30c821dd4c4f854f068e1bb48a6856f0672620458e52079cc20fbc26982e10e72481c097854f2f96317c3c0944d1d2653bc62c57cb8ade1c341709887316553be474871b0dda1c341708739116660c442985c330660f8409a850ea40f39841f786ed0e1a0b8439c8c2929de3092730c53b101123a636383ef11d212bc61748e987de1bb4363870d05c21ce4617853530c11fce029804f0a1d0d761cb835c87df23a4c6598bf0cc20d44ae483ab11d2632cc5f82e10e1a1fcc09786ed0a766274bf386612b920e4c73086610dda0fbc46a93d526922a3c09c8b1487df15dc26384d3238a198438e95c9072604bc38687f711024c2c2e197cf2f9660cc0e7920707de0cc409885290ab2021425197cd30cd5f9e33095c906a25f9c1d558c58c6a4f54c5d88d717e2631460257e78cc257241c98e610cc25f9cc5d8a8f02722c82c5dd8bb27a95f9e3308b2302722a4241ac081008e011403f834d06251fce41a88e9319615dc38e84c70dda134c38682e1317e19842dc95c9025e2ca41c9853b06721cb446088bf100e1fccac5832b065a2a5c0e781310a5214bc20c8559010a5f9ac5fc8e931960d44c3598bf0f0120d647498cb06a220d4c66986a906b634447498cb0aee1c742dc812f152e2fdc31f8c510a7647146058483319220d42c458d191d2632c1a8986b319a1984c67d5c902720eaac66c56f0f01632ec5f88e90d8e319c629863527aa235c41c812f238a30345fc98c9879e6302c62c3cf3189631e46b98c590726302c61c5c726c2560498558bb8b8e62ea9f9c08927e563062419716ab8f192c2e595c6b17f15bc47458b790ea1622c4bd29125d556e632784890cf523a6c4386ed11d204bc29d989d163a1c3417083971cc22a2c1c48beb186618ec9a495b911a923a6c4b98b7025e14ecc4386ed11d162f6216889a91d3198438e873d0e1a0b841a88c3b0eea221c3208393313e0eac58e83390e5a230445f88070fe6562c1958a8b039e0b0ca3c821f11d21aaac5dd37f261562e69ea887b25ed62d638685cb316a4e369c6930ab16f621c61b9887186604bc29d870d19062faac59c7390dda30dc29d94ef186562c60e78330ab8f571c98558ad964a2b2c1558a6ab1470ce4565589d8e1a0ce41b794df0e59625e3638c3d310f12c437698818e1a4772c3bc8170f7604728eec39723b961be0fc95aea5d70b849754c998e8a4d243178c98b0c3314c44f8bf8a9df1644a7793b0b0b31cacbf8cc530ba63182bf3c577098e624433095c906a247141d5821f0586032415052678c62499ab9bc64f09125f9aa53c71f294d4a66ac08ab48d8f1b1c94c53f5a5961d12664c2c32e6d1b1e36386ed0d6a3324470923f0ade15c4c3046c7afe23324c37870d11c62204363812f27ea14ec2b79858b0df33244708807247e15bc2b8943918216186608932f17cd61666198beb30e61cb2bf8d7f130b2238c440870d30c2304458e83390e5a14ec61858618ade3322c2cc571199157069ea8bee9993332437483990e1a5704bdc8beeb02b1e349ea5811877a0f6289cc807247e44e2664ccc92fe32384403923f2871332661d97f10ada04bc66458038a6e330abf8cc512fe230ea52bc6430cca295abf8c56d0ea61dec363839906a20ebcbf886eb11c622043868c1d0a761cb4c398bf6afe30d1cc598b28afbb198c23c57c58d6a4cbabb5c48f0c621a02bb1c6592f895d6e321825eab77120cadd5759a7761622adcc8812b715176331945c8f1700fc3c59688ae9718ecc0a55c18c76516a9fac70d0dda4fd2adcc53b28de1cb2ad2c6ef2ed5561e39c82150c6622729fac2e10e7212c4c5b51af885e46ba8dac53723694ec637595b898d312242478c688ce31cec3384ab58dd618dc2d148e9a6120a82363c36b0d8e2ad447493b1157b2af459448e986d65d8c94b88e925314ec61b5839905c21c34ad288810fee1fb4a8293b106721bbcbb582fd05f60cb419581ef037e1ee4a9441bf835606fa433c5370b11159643391c10ac932f610f866505860a7a55ec389152d2ad63868ab4956f4fd40904ab58dd2487a3e6c1ab0f9a0702363c6c70dde4ec41c6857116311b1e2b883990ea60d44ac382ef06720d1c363877f075e44f20dfc7db0faa07549bb81be8d8f0dac1cc82e10e1a56943fb958706720cac0e788812ed61cb436385370fda0bec2e193b1197a0e3c55a8abd26ee5f2c55b4cbd842a06ecada8cbd0ca65f2c6655587871a4ec458c5507891e561a363c36b0e1a0e6417086c72b4a22043fb87ed27620ce4bb582fd0e5a0cb407f84130a0a) (ReplayFast.packedGroup 6 0x498c8ed88de83471c0460a8cd706ea1c1c0d1862f2ae6233c8d292708347335cc6983750e0e335c9da8c330dce0dd43838cd7101214ec46a88810e5a4c2c0fd884b175a23643c788cf234a068c626865f0b4e1b249e287550b12620c0aa865901c610442f0889500e627cc8e28a16a52b10dc2b54aa3883608242fb48c58dce1b249b598830bfa4a521bac375101110ce317957286eb635c66b8375119e634a1bad2630a76335c55183750a76335c17786e7186612c49ac88c528e6477c2ae887511aa10cc2c4884b09b613742048101029e61dc1e94aa399ae1b240d18c530cce1b9cae6988311aa2a8aae6cc252acf15dcc6d4aa3a726514c551546b8cd257328d3d525038a5e32625c6950c512e5697680bf10d62014a3541a383462e52551c6cf15452eb601e804109c12a8e9ba8aa2908b61f4ab941a39012632c0d148118b1616240aa80e32d1d068e0d1853b19ae0dd62c598d510e9068e29d81a306ea335c3738c330af2300c9998bee86eb335c3738811175a3134364926f31ba30ca0d1c53b19ae0bbc37393f126b221d499c80e303460dd4422881190f6312a1bad3f1096231dca2988c506ea21a4408884b0f6a207c26e84db023a1024ab3484589622354467884b24c6136c99591a7081212642198844b1bb51143b398db8d9e1b341bf83670c4e15aac6cd37f2725635ec658bac972b312c66b8709172a194c3aa88e131ab1e34c69d39317dd2e568d88b94b1a304bc5d758cd8a2a153ac65c12f16c921ee384862f0b96573a2d6c62f0b5a21ec3a258bfaf9249cab15c0e9018d335e37f8c5099a730e42e98c32999b333466b85c719a5333eb158cceb167306460a85d3183562763808ba499ff172c2e28cfeac072ea45d68ba526522e829d3c483085a4e9a2f2d6030bc9625ec57848f23b1622e8ef95970e1d4f16379853b0e0e4f12c43c66d08e962069b181f703f21caac30c17b09fd4d0631d86bd0d624d0499754a1a44e52843ac886d0d7a4cbac2cc6f5266d60ce468858c9b6f190c6db582381ea0b52c10d4b72a51603e015813ead971094b6558018e2249c2bf8c7070ea95f3e20e957096ab1ad43a24b5396aa2d4abc2c6a90d5a19043bd574183fe06c414081dc96ab52445aa52ab83d24aaab8cc0eb2e325d040665583883e012402a80eb254952b68928f9309b2446a9fac2eb06d12ade0a98101156d4e0e07882d4a40f1cdc99884b5270546c68d88c6717f215c460f8c490a7615bc61e932918a546c60df8bb7236251b41a351b1837e2edc5fc93f50dd246c49eb8c1f295a31228d8d2072b0630f4386978511aa2204374856d189246c460f5785a83e2fe2ac1d583240e0d1c2ad93f508a21d0c3bd858322a1560e5fc93f5037e2edcac1982305c610b431d86e90e662bbca378a9924821b049ff932aab072fe437488d72691537e8e183730376603c46a546f8766528a9fac6e917f24d2446a8881181a06fc5db870d27ea170ca3792070e5a5fc4a6f8c2ea8df1ba49a488d5110218ec606946f06661cb4ac197f1185d560e60686e926922354440863b28de0ccc2e194dfa922316c9bb8c52a8df0dfc2e1888127ae307c62985c728de316cbd59491185d4fd63748bf92692235444081bf176e1c34ad2872b16560ccc9eb8c1f261631229ebc37f025a1c049fc51ab896a4caa71cd78325964f5264cd2bf2ccd06fe36381bf30021ba45778e3919322a6431e8371312e1d1a71cc3950d8e1ba44558b2a993306fc3638aef072a04bc60f98010dd21d0c1a883ad025a0e246298c990c6a46ac1998313036e38e49fa9782a52b23543a24e3998a6171c71c8c5aa3576004363812f18a618d464c81bf15de0e54374874306a20eb4170870d252a316c9eb8e398cbe307c6298389025a1c044e785c30bb6176471c82c723565ebca00814502be31243bd8fa32116401c0d28504a3570c4c18b95250dae4b6a71cc6430ef61a9a282c0ff0f3106fe363835130021d0c2828347240e5f3c0df83910ef644d20dfc1bf0586190c363850516566004be786e90e8619943bd86a70b86537cad245058d8e60043748743037e1dec2828e39153218f4c344e39843e0e245fc8c53304246aa282c36b06e22a64629821f0c6a4fd4bc244b9885e22720dfc2690d8e0b84097873906a21c34ac198010e861ba43bc9833068e481cbe78e39226a0e441188b2b185e3184b8888d50fda1fdc44088b505f60bf4ad2872d097214140a9811f0bbe0cbc0df87b8b067600437495830d8e04bc60f8c2f18c218bc64c8a9906e21d1c46792630ada2fe49988c3cafe314dc6244c99b0021b1c630862f025e307c09686e90712314cbf8983306660c4c0db85a3104a235464c58338c5e1ba438693d7a7ae1caaac1d8012b0660cc3638c52b0671b1cbe792070dd21c3497988d511026162be7c36f1655560e3638c5330025f3c0968701097e1ba4363870d1932235c46a92d11102560c1e484ff0a624ec463055838d8e560c6304565873e15923e6c1e90f9952e631c988aa4cb1d04932470f8dee52e22d7c70f0b5d51e639d9478a5931bdc964548d8c725232bbcc7752ef160c6213937288fb0ccc23e53e18dde4f823eec1ef0fb960063638c670ae25f3abf3c0870bed4a662e3929926ed220e31c948d0376220abe7c12f0d8e307abe6c6390b8e5234ac09376af97))))) (q (q (q (ReplayFast.packedGroup 6 0x2dd4510413989c21c045d28701114e306413e866f10662d4c3738be726661dbc29b8a870272303a5bac701182209f436689f2914f229c5808b531066068c2e986730c6a138413e86ff0e021b9cae893d51792235cc4e88972b722f02453cb0116a620cc0d185d30ce618d413e86ff0e021b9c45395d127aa233c93191db16ea6274a1c8b7a96eb2d4c4198b010346174c31a88a727aa235c44b95b9119e476c931870128722dd2453cb0116a620cc0d185d30c6a1c043738cb9302a327cadc88a70f1a4d24639581ba45e56e2c0acb0104fa2d4c41981a30ba619cc31a86ff0e021b9c364981b11ae225cadc9814b0374d245f34cb996022d4c41981a30ba61b9c65c9877256532e637f827d0ce66274380981b197162f60b994770d8a157ac4ec7812675606e339827d0dfe1b243c09842b02b1e04c218bfaaf1b6054453547f89c2627266bc89d19ad4a4694892f2a83b05cc218987d101621aca0e947eaf1310dcbc654638b2218dcc5e92fca83b1b142b148c58e160f8c32a946289c31b3c13e837f09c2636c2bb981b31ba1b24c21983b2f121c0456e8c0f16ba2fec09a88c489c31c0460886ff0e023074364827d307620cc0d185910e020bbc37386cd0c6a26544cc8add18264f5446b84e117f65074607857b28d62d74c5c8c16a83b4f5446c878f11aa220442a86350e16574429b85d90bb65074408872c89c31cdc2709812a5671c2c95940a181420d9a2d5c6570b555d76321975cb1771c24c5d588ba5924b44463853b26161af49a652a7a54e4b22c3bd815118109f6419827d30e746c45b7584981d60a24c2457ed825e2d62287c7010a1e2f9a398c53b297a23544258bad11b21e3c44088d725a218d498585a12f061cc435e870d079a07cc26e8811000e558a287c50f10662d640978ba0af731bfc5fb450f8dfe143c5fb48c5817e3c4a287c27d17f2511428797b9034618d437383a9118a5e14c1f8be4af0b1b34364857b28d5231628797b90cce20cc4628be88a1f5ee441981a32fda2fa45ac8135095e1c2c29a93d511ae2354968885511025e1428785c307c223a2bf6d56717d55ee63808be6af0b4b2490e8be8a6ef2ff4acd8be49163235c46a888d110222c41919376ab530e945b0559b8a6a4fb25c5cbd90d8e2e2a9f6c3cf27264eb49f654ed8dfe30b2a6bc6ff1815518e2e395a8a76f5fb4953d2cb27252c0e3638bae96031c046094af1af7262ba510c70117f508f612080dd047908fe510858d01c2036c11f4a2181ca037c11f49fda4c64eda259d1bb190109f6419827d101212ca442cb6116be47145ad475d87e211d22f4d22729151386108937084fb09f4259cb5310661c1c0d186e70c6a516c1d2870116b909f613e88850dfe2db4419870703461b9c31a945b0726511222dc707315e535c9d8427d910a20cc37387070a76522c47188810e5a068c98585c711c21e34a5e86ff04fa0dfcc398c9484fb1b2437f875310661b9c29d87070346522c4718881276223843c694bd2616170c2e388e70f1e1624240858b1602038c4258bad0e5a0cf42ed85d911ca1f8c96883a50bd20bbc25991bb15e209f40e785bd0c3e4dc213ec0bf0cb20e9422d875d04fa014c109961a89672eb44fe8793254e1ecc1e7959b09c212cc08e49fd944252444fe4b0184d208a45808c5918be5e14a3182870b79221641981a30dfe2214a4586c711c21e3458194bd17692c0e3808833110a1b1c5d2488583462214470878d27aa2c0c5a9c7010dfe3072581c88511ce1e3c470878d11c6068ca5e8b5296032c0c580866518a92c0e32f866b16052d4e41981a311021c1c98585db0bb21b9c29d872d10961bfc1778bad138e2042442c8330e0e1bfc38086c925061d543ac988f0bf219241cf8ba5176a221446a9572910b2ebc44098832616170c5a9487d873e21f2419c701183622140d18635106655cc46791a529162daaa5ec6352ae54e9e29994bc906720cc632487d8eb61d6430394ec90672dac62288850e02306cc3b93a706a220cc33081a30b221b9c43e876f1856633c54a5877b0ee30e29d3d8770d9a30e49d389f318114e9e5d998771872559c3808c1b188a068c61593a717e961f610c9812b0ef1c0460d888527e22fd2c0dd5c5028257ac045977b06255f66bec8562af1b0fc41e3982f24b957360449423811a06a2a07c57531b5179625785e4a78b2394a0747af885e1eba2f2c53309b5137e21784b10c6e0f3c39a85913116477c994886b10d24b4441c889d10964b2422684470ca6137c0fa841101be054c2f24493855e124c340536b8a66339296ac71316d5487ea488c5699f318b41e7842f23be123c96a483396d620cc1d28833110a1b9c9438c5c99d319343ad487d895e14cc43e4ca98f02491a642c4892ae623448e648858dfe318a43ec73905c204d438c9422907b52d493948338dfe318c4198701183520ce41986ff0f0120ce62e8c6503461bfc38086c9106615cc9ea88d90f1e235c41c92d10c6a610c250883d18da12248cb91cd0aee31e241ec3cf091e4b24c64917f0b861714b6b88e9196120ce62e921f034618d463286c919d23214c2183cf195222143278485085a20dc4198825107a4b242e185c519f221f4474521f8346606c8ef8bf499af235c9ea4a17896218d4aea41a38346313a4f9c5792529237e389921e86eb) (ReplayFast.packedGroup 6 0x21ee374887aa7131c742638cb8979b10dc5e6538580ee01ec2ab85590e3a12fc65c537789064d36c5b92e5a47e1e34a34932ea56f1964bf852698cce1c6cc065243808e5b0a84bc03307ed3d3638498c29973015c02d852e99531b5c84b4c9f850a23324cbc9971336024264ac32703ad2b561d283a715a9227e37b889e98ff4adc2a4427d80e61e5c41887ab2e7e0f9a0e1c1c304f909ee32b827a98e750fc0634be3831a3d325e6c66d08fd2f1620b83fa97830b6c37a8e20975b05ec18d4b958e7e605c2b54b8582721cfc26385770e3a6064c334b7789624ef25bac0eb05a52d4e2c8863524864bca3a6c74d06b5113e36086b30d761b0c4694449889e17f42244b018b3217ca387d39325961c3a3abc75716021adca814b01a44a1ac43ab479b8b2218dc216879a95f31904c4f427b872a4bac0e892e504f50ba610481c8845b0ba4116836895a704e418d8317040e5002462cfff03223d1a426d247059920ce9ee85608fc71cfcbf746ff8ce61dfa287c1392af6049ca7d91d089c304e40408047008a01fcbca427da136068e2e08aa30b7904f6c688b66827313844198139027a14d4385827d03461b243f1866d0a1e20cc09c813d0a6a12bc0d186ff0dce2134bdc934d0b8e3162426c5350e1618d49f6874511aa220439485c717e11f8e4198139027a14d4280870b03461bfc37387e326ee32cc63785c72b564d823f1c833027204f429a870b04fa068c36486670a1f213428744e1906604e409e81a30dce0bbc3f184e110111f8e57c813d106604e440486e7034614d446284510dfe1b243f197f910ee4e145694af98dce068c4198139027a14d446286ff18be5f8c569c6ff0a1e3252408c7b50f0e018408e47e398b2231460544e1895e1c2c29a87330c6a52f4a1688d711aa2364968884b10aa22043c784e1175a1fcc286921d2f56176c19088108d7304bc5d1413d827a09f458081a3106604e43f1880915a604bca5e88d7107218d435c826915f25e142878b5331922e8a5a9c13d2ace09f257cc1a3106604e43f1880915a604bc38698bb175e2be4c624b01960220cc0d1813910121f8ca5e88d7107262ec31a813d0d7209a413e8b5331922ffcbc28c3496a7143c63f4ad39602068c419813910121f8ca5e88d7107218d45694b01834620cc09c880917c61f8e3f186ff16d92be6a07813c8fc7068c41981390d72202457c86ff0fc6288257cc70d0b8e4e3497b47e38fc6535c41981391cc204f435c827d0dfe1b9c62c95670e1a30ec9768b9510d20f84440938911d11f8e41981391cc204f435c826904fa068c37f9785281e32549948cee893342440f1427f8ba6171c62a413d90662d7c38686c904fa2be458094ed0d7204e40d193d53172235c46a87e3100a220409e8b5310124c2c61385c3074223a496d83e1039e09fcc6e849884ff197405f827e96a7308409ed4ed03464f54467926311aa04e441982ef0dce04f44044b0182721c044194af9a9da04e441981a318524edc5f44ad19e8a3fe40c8907e942f2dd45b4470196ee2e9a35ccad10d72285c56f827d0dfe1c0433092690ae5285e13e8ad10d921ae4330813910661c049238a17267649a47308af9025e580a57cc13903462c04a5e88cf24c62d849768b5a942f2d7c364883304fa04e45689247025e2e9a35ccad10d7204e413e88330d92285c57c8b85248e04bc5e64a17906604e45748a17025e2da250bc27d267604e441981a30dfe1b9c364924730d62d4c5e28a1717a92dd60978bb095a304e44198ad116ea2dde0978b5e96eb2b445ba8139106620245bb81a3027252f4467926311aa20cc17786e7027a30825bbcad104fa63745d34ad183462dd409c8833101252f446b88390c6a09f43648b770aee2b44a388bc1025e47145d198c917412f060d1813910662024a5e88d7107218d42ad8ad3910a63245ac4ad1834604e44198809297a235c41c98bb0c6a2f0456991c515a263242874bc184fa04e4419812f31ba2b5a5bbcb7516ee2f025f1d4bd119e498c46a82ef0dce04f25e0c1a3027220cc40494bd119e498c46a82ef0dce2f0409ed2ed02792f0609c883316c204bc5d44b7784fa60ec0d1813910662024a5e88d505de1b9c5708a1702792dd637f8b7515d91cc63988b8896eb09f409c88330dfe60ec5104b53973604bc5f146b9827209f441986ff0d9219cc35c8aed19522882580c13904fa20cc37f86c915da491c510cbb5025e2db2398c12f17a11ae60d188330272174c31686b91012606ca5e46b98e6220cc0d185d3027209f437f86c9101252f4c5d88d50d722204985870d16c21f9cc21926916ed1f9e3398780856b07c415a87e70fa21e5c453c00903791cc641981391012068c09c93d511ae225c46a88330ba618b417786e72b7204f22d0c0512555157e39c941c89c30f342ec85a089331384c2184990cce3012270cc2126762ffa24cd84324d22ff209ec53b0962212c26d83cd09ba4ca49ea929326b2233c0a7887524c64ce4a3980e3020204743db882d0932174c398413996a6068c09c93d5119e476c93184e104fa1c045d28173251a157c30684310d8a12d445c8c0f07265b3c5fd41398e022d744198b0116ea138413e86ff0e021b2409c8c110756617c2bb854f28fe2b741ca8bfb181e14dc09a987f027a400a09ccb010e02229c09c8c10914f)) (q (ReplayFast.packedGroup 6 0x37c0718d2302fe371a1a1c3ff2555074eaf6834303a6348a00bd55b0b52005c1f441d3808637ec5d68d85028e2c3c01e805110021e4c08b86df0dc2074c70680d71a8e015404f893e900316642cd83ff2556637c73984071cd60fe42308e70868737ec5d68d85028e2c3c028803d0da61b8436c85990d9620041a1808d02da05a47378dc701b61e4c95584052c324c62400c08901a21e4c95580ed01ee2002955c59925550d0e5d683431b092eb65d691f31c192eb60af8dfb00a200f430d86230b32166c15481eb175a0a84b2396530112030c07480ed07f2371c7368e6b029e589ab29c15f2c8e37ec0f58051007a1664b298dc7029e59d2b29c15f03512eb65d696531cb559d63c983ff31ee0c4473956538c460eac9b88346a5570c444a04bad82be37ec5d682712f5e38325d6cdfb0fca47cc70681eb175a39b407282bb23d3166433986790bda39ca5d6ce751bf647cc70681eb0c360e4c0af8051007a1b4c2cc91e91ce663dc9558773175a1e4cb23c0d101c206a46e34bad829e054c6e38e6f2dbe0d1c3bd820717594aaec7b87d91052166ca8a8e6b0b52556c00b96d8a3e7057cbd74b0f83d607bc706991d1ce520066a381911b8d0d0e0d48341b22a371a0e9c1d31a8e03ac6d3818b23ce371a0e9c19129f2371a0bcc05103de1e4a001c0f500060c9cc898d848007000cc8e8e730e4e39bc007c16b24e5000e00192731bca0ccc37086cb02c6359c18c82f7161d000e001826903da01442ce820529a653fc69182ef0686200473a803b01ea0b4c34f86a31cda250406f9276800739d4001814502aa49cc6e34003a55639cc0bc83410b32591c6c2800f01a264546e3816316ca2d9c2e385c500061a8c5b4400f82f247cc0f680510b3a4db498094d30462348c01d87930f121e7c3eb81d3001e02b29b6c0511bca594c0d5936cac8f54c41a0417982f20d02955c59929b105e619395311b09000e73683330dc21674365817905de000c07180df1b8e348ca69817d062947ce2cc83ff1cea64447398941080e03e43518e6b23e639c21a0c3330ffa0d041938d8525560ffcc7b98dd1ce54aae73a99211b8e0ccc3fe83410646396c6b38de505ee1b84365831902a2591c0f680510b322b2c5908b23051a351c06a92772556200411883452cea171c73958f787fe63dc2039923b03639aac90c3330ffa0d041938d85323f03d4c89c15d03511ff637086cb04960c5ca7f43419ace05440f68de503560bdc0e987d70ffa0d020bcc1ed29fe37940d581d30fae1ff4c898dc702f2647c6b381510681647ea7f991302f6371ac89ce6d01c605546f281ab2ca607b4028859903a61f5c3c483ff322625020bcc2ef29fe379417b8178b23b1664a6c8e74a3e30ffcc6e8940800739b40f6805106861ff440087d703a6000c0d592771bca25042018047040a47c4735417985e6359c0bc8e40b23705f4720591982fe348ac8bc5990bda637433982bb1c1964560c58da6b22739d4c88c20d0d3e17c2c87c14f02394c6698c8e6ab21b08eca6a4d3f81aa038469f58cf8c46184cc67590b935e52344785909840651fac82c5c70b8a3172bd3d9050316063469a56758d3e5e9a6e2d6751b89641e2cc859d03fe078242ec85d1b7d64166bc81971a71640e04b95aea82b05cca0a57a7ac065e9ab3fc5990b3a080c0f055f7812a56ba42ed5f71b750486a72854910ba1ecc090967f1ae156aead58c60975b1b84365838d175963f6c7e8e76b1f763ec6e45901882a0f62a74d4e90826104474054e9a9d23a42c7fc407080a3a42afcc59b2bf163f674285a91bfd63ee6dd85a91ba963e62cd856d07b963b6c768e9cae2b18d4378971527a963de20684131cdd63d66f296891bf557b62cc859d2bd95c2628497089bcf39ac2cf8de6b1e708e411d8ddcb1e337ac26c8d5ab1df348c69584d91a1963b670285a91cfd582eb058d58b1d73a7473a859f1be163a6b0e8dd4b1cf61cc6325785af0a384ac72c6230dc20d9ab5dc15f2d764df2c71cbb7072a2dbac50d48d3142562ac70c42731b9622e37b988ab1bf083ca3f58dd841a2c02980c59d2601636e6de82351b85635e68f8e41088a391ab06d60d1ae963566898dbd046e36e2c69c1c90616098a6bbcd771a6e06446cc4d9f8406077a6cdcd9b1b3e08dc68858d1904a23548e158cf816a0992c65cdb91b7e0bcc6e158c988061e62c62c3690721630e0f981f71bb962de1e484feb0ff10c42b058779bea16a4713581b8b32166c28b83fab033376c2cf8dfaa5c70dcc97158178a6213fab0ed61d1b716056b2b8dc2858f188c309826105860b1c92257f985ee558abf7c209291d5f8e73b8e6b088a3492bdcc15725795e5616d836f05f55e166af84d91c195cfe6f88e19046e34c2b61cdf11c760bdc6ba56038b32577e04480870be156ae57782ab1531559e33c8e18849716741259301840a07223ffcdd50ffe36f23f7c2db0df208540dd93010fde0bea64ccdc71a46369c06d814f1931540e6f38e7d0b3e39aaa76c599010e127c2f854d785b20caaa5ec42309511f7e10987dea8ff109458054739012304a445c42f08622f922d7d283111616baa1cd06b1d8e08dc83a542d90123112a0ecae105562a2aa07d12121b608dc77753dd8e0e1bb473089fd2bbd4f6e730872ca77b12d49ed538d8c761ba42e595c32691) (q (ReplayFast.packedGroup 6 0x14143cc8d8901fa4df25c8c59b166b134c1ee4b13ac0a38ac74285991d021c9c6589905195d14160a3850494ef03dc0cb99131a1d04162cc81048e2b57e46e541058d424a7200ac003002a040e2cd83dc802b29dc00184810c420f8430d80bb08f22ac42cc859d0b360f640478015020632b200ac59b0006120431083e10c3602ec23c8a7707b2023c27d8d590ae2134cb028ab11baa373c68280d9009a16642ce80151966040e0f098fa802b054c01e84030de24f54b8a88d503ea5aac0398015020a040c41883e70e2a5b32558c59b2b2129de53b800295030dc43a34a778c420f8430d80bb090211e406c804d0092188c37086130b3a166c0bf9605030205ec053836707ba0f642b8807b011a023c210803701fa29bc939826294df134c37085990b3a0724a7e8a6f14ee37acb5581e125c129de53b8e4b1ca607d4b554a6f9a1a35946ad823b14de2ac41b78a8094ef0be4537cb13166a0dc4537493f9d3a559c7444801abf2012430d86210dbe1b842cc805b241248acb6b930f08f613ec28f81148be31064c0d4341990205cc5df40038006359ca9883408a8f1b4c36f805700b614aa2a1c57b0ef50d066c280031ace05ec1a0444180aa515213ac4232cc509ae34e85ec84af16642cd8bc483a7150c73085468007000c0e98e25022e07dc0f98e0d0ffa3792001c5f103a638940a880031b0a03fc1358d2304ae0474400893e84af074c712859d05de0bdc17a8de51c82095c0e6426b8006361407f804f0be239b40e98e2502a2045c01e8d090c36184c2ce80df127e047417782f705ea37943fe831d2c2207347068dfb1ce62504354823100960c9c33c91bf172255245cd844104ea09ac5a9493f81fe013c73681d31c4a054401e85990b361ec43db87bd24ee0ffc4a084031cd60fec2808137064e59fc6fd40038be239b40018a770f6e24fc0e98e2502a200f42ce8dc71c1a351c6f28da70202047417782f5063a58440e68e411bf639cc118825702f2348c3cf8b0e9a8f29dc3db81d31a8e38926e3c1d31c4a045c3fe8de51a8f5a6c6d3400383a638940a880d101ca036406f80e31c1a351c6918dc70006027c6fd8289018d29de2f8880114ed32660ff8bad8512491253bc03d0be239b449f81d31c4a054493b80511bf6074c7128a77063a379417b892a94ef045c37085990d96479418c493f87fe103c20199231cdd17c60e98e2502a2045c01e86e10b321b2c2f88da7020224fc1778319023a1ff43db8e0d0fd229dc6a3804d01ae49dc1ff91e51bf6065c1398d85322e63dc7394a7781da369c08081d31c4a24fc17781170dc21b2c18c85f10b32558c8f28dfb064e361453b99131b8d29de6d3810103a6389449f82ef0be2558c08b86e10d960c642cc91e51bf60c9c6c2805102a204743dc8803068a1ecc3e387fd1c1a1edc01e80e1034e49dc1ff853f1ce239bc0b085150aad24fe6d3810103a638942f88151007a166c49f811d0f6e1fa453b8dc7175a3834070818b031a39c46c28d4708ca5454bb380ed019239ac134802b00a60aec09d92bb24ee19cc50398fe975b074c08b87fd1b4e04047128151127e04743dc88030f6e1f4c2f88599068a6474c838e751ce663d43518b4b8ba62d2a53bc1d31c4a054453b8003320e37ea53bcbad1bca369c08081d31c4a054449f811d0f6e1e8c7068a771a4608dc5874a779c1a2eb46f28da70202074c7128151127e04743dc88030f6e1f4c2f891e914ee08d4c8d4a778b3229dc53c94d5193237ecb3f8e72a3d32eb4311861302fa097a64cc1d31c4a05442e38344975b03dc2ce81cb011606a2587c09701ba02b249fcda703a638942f88151022e00f436986df0dc21b642cc859d0b361b2c17b82f51bca390402387fd0396584497c81cd063a095c706808f1ce608c46fd8d2301ba0144b3287a10f2e54dcc7b8e6b2c3e4c5a2f8c59903ce07ec0fb8e731c1a1a8421285f08687025405641d38686371c0e9879f1b4e24fc6918b0f29f23832587c0dd161e59921a1cda7127e348c1a181d30f3e599c1188b0f1c1a082c07c82d50d4639d249fcda7127e2eb47068c99323604040e987b3023a0bbc17c93811bc932660b4834301e6010c0e987cf02a6051c7378d85084647e49578dfb040e37940be8e41046a59da5d6c343008604040e987b304162eb408e8153028e39bc6c28423255d2eb62ce94d31bca0be4c8d493f9b8e369c49f818d1a8d24fe1a196091ce10d0e01e95ed1bf60144400893f1c1a07ac5d68dc7029e47a413482731a8e59c45d695ed1bf624fc70681eb00a20d0c01e8d23161e3262955c4d30ab147a673691e906864d8a5d6c93f1c1a074c400879f32322eb4587c59d046208dca7d8de4927f074c3e795ed1bf620043cf8b0f1a8e4aac69180952632371c0568231260224fc6f25319961e351c0c68da6a5572c3c6a392ab1b4e05f40c68dc6a5571674a698de503a61ecc72082f902fe369c6e38e5b8202643a587c1d310021ecc02a92ab1bca2c3c6e3814f1cb6010c04f923301fa061c72082f90239396e01e95ed1bf620049558de503d20d0c0288b0f1b8e053c72d82311931396e6f281e901d6082c16594c504d2396c9b6832923e63612955c20b03a61e7c2ce81c929a608c46918badacca369a587c1d30f9e57b46fd8de502fe348c49fc1811c8208ecb3b48019cda) (ReplayFast.packedGroup 6 0x36cb588103a96e5b42036c40324ed00562039276801b04943d996c48003000c558800d0002005474881ef2bda380200ac001001a09e4000810303de048400680032bf200544008dff0b0e01b2400d5ed001913de31186130b3a3774c69938080db01b403481e70b3a57b46ae8d1725c24e040e482ef04625b8a081c121000201b403481e7001a000cafc80150b3a58fc6b8810327020724177823109ee5b8c69744f7801a000413cc1030b3a534caf68df2824300040069641020757b497040018006166cb24800104f239e40818015000657e474080e31d224b146b6803d2a6e2d02081c015000657e40008e8101c60034a74859b2c924b14b1b83dd07b2134c20a87ff0241000600680032bf20054370859d0b361b2c000858702060384b278e112c92534c0c383d9063658ba081c0150002003400195f929d209e43ff81570b36040c1ee84d302432d1cb364103802a000400195f90b365924b1b4001801a000cafc94e904f21ffc00a81570666166c1ee83d909a613ec5a48001100213dc28081032b8a58d2081c7ff02ae134c19988010f261ecc09282ef2c5d000600195f929d209e45a4859b07ba13ec269800d020600540ab8599030e15c4c7296ad1aca2d340008a49130628d451d836f0b8e57b40904b4d8ffe5ee25a4c0032bf200542cc80e301c22cdc7088c9931fa31025a0c7c9034e0052400c03d007e00ec6578d0c8fff57b45d6427984f2000a081c0030b366404081450381fa04fa081ce7d00a6005400195f91d0a038c0ab94e90b3659246b883dd007a134c081400d800657e4a7480150b362d343ff800d1d0a038cb248d7107ba0f6401e84d3082a39f402981038f261eccb588db2801b000c3ff8015169a57e4a74859b0206134c27d800d1c563584071803d07b2105471380530f261eccb588da0801b000c08184fb09a61ffc0068015169a57e4a74859b31f20f6420a88010a063a046b680e30f3204046d645038dc21b2c3938c450b0e58dc6938e77030e59b4723831702020bd45978b491682544c31b850323412006001859b07b21054afc801500a639e44008e76968f04043cc41038206000a400c7270b0e31123ffc6230c2616642ce81e70ffe07e40fd81f503de381c6ef8df50392092cb3947ff83ce16642ce8e3503da0784701400d8ffe005406d8b4d000657e4a74800d1002134c27d96ad1ae1200600a80db0076000cb6b88011cf9003600195f9001a1ffc00a80db00762d34a7482791c4e200602992bc801b1ffc001859b001a2004b248d6c801b1ffc00a8b4d000657e4a748279001a20063938c44801b003473c47ff802a2d3400195f929d21664b1c963f0ffe58dc4008e2f03f6003473c922b2dae147c26995531b1900360fd801501b600ec001859d00a654dc3c987a10f66040c2699769024a5cd400682ef1bd65c1c0564801802a000cafc963f0ffe58dc5a694e90b0e38ac0fd8015000657e4b1c80db01521664b368b471cee48242378800968f04042cd8053168d1ffe3ff8002996707e40f881f71bde590471a4cb1841e49e2657cd152c82346a656c053080a4af2640c0e101b634625e2c157029236325dfd46d075d2eb602980511bf92e6e9638c46972350b46094b4d82ae2d2e0aa8e2e968b079c92292e0966f038cb284b35998e171c6624b33988a202459b4b139d2259f473e4af38d461e02537c74f0f0106f62cc8b4516962bca00aca6f0006005469c859b2b2257e40de87ff8b3659220decdd51b9610446ac81bd1a26037c3ff8b1302a2054c6df95831b9d2c4e5898db9193236ec0288dd503ea00fc2cd87930f66366459a95168fff372c0de8d1301be37542088b131b7207d401f861b0c46184c3ff86a931aa09844878d131ab23664b3287a116661e5a0decd59037a2cce0a996051b9d06f602a859b0b3a012404f803701fa35646e58dd5162636e40fa8b3301ca36f464c8dbb03562d345c8811d0f6e1f4c0de823129e52e46177981d23e92d3636f86e102292cce59980550b361674024809f006e03f46ac8dd51b9610445898db903ea2d1e1ee84d30f312cce2cd805332023722589cdd5162636fcafc859b2c0a373c3938b332c921ff2599c61b0c261ffc3548c5c96273754afc8dcb082216742cd8207270259040e482ef0616356401e96051b9e054c58994d307ba0f646de84d3082a2d1c07281f91b92014c55b4b13807a08c420886230c26344c13180df2a4205e45d68dba95ef083c9004af5aace3a72579c599169a2d1213bc61b0c2616642f698dd0d550056001801504ee29be001859b2b9a0f6238ac3890391171631c837125e909de2cc8451241237242298714802b000c00a827704f2372213bc0032bf2000c558817b02fe02ec13c8d690c42186c23c827701b20134024859b1a4a02541ec807b011e107c73c815303024c3c6d498e501fa0f7426985712a2e29bc3db82310f4602b213cc59b320109de2cd99011ced005600180150e2a05ec55895f91d0a101c31083e10c3602ec23c86230b322c4c72f8277320e63f46ff82a704f22bd213bce5f1d0a02ec30d86230c2616643548e11054609dc5798af50b8a2bda589cd6b0c42186c05d84790dc216642ce86cb1626228cc7e94f91c561ff46f4831905ee2cca589ce85009a02ec30d86130d523844b3081f91626581474081531722)))) (q (q (ReplayFast.packedGroup 6 0x8d475981871ff50ade15b8291009a3c3c0288fe3052e032c308954d1216243c2d789170ee61c7448891ff0b9640722d7c05100a616ba15bc0511fc60a448f28fdb009a3c3c1448feb04d2032c30b800500be018c6c88d8f0ce65dd4a798eb3046e0ada148c0511fc6013478782891fd6032c30b954d1b22363c2da901d05225dd484d94f31fb63acc11b89070b6f167c1fcd00905331054c084291aa9a01447f185b5203a013478782891fd626ec33c81e3a02603b44c140cb809a3c3c0288fe32a9a36446c780cb011203ac076901303c60a4c14b8299018640143149695260e4074354954b08e22da41d28a6283c7013478780cb01da404c0738eb301d63fac04380511fc655340ee81e32a4a06c42db85b51fb6098480e86a9046e11c448740cb809a3c3c0288fe32a9a36446c78a4901960a440d883f903b928ee02e800b0012001c002805f05f22044a8d4471947619e47f543f9aa9a01447f183f90b6a40746c8804d1e1e2924065847108c6404c0ff8feb0d5219e44dd43f9aa9a01447f18a491b22013478780cb1b1e513c14840cb819600bc01680a3014a47f4c0483f89493013478780511fc655346c88d8f05265cf414880c8947f0a241694a3b8ce601447f1804d1e1e0a240ff8b749307105c252c46309492176ab787d5aa225a6a27bcaef09530e7c56b449d8af656fa23ec2f71f391106a488bae80d70ce49b7406783ae01ac033817f1af1095e00083c92c1909462308a3a80cf01ac0c1806b03ae019c00083c90dbe1b842ce811504a2095c6ac8d3901fe036406b8dcb1b7a534c08299071b7263a46dd81871b860be408e95112d11095e0bf806a84a3010c2ce859b088101ae0eb806700020f2436f86230c261b2c03580dd093a13dc128825708fa383c6de8d7f1c261424c30817b0302357cbc2826301fe55740558ab288fb13dc24e825104ae075c068800107921664082847d320e479c6bc8dcf1baa63ec6e4850919c258741259641031111f627b8105093a094412b81d7320e11f4254885d1b7d12a6c83810504a2095c254817b0fa921762cc8dcf1baa63ec3938b96895305ec3fe447db20e217423e927284a31b4c36f82510a5511f6c838105011a058cb0c87fd04ae1f544c1800107921b7c37086cb1b1a364c6aa8d7b1b0212a423e49838dbe00041e486cb09fe260c51f8a491c060c9c71a4a49826a330251fc00131e213647308d712c6a167c67149839c5e0c9c70047d58dbe00041e486cb09fe166451f98f1130653943ea8e90947f1b8436583190b322df45bf8b09149257d24c1c00109b23984b1a8b8689ef127403580dd01a6037c0eb80d100020f2436f86e10d96372c6c48d4b1c223a0464c8dff23ce38ac19381a902c613fc6b587fd063213646f482f71611127624e806b01be075c27b8dca8fab167c5c7449d81a260dc24e44f782d613da254c0010792167cc0c8a3f064e35ea24ec42300d6037406981d701a234e46de849d08ca12a43518dd6893b075c6e84251882e5862035c06b1a4a34b46878d1101a206640cb8d211a162d042378d27019a03941468d1880d709440eb8d13093a342c0358d2701ca346464c8d170faa3434687800107921b7c37086cb02d205ac3fe8d1b31de13fc68a831905ee59723eac1d71a2613de06881a880d734b40eb8d13093a342c128806b08ca343c68680ff07c200041e486d30dbe1b2cb9196b7084a63bc69584ff0a5634bc2848cbf2a25127606c8d2703ae344c53b8d1084a3075c0bd8d1283af036c0eb8d1103ae036c27b80d51a16593c128818f1a41094614697671a59075e27b80e301a2075c59b809f1b5628d40c78e5e83af13dcc8380d51306075c5a68d49000213dc0828d4f0b3a534c69d859f1a7a16a424e820b0b3a534c37086cb1aa21a8c12894e6893b35346a785991a821c9c67d41d788461274aab4069835601ac03487db0faa21c40eb96890672178a24ec00101aa260c5a68d49077213dc0828d4f0b3a534c69d859f008601ac068861b0c42114423f8c8100ae127421196af02c2134c04883d503fe206c69e88272d51127602189830b3a13dca6980d51a762d34640805708a2352400081051a9e167c03580d107921b7c37086cb1a9a12745a48d3d03fe57b40488d4102b611f46994b4980020ee42cf96a910521f3c40e968907aa0bbc26984d9242234ca24ec9830b3a13dca6980d51a762d342288d49000204146a7859f0c461b842cc849d169257b41288d3d1a8a0d9cb5485a910522ebc3e7968906da5d0a5a4c0d51306353400084f7020a353c2ce94d31a76167c1e486df0dc21b2c6a0847d1691320622880d51a92000427b81051a9e167c36986df1a6a32042118d4d0a5614240d28cde9903035469a800109ee04146a7859f0b3232046a696190a1233842d499071a79320606a8d350002167c27b806901a21664c838d3d2d5216a44178a4f0fb64a94a878d40969b13dc06a8983082e57cc3518d509693060c6994b4188c628ea524c0010792379c2d498189307027c27b8983250128ee2cc859b2339260e04f8465130528d614680c6930713dc06889831b5d041621281049307063c063828d1cc920061dc83e487a300441e844f781c2038c69f8c811c22582470a427983ce07e40fd81f509ee381a135c59904d5000e07081a68003000cb0280008243) (q (ReplayFast.packedGroup 6 0x3e0c3968fd905b20b7c05581470a6e0ade0279352856b006c96b41e3935e258c21f85d3135601ac03e80830946159422d82b5056e4ba40f1456592c626ac00d806b02721594a0f88cf234a4adc4a880210d8e25da2b2c045009228c44fd84c1302e25f215ac06b00fe011c040845b056e244c4fd81bb09060d2c15a90c4856f174c035941f11ae235446792d10fda469495b88f906e646f44a882b705b2482a22dc93112864adc911941e887f10fc035875300fa020404192e90bee12ac3bf804300923bd48c28445233110fe00d8963135e01ac2b688ff12ae1b1c4bf8021126e0846a4695812b49008617184e0803726bc31b89630dd601ac38385910e6a006c010855b085e1594458853111da10fc4f8845b0cb24adc8e58a4311ca238c52586650c822274440873b04221ca431485c70b3228f2476c07f010626bc4b185651162155c25f85310c6e1bac0358707010223b439488c7118222fc968878d234a168c9a48a4b0dfa267c51e859929221c7c2fb895b25d21b1c481898503764f9c49c499fa50601aa476c5c30b8e524451e48b18dd601ac022804911da27c44cf9349277a233c50991a5097e13fc36489ef147a4934458895a93df01fc00e83f52739267e0358045009210bc3838a4b0dfa13fc25686e30aba21b447387590726256c363899f130923b60228049085e19648e59395149627e45094565885e258c035856511da27d4298853713de196424192b711ca23844738805247e1e3c22c8561031a474a4f7c045009227ec4f789f98dfa4bea4fac8ed00d6258c2b2897d0ae227ea4bed1bb238e4ada476c56500d626bc4b1870700fe0114024808311da25f41c9875911ca238c47092d1110248fc99784ad13f2170c2e389f509fe29242ab49f58dfa27124bec9f512fa4b3c035497d91da01ac4d789630aca1c1c3ac88e511c623849688881247e4cbc99884ad13f2170c2e3897d136927e6375804500925234394853109fe04e437e894292fb01aca48897d0d8e25524fac9f5045201ac4d789630dd61c1c03f80450092020c47188e1110248fc99784ad06d21b3c27f85310aae1ca42e185c7149127d6476856500d626bc4b186eb0e0e01fc022804901064a0c4da899f0d9e1b8c17184ff0a62155ca4885c30e52231c968948d1251267e8b88387138923b603589af12c623b42b2899f25d215c4489499f83c62432476c6370c9a174c2479575315d078e0f18a5e8acb01ac4d7863712c61bac38380810106472c9a192272afa516c94183930aca23e447692e90bee27e2476c96300d623f447586c7141e23b247cc9f525d223e22b2c06b244e472c2b2806b291625422b2c9af00d618dc4b187070dd6516c91392832686267c5318a5106e21592531c393141d2946035948b1289283e4b1806b04520da43678a0f0b862926a4889b492c726bc035857114ca4f5446791a52916258a516c6bd24e1283e383804500921ba4a0f88d5119e22049318729256614c427f84ad098212fc9978a0e943b123cae149f9943a524462a49e38b224ae24edc4b5271650623c8c239217901ae0358791139926ee29b870b0e59260e317874a8f23011402189830f220dac0c447918ada26ec3c889a513b605cc4b649dba3c6276c43688d9295626324edc56112ce10bc4b949bb8ae227124c1c07f00fa06a24b3d28d0c1a62f248bc63b2151241e0cb8fd491ef1114b81479180fe011402480830f2251c436486d50e3a155c27f47918752011402494a50d9e1e44418c6e309fd1e4636b9247075208a4337807f00fa006c04080830aae15ec28980c92f3e0a8c8d488e90d3e17da34ad02918d63f322dbc62f190916be31e8733085e601c119879080d726f403583f712da04bc4a344718e12172c985406b80d60fde041807f010201f44cb40cb870a032a035c5af070e27142d78387139a19bc1d482290036007c01080810106616ca33806b0af215dc23883f70f025e7c15181e10d3e23a2035c9cd0752531c03545afaf7a2732035d42d128e2694494806b1379129637495d088e301f400d829087f3255c49b833914590ade4a889f9067224c215ac96712860ce453242918af2032212dd8d9243909661e791bc83c70e3c065c21f0c8a59ba030c05900aa189c30e82a680bf0ee403996b31062134ca8e83e480bb55341fc81e3202601447f180610196017c84d8fdb00ba3acc22288f713b608dc2cf8feb0d2a40720f1c0511fc60184065805f21363f6c02e8eb32a9a105c34d869330223fac80e9009046e167c483405f809a3c3caa681e300c2017475980511fc6553484d80651fb640742388a5113c6167c02f98112011018602e8eb3019601447f1954d0c86019480e8061082e017c809847113c501860658643009a3c3caa698112012018480980ed09490186aa680511fc6032c3218065203a01747598471088a278a02ec05d0196013478780511fc65534b1e84632026018412c86431fb6019480e84710b6e2942032c20308365a5a030c04d29e63c3a02fc417082a404c222900880bb013478780511fc60a5c80282891fd609a402e805f00c2019414891e51fb60adc118825b1ff6097415a82f91ed605dc7e2818f1fa9096e15b80cb04b63acc118804d1e1e01447f182891fd609a400280632b5d0ade0288fe3052247947ed804d1e1e0a247f582b7046e) (ReplayFast.packedGroup 6 0x24a402489cd010201fc1a7847d135e26f400f85c309ae25b40ef869f0d2210fc021804725e1077e00f85c3059e251c979937f2b49007e4d784e10036007c04081df088626d20efc01b1236007c04085a703be0df2270c01b1236007c040871b03be26d41bec94706720df226bc6350036246ca32801b0736246a23ec07d1389110e0ee92da887f23c4c68990a86fb0744859427b8a6e453203ec27b106a24a403e827b00fe011c04082ef087e0df486882f7069e44d21bec2ef00fa01fc040837c887f0bbc03e827b00fe01140408f9f06fb0d3c167c4e109ad020e88a8ed90476430203ec27b06fa006c03e8043008e02043ba883505a6097404080830bee006c48d89af125223c44de89b90ba60b3a13dc38d04f50e7632e80bf28c509ee1c3837d0036007c040808303ba09ec38d97db0bee0eac443427b870e02041b5837d010617cc1ce86410eea198435382a90036246c4da896d128e086413d439d86d60e3c4de89af04fe006c48d89af125223c43ef89b887171be4a3a42b5856a44cc17c8f96859f006c03e8047010208c415581bb059e42fa1bec04913990b7ebe0921b25d9090632086610d4d01264de87070482239444b801b00fa020402482d3071610fc32d8047137226bc31685d30cfa0aac47882df2faa48dc494896d06d6110a120c241087d078e17a8f86819704e48e84049809227141ce81e300fe011402180470102032c1b58235047220d47558929069e0bd476440cb935e078c21f807f00fa020404189bd0e0e0df4494834f0376110c4b683870ae2032c4cb439d83c60e741b5883508fa08c400d807f008a011c04090e9135e0d3c0dd90b705ea3e02270c045008e0bcc17a8f8889af011402390cd05f23e6223ec39d06d620d4494439d80920e744e2444385b654121cec39d03c608c400d804721d224a44d781bb21721d3c860439d87160df61c6883483c701241be89c50c82078c28288f083c710fc1ce837d0092271441a807f00fa02040418929135e26f416d85910dd61c1cc2888e10ae2265cbcb81e286fb01241be89c4871701244e2437d871e23c216fc01b00fa02041c582d32fa90ad6179847c84db0d2c27e4241a4aa251a024c01b0092090446791a5123e49544a6424180920904be986e913cd012602488d7283e007452a404980fa020c12086730956010c4d5848f0e861d4c3bb8eef009245fc221804721b63a1c32682b50c5e1cd400d8897113a19ec340859f14aa248c13684fc856b123c317801b11ca238444b878d0d0200743a582a906d65f5449182ab120909061208c5d0dd21c1c00d89250cb626349df9348848310fc1be88f109ae090449d91c3119e469492a895e848309041b989288483084c32d898d056a1cd49798b5311ae10bc9688241088646f416f893284834bcc46b87e1131a084c31d8241037624a226bc01b12360df44c680210c76196c2708905130e084c1b884d689c30ad41be898d0042138447886f10b2218ec94289450ada1c4c1d191af12fd138600d892111f628142e2897888b71c1c396437d808a011c22d813909c20df48e844e188b613844b6898d0c76006c4d792f5123513861b5883488b7263431d84e1087e116ca3289288a0b59bc111896c88b7116c4b644e1803613841ce891a89c3190c00d84e125a62462270c3a3128d135e1ce8756856b0ad44a3445b8c864b4a15ac01b056a246a21fc01b12350ad615a925487f30b644f143f7a4e20d2e91197d280d70f3c03542fda3b6469443e42fb9ef63ea42c38fae856b488c9c9898c83c715bc4d2406ba3864b2c8de4039809e141200ec6f12691006e00e801b0072078c03589bd056a0bec4a28215297e235c4a692d10b221cd4acd92a726c25d8c4aa85c312c252444a842fb856a006c0f180390042249c0dd870f12990ad603589bd0d8e0ad401c89bd00d61c1c00d85910e6a078c49491c306e60ce416c98408037078c0358039137a1ba4383801b0e6a01fc024808105f6235444083f7069628144af893b06720dcc39687ed06720b6426b82fd09b2388a1fbc9bd00360084502895f025e261a17dc03903c618f44de86e90e8e0dac41a803903c6470c49441e391e24ba44dc801d007226f44d793b7131900e601c898c819701fc0228047010615647308f85219e0bd48634039938a26bc4de801d079e020403f834d00fa00e44a3812f019608c416a81e3067224a415ac02112d9078e02180470092430c76d82372211032e03583cf0086011c09780cb0c9a5ed447882a9043e191413040cb9312032c4864039a5d223c400e808100fe0d34022804700720e341894039879e020403f834d1252011c02481bb21860ce44a3401d87ee006e00d8963135e01ac4a686c712e60084497857113d618d416c83390dd6537c3a288f511aa4ba4440976d13c1006e2b889af12c610fc2e385c303c6006c00e806b00422c0c4b0401d827201fc0228049010652442ab84ff0dc6138200dc01b087e26bc4b181e3056a507c46791a500724ba400e82df8ada24da01cc5d3292601aa00ec963135626bc21f801b00d61c1ca0f88d50fda171c2e186eb003a5244484896103760dcc19c82d905f50076040807f0696507c46a88810bb61764375801d027e0b7c01c856d07f10b7e47591b511f900e60dd941f11aa22043758045008600e402394df1d92))) (q (ReplayFast.packedGroup 6 0xeecc73434b869660021ddc3bb07ce12fc256856d1872313c37893c12bba4d0463c43e78ae22fdc2b68571095a0f9c436932f18750f9e25f857111ce30b438887590eaa4a0c324857118b20e4c36a86e30ae2603495889e706d10eee2b6857110a212b437184bf15f61c1c27184e90daa134c57e88e311c2239c42a8881247e1e3c57f85370b16143425983bb07ce062c42043e787ce4acc2e38cec896746ac25943bb8e0e2bfc29b85890a1614341f084030776329c67786690b76170c39483e78dd633b21ddc89307760f9c414877b0f6654a47d84aff99d64cbc6434afd8e0e2bf491887590cb60e4c57f94a517be1b1c5c64afd8e0e1d543ac865b07262dfc57e94a517152dfe38387550c0a1d6429b89fd0aba21cc434858b10aa064c2864afb99ba31ec997886d11ce137cbf883930cb62beca528bd10d8e2e22428c56d097e2dfc610856d10a21ba4470878d27aa4d2463e48518dd21c1c2568b8510a21d5446794e2970b15b4618485190a21ba438385370a1a4eec3ac81930b152dfe3748707095a4f025bec2372ccd2dde105820704b9204632086610eea1a92005c1012ff1001e0058009000e0014408951a96eb0c5417281dc96a703fc9564b4d81a659925a4c03b01ba49da59bc0df2da12bc61b395650dc20bac50944a595c6174c3168673166e2bb43c08b4915b612945788aee894b4cec2528ade96935e34b9b4b3795c6174c2b88add31162b62243c0e30e5a1ca424393de8c03181430098a6961f5b3c09f47a7ada611143d34b0997e60aac56c4b03b0ae137a3adc4df0eb21d6c43694a892cb00f40a780e10f1121e620b84632e410d5e362835689bf137c473887917021d6243cc57111ce52c446c87590eb621e435885f90e8a2e7226fc4b111ce1d64358875b0c0a1574434884b2ff6181c43c8ce929622dc44b284df17252ace23a84252ae12a0621284aa94ef1bacad8872e8b6716cc8f24a6585565eb225cc7370971112601d80410891298e87090d70b5242d2528c03f007a294252fc03b007e010486a97551dd529569ba91fb05d626aa224c48f0891294642587ed2ff61b1417f4a4b8076010431d94b294932e841b78b149487081ca704a3d81ba07ac95f8b0e947759dc17c87d3146b1edc00f401b80362e12518c01b2f1d284e00d945c845f006c1174a0f8036607a502c01b2fed27ee00d923c93f3006c95749f580365c724f8c01b2e4d27be00d92a493d7006c8f049e780364f3a4f1c01b2799278600d923a939b006ca2c49c580364c4a4dec01b262d26e600d930e936b006c95a48a1803622824d7c01b236526ae00d92508a5b006c29649a5803648ca266c01b0999267e00d91f8806f006c01b4091803602424cbc239046a3a9202fc40100bd2636773823721a12626ad28921117d23c639e986c858b08a43a0979f054e0a7c05282c50d3222b437088f0930f0dfc18a49858dbe1b5436d86cd2be1204601e881092ff131cbc447dd8dee1f724bcc631289901b6029806c92ef1cdc5bb48b182d222c24b9c36f178125b63718ca88b4300fc2d0450f8062143a4b1c73730f92586379983e835701440d549298c4a24a221fc485087d12a61d384a88fdf0db43f7495f8dea5e524adc63d150116b637485ac803f051c00f495782024ab2400c4011001255610196e680fb10e403e495181d628d24a6c23b147509063ba8240928f0224a7644c989925eca4a2c5791799250e09c93f8927704e49f34939827255ea18ac13906290c6e09c831a862f04e418b470382721c0a02ec04f00b924de2bb9388926704e4b0747dd8eea567a3c5c4070fb906ae0d5878a92631c24ae3492f8e6e515a494c619271d249e09c9786924b1c7ca3548838e665d2a37cc6f9110522ae37a88aa92471cdcc0949218dde564a48fc6ef2911246e375958492330104b5949138272569a057c01b084e083495a401f81fe0472008c4452a461e8405780050022007a036c0e300d9138622284e0921b42bc8ba81951ec124263118368920b1834305873709622ddcc524903835223e2243c15702aa1cb205ec42d090e02f422c48ff8e0e56dcc4748fda01a114c80948fb80ee01d40d448f980b601548508f3108a6426247ad1df2b2e4b2245bd331267a22da478c2852e3123b60d5885c863304e418c48eb8a2a504a458d631035122a607491e690fb057c09d81410a42044a2f5c5eb22f120d611c8b0e8fbf006cb6547959dc63bd43938ef08eaf167c26c8b388e1f0ee420083d48cfb00ec06f87948bb3102402080e302aa1e4a2e2c03b01a61e222b2c0db01c63bba282c0530a7a14ccb0944e181b65b4226bc70b0a6e4ec223ec64f112e20142429486888722043fb870d0672569419585c32fa110fe216864f08a90df6247933124c621cc433434f83ee05445a342cf85b20ce41c5408182720b9c18d407f9cc250b42998bce80fb08ac06280a6808f123c2428bc2808b203494b886d11b6158c2fe874a80431bcc9ae97a4803f010422284092721006e010801f0036246c4b6804500fe02041a64045928e11f44d78045008e0c4c1b5929125d50086010801e8093064475040438dea5f4a00fc01b1236012400f82ab055224a403e8043008e2714478862f04ba61c41c1896c83bf0e0c12e401f803e26e2024c929003e006c4dc891b128e26f445489ae803f) (q (ReplayFast.packedGroup 6 0x45844ab87b910064aec9908344800b1e7c00280ac85671e047d6427184e20acc83e93d7208a063c89d914f075e1d9c8a942b39ae60acc1c6827127ae04b417784d30ce616ec3c090b08b7707dc2dd8e01064a0c9c0c58191206e41447918d7b852e0eaa6b9c2b3071a09c49eb86730f0242c4339838d0f0204b409c82ef09a6408474e8e9f263e419c0c79177233e0eac1d78769052e044c6bd8d72856709c409682ef09a619cc49c82b320fa3e5c070814f024a1ecc3e381a71c4e3fdc0c590449c4f4aec09d914b10a2161c8a242b3856609c4a0186e3025a04e417784d30ce606242b88a450f0235ca707c7b30bb135ce0fb82a917be43fc8f7805101c205547db8125168e1ecc3e381a7092a4662522d5f3148a205621184fe856709c40fb94030dae04b418993d705de134c339920f2a4a15c42b682b30296205470095290f72200c1a2878106ee1db414b818915ea038406b8f3295eb0aa4339803907fe57cc5ef818b23dd20560968f7d0b77062c7ba42b3a80604b4189920f0dae47940fb893927ae0bbc26982b302a2380409287b910060d142dd86730ae215b41bb87812786408428f814286ef1c340df9873176a2ea4abe8ba08567483c36b91e50b761b8c0968f6d2a3e0a64a21427184e206040968f9709a644cc711817f1fee3b8411c80dd1a66025c822427183020ddc138812d0626479440a84d3025a5494134817f052e2bd40fb82a90ce615c43c08dff17be3bd404b95af2a521edc3d182b3007208e4b68848d22bd2bd60fb8f9d1d5e3bf411c95f6902b052c0fb812d05de134c33988152a521ee440185711c020d14c3c8e2a902b2bd47d0437784e20ddc0c084d3027204b49eb881502a20bbc09287b70fd200f40fb83131c4654947fe8269052e3c4402680d724ee542c0bf8eb4902b35c46b98e0f1ed90dde0fb82711c4e134c0a882ef024a1ee440a88031c020d140c083769c5761cc3bc83a522ed0dde09682ef0ce60c4c71191e51ffa0ddc712929a86ef19cc0df83770e861de48104e27825a3db47d08e131dfa066c7ba4e2382ba24e409d427184e219cc71291529bff03dc42881a884e309c46ff80ff055236441779563064e4414708c6731c4937fe096827115ea3e849eb812d075e3edc3b38fb295eb06647ba4271a7ae04b41388f971eda05740968f8b1ae635c41548e131dfa09cc57a8fa1028204ec71183ae95eb0e4c191829d159d09c66ff93d705522bd47fb90ed1c2209c41c98e13053a0e5c56b4e1382ba5b1a57acdff0ce6384c57a90211c4b15c43c04af585522bd2711c71d05ce5262709d3d70ce6388c19183af1c25388e3bf910495eb057457a813b071a24e257ac73d027219cc0ae814102761c74c4e929f0f02044c57a91989c271dfc8bb4e11827238d471b913b1fee383e0ae83af028204ec38e81129bff0aa46c882ef09a638047fb815d1c6a19cc6ff91529c1b1e843da81229c030544ab081249bff04e409d814105ce1314478877e9bfb106428b8dfb82c2155a6f3c509143537960b596d49b93134cb6b4dc788125bba3d3c40907721e9a6ddc7670ef50c2609c83090dc9369e27c83de9b430934be34d919b1e36440fc81eb21d936466c790e303de44326c7c1ed03f607dc8724d85a1de07ac887451d8a3a26126bfc51b130909f60268453080609f26bdc851027535b614481ff03b9359e29b94189aab12c49ee4d4f85d625b26a6cc5d091e12246364d4b8e3e14aa5e7c33903a22f3a19ec33d065a05343964d478b26172c4c44d458ba662826a0cfbf2052064478d4d3f87422b5a69ecd3d0336063c0cc8f029a7b1a540c6818b1e11241e69e890703163c3a14ac29527a534f681789071e6134ee2478a829a6b07ac0fb8fdc9a6760840564d2782a21e62692cf3f08a64472691c1f303ee43024c6c4090021020e0418ecf13193486336857b0eb9343e241858910ee21d4440923f2f8a1cb2685c60130a5342631e82130e6610c432e8d09113a21ac46b932b0d6a514a684c6c10d665752682c1d10b5933be20e84aa99db12d48ee4ceb82d203dc3ef4ce78c9a339a674c66b28f1339e10a83712b69338e20e954099c307ec01e81512a6d337e310861b08f1337601e964c998b5c94ac8428b81d254ec237979c802f1f5c4138016848706b4145842121365ad41214cc18a1203fca894cbf82d61542483c18d120d32de78b902503223eea0d9c1b303c132be76f844522852ab62418aac9953161c82f4aab891e2aaa642c0eb012132067bf8f7703163dba63ed07f229a161c8a34c7b9f5a3dfc2c38fb098f305ccc1e947698d70164101809097bb0854bbf47918f2208d411d8ed68f231e447664bdbaa56465a5e1cce717862f6a555c48515552ef68ab8f9b09b2458a5ddc23b0b3e2a3a5dcc047177a2f72023c047177612245dc4bdfa07a417c33c906697a308dc7724bcf8e260caa5e6c4ed305d2f0e0b98bc1a05e3f140c88f20972f0a54984862897270ba418a4b8f8bfa1ad42ae4b8d891e533a46fc6f506de237a5c5c2e503912e2626388f0970b07dc95e48d18b1a23443a54b7f8cae615257fd3fd0b112bf637693da95f702fc65b49e7a3ae4ce2473c3390e1a1cb2449c631091e1a12428c08d27f521060c381810a173b1c8498445214913a6104820f063112ce1c4940287cf18ecac793308777) (ReplayFast.packedGroup 6 0xa8c0c082a30ce638442b88389008e0dac00993d7025a043c1d5929b0bd9043e17784d3021d0c1e5848a8285630aac575410f8ce64c6cad583ad0952202c89e8fa30dd207dcbaf8e00808f0a8c1c48013008e4f5c7088571025a0bbc26986730f720b5c36b82e7060e4aec2b6818706ee19bc3b68393291e021c54082a9089e0ac4a1c8c81281e043c5be8d3b091e556475b47b98026011c09686730f710dde40598e706ee1c1c5b68b612afa2d62405d8e718c62a545d98ce716d51ee621384e90bed19d6b4983190c1f17b43358e6a87df5afc3d043bba116414c0c68f4e854704b4189867300260824a47804684573fe482381971e89070e82f90a503164052023c673002638442b693d70ae204b402386e3097e0c64a01836b07120eec0c38e65097e1b5433783ef0afe01f42f686d524d2070c29640478ce6004c2b68571025a510c1e4969306260dac1c48d73025a004c708857127ae15b4339944315625a4c1898389030e0a8c323831905ca1b5c16b86dd05de19bc1f7876d072639b4154822b00fa1ee4314857f039e5b84215852b02620dac9098047089f0dac55e8a7f282a2a2a023c67309420aa4319940f0cea011c10a835510164a5c44e860f089e4aa45b642a38ce6191cb49831306d60f246b982a30cd617b2151d69306321b741518e6d8bda39ae36b8421301a27c41de93a10b810a8e154822b0f725cf41d782a29ccb4c6c7328a8315160f9c5444e658ce60aac5848ae107ce2b7a6b9c67310064c6c317874b11ae20e47328a831ae62a2a732c67305562c245708d73891e5c7a1a2c1512abe0d1257acef91ee206447b247b984564c941504271891e12146004013855204b417784d304e2004c7088bdf15ea35cc33c8fad1dde040406e81230f6e1e8c3dc96650616503a6b9c2ef1dea3edc06e810102461edc3d19665106a08dc870830b22d12bd60bf8af49a7703945be8039056234ec5464b7d891a12545f64af5802609c4154812d05de35cc70891ef01c22f7c57a8189061613b45be867903f23eb4777917f281e053c7324af5802638448f784d3025a09c473586791f5a3a3474481f901c204e457a901510fa465a735d1ef05522f7c74e813903163a7c810887d233d3996003840d19b938ae0c88fc09c1b06cc8f2831a9ae715c46b9801304e20aa409682ef0ce61e048f780e103122f7c1858b7d0cf207e47d68eef232a503c0a78e0c96fb3bd47db8e5b0f6e1e8c5be90e09c1b104c0038cdc9ae7004c13882a9025a04e417784d31c2247bc5ef8e2b1c1a35ca715c0e10cf207e47d69195007a053c72d84130f662d1c0bc84eb21fe063cb38829722d938368f78fb71d3a043c5ed8e9f10f935ce0c5902091e7016471540139cca06046b9812d0ce609c4732838d11e61e047068f7f06160aa417784d3301642c40fc8f3520d63b1ca1c80d7012a02b43d087b50fa2004c0914e0d81c219cc1388e65071a23cc3c0830b071204b417784d3030e602c706803d029e04943db84ed263e07e42759277081a3d440c690549c1b39b42768fa51f12389c75848f39cd603b406886731cca061c138830b071a0bbc26988f3007a39c43c08e0d03f213ac81990ab08262ada706d03120d23b147998101046e38345a64e7191e600f473580ed01a219cc732818704e20c2c1c682ef09a6053c09287b70f461e0498f81f909d649dc2098ef121ba2df483148f39cca0e34096867311e639ac07680d10ce604b4732818704e20c2c1c68e6d0f0207e47bb8eb11f623e24275803b16fa39be0ab8413257d39b67ba818d1df939ae735954304e139ae33984aa826f03fc09b4e659cca03dc8f382709ccb04b46b981889cbf1b5494783ba9c8340840c88f629c6f3d7c0c8901c9c5727c401b81ad063535ce33982712a8657ca2ddc1b5016a14b2159d6b92e5109c6096813905de134c33982710cf20acc2dd817f0302500c37187231f2a410476e912d0202383441a45bb856609c433c86730b7638948a345bb8ae20acc13881f9025a0bbc3398d73094216ec22887e720fe3e647719047029e00f472d87b10f6e1ea43d180152cce450415588792a1a3d12713c59f046e2a3a00ac0530029200e54682ab15c5043e0a78125021e000a006c14f001916ee07080dd1d7d0ace138812d02720bbc26986730566054409287b70f4616ec2b8817f0302500c37187230f021ee633c82a91dde458441a8bde8b7716ec13886730ae21ee43c091ec8f7315b42b884d30566054417781250f72200c2dd827103f24f5c339885109421f9c700834506ee1c9c99d96bd215535ce0968139030e29143719402856716ec1388679025a04e433985711ae60604a0186e305661c8e07b87229ae719cc479c7811efd205614b95248e4712ac67788148cef104cb3545bb84e207e433b93d705de134c07081550b760dac1c683891ae600f40928e010f721ecc40183450e4617743c9896f138e61a44794d7384e216ec1c68679025a19cc3c08fad1eee12840c68eff08ca3ed22ddc15501c2068413881f90cf204b409c82ef09a619cca0186e30b7635cc0c48a4503163dca6b9c12500721ee42ee96ea8b77500c37181a104e207e433c82a9025a04e433981890ae229142dd8fc1202a063c80990010ece1dda2ddc673027204b4a0186e303420624522893902aa0bbc7128bdf1f5a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4f5c1d543d79c22011c00983ad9e7e40f40cb8fec85673844023801305650a8e83a818b1fd909f62c3800c849f161c8914047849e53e4127820b000e04b4339804701d65e44169838903120a2402a856d025a0eb412a85bb09ce510a023c047049e04b413e830b031109f613e824f025a19cc18d83892fc109f6023824f025a0c040c440cb805e5642023ce11049e082c003856d002604b409c84d30ce6061c9c19221075a02d43719443148a183c1e486e30dc21b5c36e867304164e0c12a824704625d54065922104fa0d3414c808d02be14ac9d796b51c1a18a4b9d82a30c9215f40238bdb2f6a2f0a1dfce6b15e90eb60c39755063509f6370873d2706488405a824704aa19bc31483bf2d6a01ec4f8424f8ce604e409683ad0302500c3718723000e510c36b831316fa03d40bf856d0ae20bbc269982305a6093c13482990f025a4c9d78c811c1a0f5c273849709663ac47d88fad1dfe3e647d38fb71f1a00ec0ac827c89cf1b8436e8055050a27d4a7744b3896613ac24b844e896705440a9914c892f12343ca8eef092e3112246c0df01a63d62227c03d2c950eb6003812d027219cc1d68ce32a8213fc04786e309665e8a1d6c673025a113c1d6818887df07ec33b43d79c1a0f5c88281ed22a50eb60038e110ce604b422793d70ada0bbc2698389059a17bc246979130920a340f3820d075a0b9c1f78f7f1eee063c7d143ef87de1594273905f031e45b2273c14f024a1ecc3db803d0276139c2079277007201447f244e7a032191c88043ef807a4294855906f2066480c1f78051156d1236246905f214a06347ac448d9ae613ac5588673059a09a42f782ef09a600f4584814f024a1edc3d18e650792139c000848d24ee079c16a808910160ebc486858300fa19d498f81fb0bbe31f4622480b85de053c09287b709d600f493b87b30ce619bc405929b0eda4a7436b931f063207ec0bc91e521dd202e09c8287101604ec0a082e711e1202e81c81ed15a11236207848d1eba5c0c77847e7a0563cb40cb8fd08d073f0c0c9904c889f061cbaa831287df037c0718ec687a319cc22783458d063112091c151029e051c7e540078ce6001c21188510956021c1a680070ce6108c25580ed01a201d40439541094204e409684e30e462144276801305de134c7128123128e202c2fa96dd1bfa145470d871f0cd252644fa8ab2824744ac83a910f22363e4c27581fb029e0104206964a800f001c1f78123041e5002091c3450ce615c43c0800702fe13b4009812d05de134c7c98ed917be040409187b70f4620841e891208baf0d4c5dc43ef800e05fc0c084ed002604b41a28e11222a4484887911b1f263b6481e895701be11140814345801e001e269812d002619cc003952d0ae21e041a28f9305de41d40a781250f6600f41f785d7225644842ecc64721cd175e0b6820106990fbe83a80e322410f5e2ef85d70b9e33ea1a1ceef06863d621a2c12d07de0e245be96df000d0a8e7bf906b20de420c51d8fd6800f0fbc1c4812d0ce60c4c0e2948f000d02ce99180ad012a3d42008cf351d8e0254151400789da004c09682ef09a6001c7088f9320ea053c092912b2242443c88d80e30f6e07ecb7f800d091e263a003c3ef071204b418984ed046215c417784d30ce609343f38a5f002245fc8a390a523323eb477781550aca07ec20680072c990046008856501663e647588fb7166e3e92059c565029e04943db87a3068a23dc0594345829e04943d985650bb23b8c77a83d700c6174c1a240119d8e3dfc06f8010990b015464243d1a256446c208844507a25b4a1f7c3ef0ae2004c09686730f023e4c1f7801309da19cc2b887811ce20bbc2698e73029e04943db87a30ce61e04890903d1db2138488d4e738ce61e0483a4e71802653cc1594e6dad7202e2323c41102f10fbe33983ef0c8e537416a43ef8c8e04b41f7940317172e2c18943d7829e04943db88211dd63bbc20488f707ad2c2683f8ec7214a3cd40a88841024917667718eef1dd63bd40fd85d88023423c858907f1d8e424c85281fb02a2004247bc48f001921063d887b70f521e8c584950c87df19cc3239791270619cc2b88781025a35cc33985710f0213b417784d307de040409187b70f46399442043efa06623dc0a783ee9cd739ac0c6818b1ded39ae7b381971df5399647b818d1eb23d442708ea891ef417c75d8f2511ee415259bc15503f6103400848419d8e210459b90a49a8311a44744d3b9a7a35040ca81931e01191e33982cd0ae204b403c8087075a1b7437082e70c8e384469d8285014a27d40644d739efe3bfc0c68f769a774aec5404ce7a3ee5cc41d54c8199024664203918699031044201918e98d354a409281531fd12df6102820b06252c26242970284fb16a413e4abd957a036c0718ed2957b3af406f907095632ac455e80df01b23a8a55ecec101a63cb2558c0db01c603547534017880e005a540ca7f150206440c58f2495033f1c0c68f1294ff40cc79a81971fad202e83a8f3f03223fb23dccf5903224052342c15502923da2341c5cb3109113e6a685d318d10eb6102820b0631043e20e810e86ef1a142fc868285673cfc83a818d20790a8e7638f7f1a663f5a023c57d008d043e07982b2808f46347da901f2336465c2018cc08027011c0098673041e0d340469776808f) (ReplayFast.packedGroup 6 0x399c0c78db089ef26f41af8646895313dc25498e290ff3ed443f915099c737646cb81911aa513fe07694bc896713fc259434f99c642747bf907f214a40cc201834e90ff0bdc86f410381be040a324d1972a7244a22d1c87f0b45177e2ef86489a67184430c829e857f0b0415f8090993f54940f282e50629324621c970c8d0348b43404c8fa15e23de832818b203d19266488c8e85a738dc8564007a826327c6998007278619cc706877105a6192414682cd2a6a52d447b4e0d9a66001c64f8e4128124f0c33982d32a8e3832720cbdf269e492264fc67305a6504ca048d33000e4f0c3398c9e9c57037406f912099ab053c0aa8f988d2b241c832449782461a5469a904720aa07dc24b48c5918a420a563ccd5158d38964f8831a9c1b383472083d10f71383685883d12149134606a80db1d510f0e1e184d09aef06c40ee4d73828e05447fc4d019c1a439a34ad0931d8e41d481986951b8d33566808f8f05e63e02522c6cb0dc21b7c4de487baf4e35da3f3c14902aa3fe23d4c329064e44f2191d0071fca0c8c7fc4007800e153a2eac7e70baa063471545d59e3a062c78541e383da43c2008c0111f823c740ce904a802300446b98f0a8023066c0cb9000800f0bb4152867305a615b42788007002234cc2b8873d0a622914c1b857f031219b471287a92eaa091c05a82552826175408a862919aa1a148cc916903c621ea712c2a5306e34cc33982d3282617545584ddd951a0dcc58f4d4d9eb2417c0cb901497bf0a349244ab19a9a2f7c0c581c3054619e481044e38ed2091612990331fae066484540118022029e278854e802309142a786731a6600442b680a71bb9094e129905303263f1a129c18f273d029e3368c8b054a1cf43d4964304a6626c36982d4802309140c0867305a6061ca0985d515620bb42a784d319160a9469986730f52029c1188cd500221a1498f42ed80f601dc2ab42459a66322c33982d30a9e138c27780070ada060412294130afe19b423782ed193f551c5ef8d4d03161a1481042eda5361c6c8f585c106be0a5cae582ec85ab11b464f42d3884621442ab42459a66504c0c08a80814f1cf416a82d304a6091433780a7282604543144e1b8cde51e23dcc7b9214934d62b2818b1a6a3adc6e3900a9c1b01442b28ed92236443c81e81ed1b8d32de65b8e0d031a062c7824e0d9e4e065c7e44ddd8ada15fa6c8c6f1266535ce0cc8f4884e309c45f2848917d935368f79074851311bc14485c09a8342147e88199205534fe5888b19160e04bc5934d3d91d2078207dcc6b052e03ea0d9d1e503660c625c5cb8b062d28865108c1c822b1b8436f8114844308842664d3b93e20c5a699ce110a9d04f609e8c169a331c2c3848c269a032b1c17c82f5216d33fe0008cfdacaa58a22a8c07b00ee154267dc56b0ae5338e029804f1f9d16ee1299214896712cc2dd90b703ea443266ad3a51a81322e0479544923300046b48d6102aa2462640d08d1b7e349c6ac4c69841a32125e1ce69031e36ca522c16d14892d1e0aa920c968707fc0d94b3f8c26188c1324b3d8c26188c1314b378c2e506a598c6113131177e2e985cb1915048e2ef8122965f1bd45934ae5894a2b92158c2b115292cb61b98a8296130e5c69f4af58cde0a82563d0b9220e0bdc7c8487b90f631142478b2e90f721ec598848f168521ee563887b16592b1e2478c45167e4d1459e4abd960e0dcc53e4ab395b60aac5424a5f9a9a3112522d62f0aad0ad601b852d078d078e34282b503c6432a4c7ccff1a0233f2420cbf7091e311a405c14f168d159601e804100763ab20e5c1cb035e15922fbc8411015048e0918f6702963de22eac4270bee5ccc04585d48d0b1a1466a8c4e8f5317bc3d449478ba62b1a47bc0eb190a0afc06380cd005e02941fd9886896716ec259484181c22af2405cabd01ca037476047a9854a4a242ab464988ee10643244795b1d2635454747238002097468c8e0b1c2e2eec6ee45d588324cd22e6c5d50bba173467d46dd8dba44dc800832721e91b7636e8ff106463f8236ec325065243aa0d5c59f077206aa323cd3b0c8d1a560fb81eb20d9045608a89a48d0b174cb164675a0b6062c80946498cda11ec23b843507f5125e02080e3092d09f6027827c8c8f1a5469e8f15033a3ee2307c18b0326413a2efc14f0d09171639e876306be1b922ddc1f903e207dc27f90ca8567025401d879705661e8415580ac896713fc25945658b3a1b9227fc31d1b2112ce0f981fb217d125e20492bc856717143d4950c84fb014c0288fde8093062c024404780b207fc0484013892e0acc7098007056638443398139025a12cc023801305de134c8928f93224241d4071827c89cf1b54b4f449789a60bbc0098047000e19cc09c812d056638442598497030205fc8928f931fda448476c903d081e00f4634804f01be025c55b87b71a66079c3d1823101065b44b69848f2236311466285df225512ce25080ed19de119472f84fe892f38441598047000e15b4009812d09a6449483a8f931fda4484207858701fe4b0c280850922524474237857e87af554495e42a3854640f2159c12d027219cc15983d702ba125cafd8722892f0f5c70882b302fe011c0038013025a0bbc269912522423e4c2758f3f207a3b64207815301be0494420844f04d2079c0cd911929c2)) (q (ReplayFast.packedGroup 6 0x6640cd8f0c995332a48194ead9d8e161c7774eab843e57ba5edc1f72b5d1fae5ed90ae8f4b3aac83142b981ba20d411c87a50fd60ae2750cea11e512aae5558ead210d15962b290ae9d5b2aac816819b1e5d1a6e7569064833b3c7c826819d1f851a3e984869b0d1e5c6a757d0a7031e45ba756cead22513aae8929165229a3bc47558fb09d5b3bcc7da916722a23aae4ab94b710693a9e30b861d0d5139f63078e7c9d1b5bb401796fc97c73a340c78be29d1b413c0ca8f208c1f3a343078fc49d4b3684126802d2ea53a8e8198f350336422a750d027033641da74fc15f2ad93a46748818f03164002748d04b03263f02746c18f03164012110c73f086e088469a4683a8621a0a555caab209a06347a54aab831e065478f4aa195422aac5614e858dd25dc21eec3df07ba023cb46474d8dea0b6c3a64e83829a05647e54e7182aa05247f94bd19ce2433c5e891109cfb40bc0cc8fd49cd31bcc7344e7581125f9a739c5cb175d026e04d8099113939c67388ed5047642ea738c239046a3b2a1f7c15907dd39ae0a58fd296731bcc37886f5167139a6383853b2eb108b631e822c9aef08046bb4e678dd2526a150c6190541399638395790e55397e61f8c13079e2fb271bca87151e0f3c5414dd38a664ca26d7cdaf181e14ec615497d8a7625f26d9cb1d26622c526d7c5370a66306a6cbc6352bb5364e5f69405187d35ce58e837315152f066238bab06de2c7a346c68d178134d632192529a37185c30e86aa9a2f00041e48df11c0a5b0cc7596889a17325c62e4d0198ba2da419c8b2499c7639c5d48b610d8e30e265bc2f7046e29b213bc61b0c2609dc3524c89873e322264bca1718313226ac591c1296131d62588d0a909b1e044264c7182da49ea5e0c6970c512e3e80790210b523f9253fd18d233e16a48814a6f9f7a3c640c89026947f109c21186a8945353cc23fc66308fd281e21197229407109c21186ac91db000420684011cf904860008d2d1ba235bc6d78e83088a0482455c39b115522b638386ef29160ce4a1945bb96b60ce458b454d983231341e78bf28a97280c51c83cf13b1148e258932689ef26ac23d43d1a9162d421a2c63b0906234215ac74b171e1d22142c4b1292e4f02116c635151d00e61168285009600e43398571120d0a3e6ea8db30316364a142c22d051e166433982850f0262ac99d83d11d110a162cc86730efa3a241a298aa84fb346c6888d0d1a2a23b468b4253a60a0a12116c22d0ae219cc01c822d071e241a116c03904fa19cc12996cf0efa281c2898a290a9615340098a3f00aa03ac239846d0a4613dc06282bf07220154456822d05d613b415a44f78ce652d4a9a82cd18d213dc2dd4a3f84fa281c33982532d9e1df428a8039001e2a02503c27d04a628a401c800f0ce65b3c3be8c8f0072003c33996cf0efa243402a80130a9a152c28b8a3f057e281a51fc0390a9a152c00786732d9e1df44868c85040a03ac023801324f60b341c181850ce60b3411884a91f4643e489e90d311da414a514c5cd04f9094e01c800f04fa19cc51485150af61df4129828d150128a601c800f04fa0a3c33987812676094c14684770a2e1a521a2c345091e177a503c3911a9e22b213ec6730f0200e4007828f140e145413e4a07851e09c48cb49078bde4fcc9448558841f083c644848918e117d6263856a8acb063c8ba428f8ce6325c01c428385060a3c31445238e3e492caf38a3e89ef1a1474f4253859a0e0c1d840398ce629bc01c818104a636d46eb818b1b29094e01c8253127e19cc211861b0c4214542f89570892f1b4c36f86e10d96118e5ca8572869f2d0452242538ce600e42cc8a07084e580c63597ef306206140c38e3b1c0a37c46da8d752e7e23b201cc1810071083e2478c888093012407dc0fb0332066c78940fb9e4a06747e340499e9e401c0cb9052807329fc0c38039041e00e44838463084e598c276854d09a6148c02485230072241c23184272cc6153425f84ef09a61c7c13e933b07ea492c2fb842705460d3c1298a2901f61b9213ec2710385012609185f70aca109c33995df0bea31ac0f381c31a02323c289827d069e125c247804888c719cc01c89070a46128421384ab2bbe12fc38f933b00ea602c277966319c613dc2314523920e13bc2a68522920f00e433997e891ef31144048c74841f083cb6f4649877210041f444ff904e0fa227bc4f7075d0ed64838bc081f70d7c07d83b4877f426c02fc3890639012613e82a3024634d424b905720aa122402f4039830219cc32484a1292229fc22896a301da021c6cb854d09de134c21196632be6004c2918673196e0efc27f92191ae600e402488f68a47145428c8e9b0a45365e324867308464fcc255464994fe06043244a7f8ce629ba02fc05300bd13fe64784ff14fd23de3398fc7031a23dc27f8f128b9b47142b942b39b2e374a01cc0dd09d638dc0fc85cd056600e47894e419d763adc0cc8ee89c6f40847b1819720cd13fe23284fe9c1b08c41c846499562145432444638c8e119423196a6931b037c4c64c9fa822327a532c63314c9294637d8a509bb307a4a87450f86fe143a09bc147026d348621a8d20998b08246624db1883a0f6a484c6e11211006e49b801a899310d42644a0f8062283a55bc03d156d32ae325938c991332ac2428c889b2f) (q (ReplayFast.packedGroup 6 0x394c2ef8c8c999b16646664d3180023a246988f73131934b630d86130b321aac2f6893f2c2e317268fcbbb1c9d32de3708317118600041e48e0b1aca378c68f98d7196e387a5ddc0011d2e34b45dd8dec9c8f00046f1859f1ca5380e70181fb03de37d2701ce3503da380a270c0011c8e347c2708da49cb763943fe96550dc20c64000804100ce2abc08a9907016a4b84a7a92771b8635946d287b71cb53e3e0f9844e9f1b6394a7a45cd8b9a33ca7c5d64103063e2659f8df18002395c74e8d31177637c26bace571aea0be46f84f87a9ea395a6afc0010082075c6da97cb25ba357a7c2c9b9021621ea7b6ca0710f53c0678096289c6f38dc0004f67acaa39de2b896289c971c8ca7a8e26987f2c7c6238c3f25c62a3270ac23504723452707c0010802102473b4dd1800201046e88e151b6a586a38ac6d30dbe1b642ce86cb0e2a072a6fdc001079204044058c809b6b053c0aa8d609b1b00046eb8e891be235d46da8e3b03e6383cb4d4d898c46184c1308001079237ea6a4cdd71aea202c6da49019a9232645d648ef9ede0004020966d1bd2062c04b823b1b1202b490887a10ada1e5c480817311dd36266c485871b19229e7b780010082075cb1b966d1bd2040408e87b70f661f4c45381f32cb5229e4538792956f3ac46e78d591b323db449a8ab69b7336e4c7498db151d37e610586a32f4528f600080411c9636947b38d1f1bc6382c6fc840b046e014451e4f69977637a26f5cb3f1ed200026f4cdeb0b0e37a2185c6d30dbe1b6436582070616072a713c0011a3e378c7138e529b7b075c6de80dd1a253e0e28f81409b570004b3293231b553e06b3d8d129efb063cb364f7b8b3a53ea7bcce5f00013dde0eb8dcb01ca36f24ebc00113ae27fc1e78a189cf339e40004f75800201043c992bd0f3e372c6cc96f31a253dce6f881e91c093d9e6e181571c95381e6f885a11c0935e670398c303e2377a5e2cbc51af12d2e7b38b4b1b9d3526029804d1a913dc62ce961107120ba27b7c0010812102c740437ba58a0dea7b6c0010792582a7b5c74f0ae52e4e370859d00961d3c5c94f699b72370c6898bbb1ba93d9e0ac81571b7d381ec618e069af3373c0a68d789afb01440278d7c9ecb01ec03a84aa849b0934ad64b35988a202459a4f5f8c8256ca4dbc9b11382171c4db4a39988a28e42e38a409bf763acb9f8a8e9b2f186c30986a727b21aaa6c0c61b0c2637ea564c27f1d392a7630d8613153a1a9a55fc07b00f22c02557caaf1b7e052c6bc4aaf829205546c04aa99e5e639c2cc8d951c7638141938b6b16ce2db45b286e90ca6365a54ed8df0d550d165578537153a2afc1a28aa8955f2b245578345154d37f60b08dfd2d7a11e2760c1612d7a3b027a7d5692a7a553a625c46d0cc61194b8d86aa8d7345b42c391728d171ae460445eb96b6120c5ac43298d16312a192c46509410c8e1918325065106c630c81b10bd537ee28a8dfa9d7b53243b382dc9b0b3af46c24ea39d4606540c78f249e533ca40cc8193204d3ca67e5818f1f7937ee51f8dfa9e0f198c314845d0d5529be5378f071e52065c7e54f07831a062c7834ca99952418a7a5c02d004600ac1128a128f5343e43d490069d0717cc3564e798802102c73c4e71ab9604ea735ce831ce239ac83c4f498072001a6a5c3f51a953cce38395990e5900560f780149e5f3c5cc734f2d83e607ec8704329865243ba793cefd16293c8e1d18adc9e43318c594833916d93bc6c5596c303793ab67568ef09e3f023c04384a29e3b4fcc3f546fd8c821bf22f5c5eb03b93c6e30c92e6917b346c9ec88bc8bd717ac0f241e383f6078a6cfc5b51b3d3c166228f05163d3c5e38392d49e2b3c0c5884bbd977a3b72788c6e30a553bde77b916285630ac462e4f0b959e628c5754f099e163c248c9840d22f53c2e2078f0a853b51ec907829c9d07055c7414f0d974630240df8b5a9e17102420891809e13102c209917c9df3012c77c4f0586722d8a781cbb306722d42780c1cd2ca93ad675a827118853bf65fa833916b13bee2dd8c089df3088c3228b31166e18a25bccb7109062de25c6cb8d3001239e29b88e69def45742c390809deb0d646134eef896a24ba775c6ef11cd3b9639a865b042646b2771c7070dd20fda770d3e111c53b7ea0e8c36917722ec9a092708b4718b42d14edd9632306c19c8b5c9db70aac56e4ed78b26195e32b84b89dab00d41fd4ed3963a2d8419c8c389d9f1ba4be94ecd8c7a4902510c71314411c06607870118553b2e5b08c11025e30e2672cae515d1330e1558ade95cb2b94575473199ca1cc46614b87afda2f9a394c6e90e5128863838b86912328846314443a446530a1acc2d908850d5e1ab8358896f165425b88b48ac722442b14ec98dea245a23ec63108f9224639c88909d8b11ac8d14ec1adba1a9275fc66505865e2a401c803188539f61c294c88dfb1bf43a8460f9cfa183c8444ebd83da07dc8734e0d807649dc3c987b70f3e5ff4b3282ef1c193ad61388eb49d6f04e4af84eb5a906301a758c6cb0dbe62dc0004cd999b214ec9b5427f8d0a313413f8c5c967b2cf4184825c99b3600c66c4e918dc24c0418d4cef8d4633ba5e4cbcb0a6e2f226a0ce911a8134e66cc819b1a7131cebdd8c728d071a0c816908703323f4a0cec19d1d62400c0cb8f4a9d63) (ReplayFast.packedGroup 6 0xf248f8890b1b9e1e046dd877b04620b1c16482c31c06243c475800900020104033812310bb4afc42e490f830a3ac42b985791ef234dc6e2490b8dc20c6430d8613199d20d62cc98e129b23ac4aff942d140236321bdc187014e092c0c2820b2bda0d1c1c48f91106a4b84477877b2dbe0dea2cdcd131a2234340eb880a86f700040c38185008216642cd8eb106f615cc2bb85791ef20ff47c08dc51202242c6e3818f1b95242eb368d9891df082c30d86230c261a94bc98c8c906b57b4125859931c253641bd8d3089d3012c6fc875084ef03e421189ee82cb281c67989bd0a2a37f2053c277014e060c0c285710ade05ec0b284e91f0a0c9423282410b0513a630986cb0ea2012c27445df8c26186c35486e10e46177c18a8e1524220d1414744e98b3a13a46ed94290391175eb208dda82cb09dc0c298e5014e184c365875102f6060c6de8571009600042ce82e904d605945c98d792c52484472f98cb155e0c442d6d81511de3e02274c6130c361aa431185992c2a13a4bd4827f1c2e3754b1f880289d3184c30d86a90b32153413f8e171ca658fc6f78235151905960b29588814f09dc0bd80a6868b16645479905128e2b12188c4272cc5029e13b861b0c42188c309859d0622060c1318345014e598c278808f084e28fc2b981c930ce1ddc6c4434584ee060c6de83110c46184c13198e50b3a0d142d682511cf2175c5a584e90f0219cc41a81cd0392049c0479723137120d6311861304c6000402083c90e4635e47138e15151e4b7402995028baf09dc188818331ca0d142d682511cf236f4311861304c6000402096410ffe15343918cb31c4e38546c487810ce60af496e87e502ae1e7c6d688351a5516b630d86130d5216b43c08d2c8b5b184c30d86a90c46098cb2081650a9a1c8c2ef8cb31c2a24fc3bb87670b5a2aa45e2815702162c3c6d68e810bae398a2d6c59900a2243c48a890b0b5a244249fc6130c361aa4aff893f15850d1631186130306098c370859d05d20d14c6f9909062a2466a7a8a3c868b188c309818304c6167417486e112320c54a7a83449233186c2cc85ed0c2624643554aa99ede36f400080410f263dd43cf98151f0263cc6d549198c46184c0c182630b3a0ba400086210ef6589409685731c6e397cc3388a79b5e2f422a6c6230c26097c00083c91b710d166e19657187d0c460c282778622012c1a280010dc2167413b85712852072418d937919f909de188834500021b4c30d86df0dc21b6430986cb0e9e061c2b8854f319a00e44de854d140e28fc13b4311868a1b4c36f86e10db21b2c18888a731ca05fc48c8d812d9226f248cc6230c2605fc13186e10b3217b4353831b1c95229e0c083108d4f1b842ce8f7303990c461a286a71b02184c30d83111eda1aa2353c781062213a630d86130b321a9c7ca4311914e0d14b0080010082188c37086130b32109c2f68b010622360404381e7191650a427482090406019c5578d870a02134c12f965531ca2aa41358e0f0f12113c4138d591ad635a448c8e0b09065c02554cd9729ea4cec55448a7914e0d145a78187068a1b4c30d86df0dc21b6430986cb0f021aa46c08a0713792d3e0c38dbd2c0223b46c483bf0e2a37cc5d6942909a63522453c3450da6186c36f86e10db2184c2cc86cb084e17b458083111b0208240c389bd140e366c35543458002188c37086130b3a3ac41a288a702fe098c5a78bc28eaf3ac40008e2f1ac238d43ab8dde969f1b844588f7b0635229e1a28eb100021b842ce88a700962d3c5e1c3171e012d3e1a286e1114e012c7bd8ab786360d1a49ac04b1b39229e1a28bc3114e3ac42b986e1062e3ac4000861b1b761dec5c896292b9236bc5a748a7914e0d145e181891d621b4c30d86131b761dec3c086a901e615ccc3195430945229e1bd8bc3068a3ac400083c90dc209ac7b78f77199a0c5cb0896551af22adc59988a72cae37a47cb966d046a0404bc289350f3133362cc954306212f0e758861b0c2633341a285990bda2a7430d86130d5651fc10496550dc20c5c758962900010d1670c83451efa061c0c0874f1d622f0c2b94d37819a34e40c781951a6d2f0e3bd8dbb0da6186cae498631786366c78f87149b37188c370861304c23dc25e1c6231d6200041e48613061609843ca8bc31c6e36bc6cd818f1cc52f0e2cc8b3517853df63a7861b0c261aa43c043459c321d3c7588f6b030e06041a24f718632373e31186e11b7663121a2cf7104d60dac75886d30c3636ec3bd95c930c63de46e28f7d0c46184c1308dcf31aa0d127cbd6371ab13866758861b0c263864666c6a71999386630d86130b3217b43558251030e06046de85990bda0dec30d86130d5651fc10481e7321219cc00080411cf22eb470c973f25b93bc637083191de13e5613f98a89beb0594bd74ddb8c26186c354862304c6166439185df1c6e09fc11c8d2e999b00041e4960d199a62aa6cec6e10b3a0ba418d962490bb36ac13e400980a200246fa8ddb1aba21746ce4f9184161b4c36f86e10db21b2ca7094c51379333e3528ef0956f1b8418c91f5156d33362cc8ccf19993dce7bd83169c17000402081d7257937b618d8f870dc21674a69831b000202d408a981d19f917be04682770bdd34c600083c92c1a34c2646d7c3059a022413b45df80020f242cc98d71c8e)))) (q (q (ReplayFast.packedGroup 6 0x414c6e8eb12c76106c6228809198e23dc29284752fc632ec1f18ca0801300141258115000208c4092816d0012138477882c71bae3a74b6181d71b6a10347034009800a0454125804b024a05b431080670dbe15ac118800100820f248f881650ae60b0c16384d3168a09f400480a703ae36d442e416d820a20d2092c04b000a019c31086df0ad60e2463881bc822b001403386d30c421b7c37086130d9603c40c38b95022a06ac09286a30ea253cc2b98eb119e628a42f8887a824b00142ce94d3030e05b4b2a86e10636000473b8067000a1674a698187024a045400083c923e205b4c7286e10636072c26994f52caa1b8418d8dc31bc635946d28e471c3e075c0f9893d1015072e033849682db1b8436586df00ce1b4c5ca8187000a05b42748277037b3ac42b9416d80ce00140c3859d29a60494370831b0b3249ec0b68eb12c762cd474b41ab8b3a534c09286e1063606acb2a81bd1d2d06ae2ce94d30dc20c6c93e41158dc21b2c36f80670da62e54002859d29a6061c092831b0096633c08a85731d6217c44768c71122105963c08e98824b1b8418d859931c253640828eb12c7635d4599400580020104311861302ca04940d582631b7a1a9c2a687231c4e385454781cb081a09e41a2859f0ce634546ad82bd029e1f94002961a839738540008def1ae234bca6581f1129a053c66e83cd2a3106ae092816500fa019c36986df0dc21b6436581ab062e12cc0f286a703960c74118804b011e02d45ca8573134a045475880fd0be223b45d682070ce63742103c8ed09a600041e495f31c223ddc6af8c8083cb05940d586e1024a0c5c311861304be5954c728001164258a4723857129e906ae092807d00ce1b4c30d86df0dc2184c3658b9503561a9c103804b016a02dc2b981151d625aec51f8780835704943708ab6824b049413081ab030e36f4309861b02ca01f43a787810d5216741df8715039a37cc047808705de09442698eb11916128c2808451061623b45d681e51b6a14ba185c6d30db20d3a0f2c001008223b45d68789089e209c4008d68824b01f43a7877b04c206ac0c38dbd0c42019c36f856b0c26186c0b287810d5200041e486d30dc21b642cc859d0f2a0c646bc8db5072251c40f2857309a63ac46b7834f000201044768bad0f261ecca8b9621024909860d581871b7a188403386df0ad6184c30d816500fa1d3c3c086a90da6188c36c86cb04620e2413081cb063a4bfc259808f0ae6134c7588c8b09461404228830b069f17c41a7430b91da2eb42cd830b0a5f36646fd8d58861700040208db50f2e1e243d088272cce20046d441ab830e184c30d816500ce01f43a787810d521b4c185877b30be0d1c177837f0a5e57b46f994e10c46184c130800107921e546de86df26fa57141d580fd15ea2d0447687ff305a50a4269859b2f96355c6ae8d711ab635a404b81aa8a5f061c309861b02ca019c03e874f0f021aa436986df0db229145a0852f04a23ac4211937a84a3019c36f807d0e9e188467d416580ce1b4c36f86e10b3216743658b9502ca0ba4104804b0be615cc2138eb082cb059400086e1063609442b8893519f909460b286e10636188c309825f00ce6394a7a8e4e82cb01f413580670c421b7c2b5818702433dac2698120814f00046e58d591b7e05444c6407d9d32019e053806700fa05ec0c0817f09c253e43fe8b3f020a37c203ec07d014e019c08286e10c261b2c270816504ea060c0c2961731ca1d441289301062a3e1a128c10504a223b448088c305de24e44dc8c991c0600040208dd71c76075c5a344e18d462bcc025928a82cb01f405387fd00ce04140b28f8900fa029c3fe86130d9605943a88ef100ce041412888ed1202186c72d84e10a2a3b02270c7fd1de219ccb0b8b4b000201041e48dd71c763a74c7581d71e5a179a0b2c187014e1b8403380f90da6186c31086df0db21b2c0b280a700fa1ff437083191d6200041e48e3b2c1a3b7203ec0a700ce041403e84e915e63e2c27044e98c261b2c27444e180fa0624053806715e609dc758807d31ca1b842ce94d31bd901f603380a7030a01f41bdc38d068d01f6af682771d62092c082825100020f242cc8af331d65834c768cca80cf019c0c0817f02f6029ca7c87fd167e639407a86d30db2647c0d497053046045452285ef2f921a7c03e94c5122a221c147c56f0b05019e053890700964c04370837b12160c542cc86130d961d44a6c857131ca00041e491f10082243c0c192111bd63de40338aaf320e380c6be828f0f261e7c27096291c6e16b41b69601175e3c0cc3b490f814e241c02593010dc20dec48583150ae233fa483c90b06f663940538001079247c4370890f120e1e043bd891103062454a7f9301280624e4bae82c90ae626e42bc80cc922b00041e486e1062a2cfca7a8e4731ae2fba488c00107921b842cc87fd062e59544958b1f164e2ca45918b21317663a42e38e3903ae36d471a8f8f1ae1243e00086e10b326384a6c95ff121e060c48894ff280623dcb118e88922357fc37083151782395a487c6e10ffa0c5cb2a8eb11665242e053837b1bea167448594d30311242e10586e10d96539a483c61b0c2616643528ac886f7029c30d861306f6012c3a785710bde3de4aff96e90d4a241a1bdc0a706f6048e0c2824b030e20d437083190002) (ReplayFast.packedGroup 6 0x4c7242cc7331d9920d61b9838a8fff044c0a147fd876646da3f2c459100a4f1218cc18506311e5e31897e48f2b15c4a3944d78f2e2fd45f4870b0ae223dc2b78beb0f2a232426b8bee8fc72fd45f48b590ade2fac2b88be70dda1c4439a88f71aaa31d418f832109be21642a947978ae22f9a3cac5330e9d1d761d983648eaf085416d836d18f11d462c885d311311d3e436878f10b2581c2c5818b24e91d368559063031a3d72391d52516e919de33b8adc8e2b1ba4ae746e597522e9c9a28ba08dc32ea41b88a8a8acb159483246dfa6d2506236cc36f16391b4e09c97608d9704f462b428385061aaa353c9ab0eba00da351cf2316b91a7ebae82c30cca542418e94348d1f3afc346c49726124a8a345c63d0c762a7a344cecb175119de56b8acf025e2baa314c3050311188e1fa93c9259a11dc30b8085070918861bf89428c3702d40628c908c271c342df402182e61bcc16d836f0e8e0084467860d30f511062e185cb088118063008ba08c0718c431f8a928c032e1c5fa45f1826a2db22f7d84f11490a6e99f829b0a5d00060008c4a8bcf00047a545df80021a22194c0010651175e000982a8b8b000478345ad80023a7a110c00104411676000868e86130004184459b80023ada2ccc0010d1915360008d348507000414142d580020b522a5c0012ad9151e00085c48a3b000428e45438002339a297c001172d14960008b888487000412145058002295227fc00110f913de00088f089d300043f144e58002284a270c00124c912ce0008a0e892f0004bba447980024962231c0011275113e00096a488770004b7a430f80020c3a182c00106090f8e00094988227000408943cd8002244a1dfc00109c90e1600088cc86f700044d7410d800204321aec0010c510d3e00086e4868b0e845b7433d87925c7a188c68b16b50c2e1dc83e885db1ac4be9427d8002198c30c862704f90ba630c861f0d490b1e33684f6858b050c0a0802b010a032215ec66519910a2601780350876133213ecc4b08f109e66318b6d037e2ed213bc6430446019a13ad54326e509ae47981b484a7492400080eb04a5098e0fc936684c30e945b6425795022f7c122425199862a22125d22f2fc9081e383872a83cb07945f1902f03363cc20f2cbe32111075e1d28ace839b0e4c75141cb86de1d320dec53b312d029e16c80a68363445c49341abae8206c20bcc3851d7905b607c8cee82cb0b841ae412588061412091c71913b50486386833c822b199416241058096614a053c3a3179d01f601e8dc680cf1d04578404b8c061802007c6690511002e2028cc0801307cc005400589fe1e22000c00511f6001403b807b00ce00042b885588003001455f80790b3a019c02581c90012016c02b807700ea01ec0008547001e1d3c2b8856f0a96275c7368b131bd601f47b287750b0101f600098151ed23e02033c005001201dc03a807b00ce155c03e80a70a86128a053c005001201ec033966300ee01f455f805b11da015430d861319be029c35497af02462442053c07700f615642988e11148e294c53089f71b22279203ec05700aa375c6ca81911aa1019e0028547157e016c02b8599134626dc589400f800a151c55f805b00b2015c2cc8e951b2a63b46f38e7e80132afc02d80570da61b7c2cc8cb905da39ec50f8a191436171c74b40058c2616643658067000a00240c18185001e012c3a8930129b2012c68f400f80ce00240078af31d31003e37086cb0dbe019c3698005172a05ec0c28183014e15cc09688c2801300140bd800900960014033859d00fa15c40c181851b7a045413a81052c8207240e6909b1696079c177812713722d045d6800e822b36f400083c90c36184c2ce86a91282175c2ef81c92136079ca14963b169628dc7ba407d8012001403386130d960c442b881850ea209acb1d8b90801300140bd807d000a00243118613030a098c37086cb0dbe019c3698b950b3a04140e694fd0ae50416311861304c6347a03ec0090c46184c002818504c6029c135807c814f1b8436586df00ce1b4c0028b95030a63942b984f1025a58ec5cd8e4e80fb00243118613000a0614131859d05d216642f698e50c361b8454e86ab062a642413a8918801f00040208e971c6619dc747400983060016033800500fa00240bf85710302012c98081212caa184c36587510b32536474880010792003c3ab8bbb1779002603e8005022a04140c098e502421ff405380088243550c450410580fa0014033800107921b4c36f86e10d966384c30846280fb00143708599020a01f4025817f02421a9c391831b1c4e38545478571068e595453d8a7914ea29b47a68a708243041403e804b00021b842ce82e9126a0c6c7b3407d820a188c3708613022a098c03e86a70e460c6c7c68e2680fb04143118613022a098c00286e10b3a0ba418d807d04d6578c7c68cb6822b05fc002410583020012053caf31229001608a8005031100263fe8f88800b019c002874f1d31001631080670dbe15ac002824b0dc2041418c8009022a029c2cc859d07222424451812509c20482092c0010082375c74e8e051a2e075c6da840d0f9e05e2082c009000a092c0338115014e3e44af692e106f61b4c30d877300021dec4778dd71d3a381413b81d7081a014412b8d48814f00041e486d30c36188436f859931c2)) (q (ReplayFast.packedGroup 6 0x62c82140c3a922109c92582030e3e19a4c0681ab294e0584048847508ee030c49244758356529c0b094910e3e19a4c0684272496080c048849f291d06aea4884bf2dd2144426586db24961c7c334980d010a05ac0d5847508ee185c4d581db070906ae36d94912496214434e8693076a113c14981aa8f7b0b34ad58082867b0cf4a2147958f2a311203fc07f17911eae5b58b5916ba4d2c5b247a38a6e466a35cc74f11b1179e9728bf28bb304e44f8834e8b6b4d5c5ae45b196362d7c19c8c2a8a33322cb6f431986320c52110c6430e7e179c11043e587ca15b444843e587ca0dbc28c85a18ada2e9228cc3e506de2ecc1f2836f1492507c73088d511023bac5a844fb8cb202fc3f244d1a692235c46788d9100a46943c793e887cb0eb458e83bf8ada34fa1d6cb1116522c9c3748a4927fe517a185c86b11ca28b42ae430582e6517c4078bdc86073b4c1a3907e85f30b8c1c093e2856f313c590833916c90ac635c908a8477203ca2f41e99752322454541c98562020a0d9c0ef0351043e1cb8bb0816740fc7f781971e8101b639d864109c9009e9fb94610e3a044a012c87d0a32504a00fc10b027e5d341824015802a3d1c0c080571501005600a8f3502fe007a011d31b0105007e00a8f3502f63bfc00f802900f60f6200fc0571e26016479d8ea900463ce400a8f35004e01e401282ef003e08c40e4402580ae3c4c02c8f3b0046009200fc05b1ea63d4420080571e26051c75482f9003e1ec43db87bb104e1e8c4108863016601b47ae850909b23d3c2a2830b25321c3a036c05b1ea60ee420080571e2601dcb5b8451056e0f92011c23b1475005600a8023004b4be479c402380ae3c4c0a4805b1ea6016479d807700f200fc0f480231ea200940c18eff147606cc11887b7021e01b47ac402580463d4402c8f3b002a015c7898ea9047628ec77f84fb0049008e02c8f3b03d200fc02b8f130292016c7a984eb0802008c75484d104761e4c3cf96671e49008e01181831dfd008e02c8f3b00ae3c4c03b807500f201ec181401580b23cec02b8f1300ee01d403c807b075a3bfc00a84d101c2020c0118f39060728ec1188e6c8047008c6d0401585de015c78983ad1dfe007c3db87a30f6600f40a482f91e8a016c7a980591e7600a427580151ec6168479c8303077e1e4cac880591e7607ac041802700f20724a6982311d525d4405943bf80b63d4c03b802900f2354c20084051ea23d74af49527077d168617780571e260eb477f801f0f6e1f4c01e814900b63d4c02c8f3b00ee01e427581e9321a01b493b8ea91eb21004b968f50875b0bbc02b8f1302920be47a2805b1ea6016479d802900f60c340968f39075a060c754823b0b421004afe43ad8306134217cc05900ae22944a542b78a021424b5e8f5c83fb07b419382b683670be400f417d861a07f208bc3170dae1c8c9d781b28107045c83a817d01060eb40748163035105f608b907501060eb47f6903d03324464454910f22523e4c2d88ed902fa5becb389115223a0a5c5a990e70f620c9c3de97472d9244922d8c11720ea06047c9811720ea020c1d68fed1152443c88a8b530f621edc3de85b1026e140408b907501063fb481e9129075a03a4b6481a9224a0234ba3828b223916c608b907501060eb47f6903d03324464454910f22520c9c87382972ece54948908e2b218216c4a9740898836367c2da8ed4810740f40ae8e1332260224abf9121120e05ec7c9970529c2443c0a88f3f01de3b6404a80d1007a04043d5950d04d223d43d096d3169a446c1188181222a020c9568cc50f6644ac73885d891eb05ec7c9970529c2443c0a888f48f5705ec7c9970529c2443c0a887ab11eb1ed447b88f4920f114469291292e16147c84b48fd84ba2cc475543058a220c1247dc42518d51f263e4833f18fd23debfe895705f2443c52190c091eb060488a42a388c24eaa08bc1a1022e0a8a2d8c40f08061024892911d223611bc28993aa822f44a481e88fd120e147c88e85210a0223ec0c6818f1e7e44649be85b111ea063479f9125080a014c08b88f7034a161c488880a91ef44942028101022e23dc961890f122352b448591208b63443c0f38d8503f6348c0d681e1052e44ac2d89396921f038c01e8cac92171194484c41d2e41241e0a188fb91fa4494019802b01fa042c81e818d031e3cfc88c88fb121211942379121223a161c02989072b8a05047c99125011a021406382971b0a5aac26983db2959241e892840f02163e4c07e8906921340f40c68f3f02163e4c07e802b11fa4494064808501da44842c3840f0282241e2808901a85a4b0a47ec8eb225123ee06880e30192119489048f78292053c7f688f5aa623e4a246d6712612125ca7943438c86179a059c48d0686123405948f391fa3c3a478c58722911ee60d087b90b0e6112477c2eb26e923b65938b1f25ca20fca128acb090621d42c687f52682472c59584510c761ba4a0f95d5119e1b14931945f30fe2c440c7818b28ce0ea458398b1022916e62dc8f5e919b36cc58d48cb8c821dd4c4f48c3936226a44cd88f513210936078824c914b3cec1938f128e4b1c6c2e0450d865a1c9428648a3826a184a44cc2e10432232c35a817306ea4a84467880d0e8a21b42fe928c90fb044c95d472383fe1c8a43dd541084a105c474485d826a) (q (ReplayFast.packedGroup 6 0xc4c1e0954327450a1e674821f035e552c322838f28fa097cb72829c835f1c6c3228179071e04e4c4f806d0ce61cecb0a81af043e33a416e81db050e0a5ca3e80b502fe0c5447483c10aae005428e83b4862b19ccb7093a1084e5fac96681b107690b76333871b2fb6170420d8aa32e9e097a0d7c6670e360e3c322817900da19cc39d81af05ba5f6c2e0841b2eee5d3cc1442dd85ba0c5418987230dc6060c59e42ddae7235dc12f41af82f201b433986670e36469a0bcc5b305ba0e3c11188ef00da19cc32281af2efa09940bf81792f7a52d4b38813b076906be2d9838f04460d9c16e85b3071e23bc39d81af010e022c102970502763be405a81792f7a031c1da42dd80da19cc3bf82dd0b6715c42d98c1b071e15c40368b910b6615bc6088be7174a123c318842f0e6e19cc3228c15316619dc2e28ce48cef10bc10f945f10d64b4441c8ab5239e112a2e2c65104321d422d9c57100da16cc3008b91269615bc619806d0ae22e442dcc48f13cd16ce5fa856f187215c45c8806d19f2313a0fac1f5101514162509146821b04340c4406d80da1e520d6d6992afd01d603a907a80db16e43a98505071e19142e2821f00da5e04033838f05861994a3c869f2a6501b61c7975d016e0b0c33294792a66087c322873b075e49b4346947b212206b435495092d165a0403685b3022605fc30745c58b721d4c3fe85b90ae215bc3a98f170c021a240df92390ced16e6282838f0c8a1cecc7387752ef216e42e281790755171610f82c32eba295c75f85c5016e4f623f1c3e12b762f9a0dfcb5d174a06fc60d47658fc62fe2282d2d92902317450b8c5d29020e3c3228e611cfa559416e877f0eca2fcc2828865180d22460ae957e90fb5254362839f286d20864408eea8fcb0b3404140c387ea030a30fc61f0c3203b41c247df822604ea1aac2e106a917662c8863519ad005600a85d884430054110406d802a01b2353c0150d4d09de00a82768513005414442c7802a0b1a3acc01519d50afe00a82be8e2f005469d46db802a3892033c01500cd141600a85048d3b005465840af802a02ba349c0150fbd1a0600a8af68cd3005451844e5802a1392117c015045d17ce00a89fa8b3f00544fa4557802a27c22a8c01513d514b600a89e28a2300544f044cd802a49e21d1c01513990e6600a89c4872b00544da437b802a2282147c01506f5093e00a89aa832300542964091802a133201bc015006d01ee00a809080f350a4b6f4077849e447a03ac8f12285018680d8fd70b0e405202dc66106b901563268680802b01542b880151296016c3638a0d002a01542b7894b00b60e643638bf5160628ba02dc01500aa252c4cd897100b60e1c1c983a32f76247202dc0150ade264458189a880b347643aa40579b5e162202ac061002a1d4c3bd807700aa015cabf8a80802b00544e84029872a226200ac01500ee1a4c3ba80750352144200ac06100ea01ec4e884a324d2016c02a933b128a1a4c00a85730aa21904c4f92f900522e4450d8a1913fe2fa47a68a1e805301ec93480790be600a41ec8b9100b228ac4ef8a091ba6293a02cc05b00b2462c87d866914c614dc2cf8cf4802b49a4030805b00aa251499d848100ee01e403d85710aae17cc38b8015148228e4334401580f649a403c85f30e2e01dc2ab805b00b200545158a2f0a6e462a00ac07b24d201e42f9871700aa005402d805900ae1a740c88b8f0db614dc4f4828f14b11c5e9348055002a016c02c80571446286c50c8a1117d22e3c147c1972809064603b807500f201ec38b828f0b1221d491f878d0eb24cc40c88a328eb327b49ea89dc851f0a3c526471794462854508934d17d11b6e5268a230a6e299a34eca2b13be297450d934514b51a4e7b2806083fb052c0fe406180c201dc03a805500ae06a4540466980b6016402b918f231614245c7457d84263b5a229d14708a645020c8d3d5144d0186030874303221dea23bc2d91ddd06460c8876700ee01d40d4805500ae191a147cc4513b24d145124061938227240c884770d260a3c3ba807700f615c42ac866900b6015434e84a900c25f742b7857c8d3b0a3c3ba807700f615c42ac866900b601642b7857d0cc61a7438285c11a311a7634e81bf131625ec4c0935f12e91a764b4895312b24d7c4a7428f8eea01dc03d85710ab219a402a805700f21a741a6828f0eb212a436d8717062e05ec32346db97220e3436d475980b2015433282a6851f1dd402d80550c4e5f74147466980ea016c1c386690d3a0d84a528929051d1a7602d80570dae3c42349c4770ae21dd41c986930d3a1c5e5c886db933614ec36d87070eb2238c440894b1dd624b236dd1b112d11a761c3807905c65dec369469388ee1dd41d746698ade160223bc77f0ae215bc934827f1185064602a805b08ee264c33486930db601540c88f5700ee01d402d8055035223e42c3869c8323015402d805711e601dc03a819112051b6e02d805500ae289449b8a1511e604d44ae46938cd2016c02a86930d3b4e147ad46938cd21a4c02d80570a62149c4d14693935a49a402d8055270a3d6c29b8a5b116e27a2334c77b0ae2015402d847713262e4402d805700ee01ec2ac852700aa3d6c4cd85331345144602a80570c8e2a046dd83b4893f18ecc63957288eb1c6cc4142038e2e2dfa0d5d07b1fea) (ReplayFast.packedGroup 6 0x3d7c17c40a7818a3062033c0c5183205e460f8387014e08a4609864102f230445c08b1918362d741d2948b115a019c26f88e30a6236bc2c18bfb10861fdc32c85bf02621f8c29340a782f23b746098c1f1632306c7978add16ba1a8c377865b30a20b647998e6511c636bc2e187f7014e0cacbcc8c1682f303146088737070e00446098c190eea3d7ca0686e717ce2c6460d8add150e2d7460a870d04260b642c89207181e4cec1ce8bfa818b004460a80c51825049e76d8a86818b049c6088673150e307c0bc92d1112e306cc5980c514ca48142524179918e2a1c3398c1b31661bac9598c0f02f22fecb4e857b059a2b9408b82ab0bda449a0bccc1b0dd619ccc59862d0e6e122432784310ea2168c10981bb094a60ec58c412798262a1c608864d0c5a164409388e51072225c5f3848f085e12e4bb582330895049e92b8b5c818b2a1ca468b1880ff031403f8775175615bc5d4857117622ecc2dc8ba4818b2ed45d580c51752049c5a88bb3283e235444086e902f21c7439e856d174a14ec9998eeb17462c444bf81b4818b049c5a8896f12d62ecca0f88d90f1e233c3e2926311aa22043fb88d710721ba40bc871d0e86617c1c9866f0e7a09a421793f1265e15845d284ad0d8a05c4090819f0316184c58883e305ce0b940ed9333269a2e8c24082c7018a1a9a0edc5310b0e0cf20cfc70d0b1a162c2418491091614c42948131033e0cb4060833b2855049e5d981790aee15ec31d941f024e235c46a88cf11b212fc41c87f724c61e3c5d18ba909064ddcb8b987f0b1a14c41e4818f0316510c588861316a105e60bc8ba6836b131cc48801482f32ecc28086e5283e235442a8b5129821682093cba527e22ea203fc127176a15bc0bc8ba916a210bc25a85010ae215745c8807f0dbd049e5d98743036a07640bc927f024d07662b68b90838b1ba429b9332836b2ecc5da81b5268a05e20dac1790a021b945ec4179974e4cecc358179036a2ed42b88af917222ee40e28ba50a76279c5ab8bd517a61c3464141b5974e4cecc358179176a15c45c881c5036a2e920e2cbd7178e2f2c16f8be0836b134c0da93f319e60d1c5d48b5106222c44976870d09060ce416c88691c5225da0dac3470a7645342dd88651da505e65d9866f174e61ac38e933b0eda0e4c5d5941f11b21e3c467926311aa1fdc46b88390c762ea45a88ba327e24cbc9bb848302f26304c3f8ba5095a14c42c68bb10792062ca21861311d906be37a86e9164e004c62e41798c62225c23e8e732fc9049e374853726662e8a08bc6670e7a1c7c2bd83f501864b344288622821b1bb4389873518ea0c7c6aa40798c6201b6247893080af1bdc2d284da802305e4322806d0ce600443bf989e802305e4322838f00ae004408b81b50ae22e44036871d09ae123c2a7989f0ebe1d8c36b86730bda043410f9479053e0a9cbd882c11d8a049c18b9543095601e2093c129024e0afc12784a1085104361c7817900221b5c322871d313e1d843b1810d062e05ecaf5860e821b19140bc8571071e2e44008978100da19cc3d580570bda1c7426b848f022e5374aa184ab0219004602b8179071e19140088117993e479410f825f21222d0c369407984fe36bc8c940118c8a0e3c036867302f201e400884a1035e15c42b7989f03b25f5c59b81c5022e5854b2281db323e416c80981971ead076e33984a1031254c42ea4117a61a19cc2508b910c3a1dccbeb81c5166e19cc08b81db010a04ec36e87aa83b71874313968b2cd107660bc857117225e04036867300ae386c3d585ed002212840d7810d83b233940e886ca802305e40da81af00f20e3c322806d0ce61cec336810d03b6080433882250ee606c400883251bfe191a112c179071e06d403c82010ce25e041d54201afae2cdc127811712710046008866d0bae35020edc66d0af60e6400a8d21086a13241f897ce821b089408641af8ae205e45c89781016e01b2086c43906b901e60bc857117225e040368079016f123c300407982f201e4124818302fe06d41c7805700da19cc2f681790c8a0bbc11887430e761a1408684a1016e19b41ae410d9f56428c8af905d029e50ba05bc1390ce61cec250844f049e117408982d280f305e40c180b5016e02a402b8571071e2e44036867306361b6c18986e32a8601e408682a916fa4884b5d866f28f210ac1e0852b09ae18c4247844b107622bc13f8376821b19140bc989f071e060c18d857102720c4c03c806d0ce6015c13a95432be60f7c37180b50db61cec1e6817f036a2e4417782310e865cbc12f9533043e0f1c0868ef703b61a9c13881ae83b71d0c26b848f035f07640d7868521b1076634290fc835f53543e89678821b05fc39d87672ce204342d68646821b147c3234057871e05e403686730e36199c02b97db0b82106cbbb974f154660a202bc6670e3605e41c7864500da19cc02b810d2796469c0ee825d0402609a086d4b52f5e1c8a02bc1af0e3615c43228179071e15bc03686730e76087c67481db050e21ec6b6829d04ca015c086802b0c360764c8f827100210766aa5871b03120c24bd0851b0c8d045e186954306f60622086c139006e24e4a7c810c80af19cc15481d90e361cec01983c507820c2418781172746170c21397eb273a2e4426b848f112622bc3c78056853b02d40c197550db6))))) (q (q (q (ReplayFast.packedGroup 6 0x38fc0578e49083e007c04381e70f2602542088e50815f000c6c180af020e368a057ce4500de37040238da3015e000c6c18199032e38f47268d43081e39544548e1d0006360c3b3817f1a3a037c0fe94eb1bed02be01e803b04ea358a023c0031b06011c6a181971b45011e72680051c7e000c6c185010a125a1c7214005808e392400281ff0102358a023c0050b2a16440578e45084601bc6e0816b008e4aac1ea4047815e3914211806f1b8205ac07b807b03ce02046b1840d0802011c7288e430fb21d6492187cf1c3a07046f0406980d23702057c5950b22001420483d3088a3474037817f1b8102060bd8080812b000c6c185970b26059c3408c6b1c3a32546fb4005800a02066e0806f9b4601a6001818b1b0500660c18d1c800b206c020801900d2392426c80051ac501a641187db008e207c3d08817103601040018d83009e007c2cb859500d23914c1b80d101ea03a407780731c12350c68e806f03ee07c405880951bee38746f082310f0605f407f8d6280d305ac00c84d31925011e0018d830b26102c204840d080239247228e511c8605ac07b88fb0eb2490c6fb8e1d1bb2378200cc8170f76000c6c180192a52358a00cc81b008200160018d83009e165c2ca81771a3a368c04b81070f05000e14f80051b4604040018e3f003e164ca308501003220a43248e430a2e392426c953f03fd00660028da30202000c71f80410b2e165440e81ff1c92145c7218053029500166e080192a62358c0018e3f081613640a888170f765ac46d14003808e391400180051b82161c00cc29d1c9100166d195311ac600647048d0702ba51849fb8033006200ac0028e5100d202bc70e87170fa6583c3db8080800b5184280815d003238240238e450b2a164c2c881f9082219e42f0888f104e39341f48f831c85000ea9880471c8a006470485930b22000c0ae946127ee001442387d3015e39440fc84110cf21782057c02b006200cc6b18d0700d2387438b81f70382583c6f0400580064fdc0158031006651840ae8da32a62358c68387b7000a39440348e1d0e2e583c040d69b1bc101a626596c101020c3c38f9748800b218400194610a0254c46b1803d003238240238e4501ca007c0fc8411028a074c72440038032382400f8dc1000a1f2c0014005853a20aca988d631b8200f40238e450032382400f85950b26392420780691c8600141f48e1d0a025712034c0471c8a392420787d3108e20b4a988d630032382407280690a024eacae284511c3a126c0fb81ef038219cc72896931bc101a67248d631b4604046e492c2808f341c0238e49083a4aec012803309e60f6a023c41d0032382400f80691b82011c05795311ac6035c0af8e1d000a390c1de95151c9900160fb80e100a610140029277170a14043db8533028603f4bb440058b2a164c202800481af54c403d80f3031102be01e803b1ac634740ad80f300f501361de9764808f079c045808700d2370420e80191c12165c2ca813b028254c46d1802b01fa04442808d63008e00f470e869d133e39446fb841300a201344b28d43013a1e0a034c41d0032382400f85970b2a05744fc80f703ce368ca3093f72a62140401580fd0222358c01e80471c3a1a744cf8e511bee104c028804d1a86035c04e9228809b165cb76878b1c85011e6b1802b0b2616440238e51041223ec6f08df705ee1f341348273018e350a023c02b0a02107468385950b26104c0f7888f104e0fa47218da70965006600c816d1ca900fe10582868033011c00c803f0a0237047228e490b0e103c0718e491b82007c42f81d2807f011c6e0803f1a8606346d1403f807e34740238dc1013e254471e818f1b4500feaf580472fe900660238dc123e63874722801f0b2e16540b0841f007e39441068c69099a350c078804d1a3a00ec04a8069027e57ac07e8d630032134c2aa40698a2a393201fc16101c6007c2cb859503f6104401f8de1040a01ec64280f11a863474026803b2aaa02540a285030f0500fe0fd803f028a57ac6d18d630faa0702023d1f31c3a011c724841f015e0e540a48e5103c608146fb8de1282600fc2c9859102160514034882e808f03d40ae91f31c3a391400f85970b26103c153804700f637dc0f3820d040a01447288de103de00fc447889510e201cc3eb867d01b2075468e8d4304d2536a153c40f02ba16542c98421082a394472181ef2db6223a14fd5311ac50a764758e4c850f107407c96ba83ff102c0a841c18b2e164417b81c083df164c2c8872703f6104c2f141518b2a164426c83d482971e1404b817f1a3905260ff8394828b145c7218053003e042c20396f8821716542c985010a2e390c20383e8806b583c01a959080df07ac0f78e09015e394200fc14b1b8205246c1814f1ac6042c0aa8e1d02ae392403781451a0e16542c985912bd6007ca8f850109a613d472196a11c7d052e1438e1d02a2052c6b195311b050a1e0bd8d63028e360c0a98e491a0e0d1c09c802484eb05dc68e4265828e00f402784052e11093e2ce8324849700cca9d42499d42063c0ca8f18844b0864ad7421f91ae23941769270840318c4125939283b7192cad141b5873610c40b9855f0d821acc35d86c32fb1067e0088a9882f30b0c10f98928237046c29e84dc818b1df43de401980325962053c57100cf019c1c080a70272) (ReplayFast.packedGroup 6 0xf4027879900d20edc092403f81d200640068fff01623e7c9819509005e024c773803f00ca01a4038c1e700e605a403d406981fe051c02796f080cb03a4a11400b803245940068fff01621194a8497231dce1074212984b0015018eb7d8ee72092018c20b972280c7458414c804d803200347ff80b11f3e051c8ac984b088a01a201ac00d1ffe018c824806522b600648b280b11f3e00d4026984b001a3ffc7308265032e01cc4548f4680cb00d4058801901a2013600c9165001a3ffc0588f9f01fe4b0c207840b082610148b0915922d201348ad4035803245940068fff01623e7c07f8147009e14048b3850922b600d408f87b700ca5aacb4180d322c101960068fff01623e7c07f8147006a047c3dd886300324594284915b22ce140472c80710a92020484180af226a61d40fb81ed083644548798469011201941408328815f02bc8b481f929f24452057c00d1ffe106c14580959e8e01f60cb9048806b00648b28535188900668b3800d1ffe412400c818b210500668248019006a03648b0816b001a3ffc0588f9f01fe051c02781971e8e59c4795927311523b9c2378083226a037c8ad81f73191006601a80d922c200347ff80b11f3e03fc0a3804f00fa05ac824819703323d1c8aa927311520a5c041913521e6361407283270f32047c70083ff00321eda03ec03501b2458400688c5001a3ffc0588f9f2106038c13480ff028e013c08f87b70f66064c3f487c722aa069c1468297010643cc0f597cb092a0aea01ac00d1ffe00d4031c07d210500d60b584d301b245840068fff01623e7c07f8147007a013c0bf90491dce065c0cc80df22ce3d1c8aa809524e622a48ad8083226a100c0fb80af24ee018c86887bf0a02035c09b401985de00347ff80b11f3e051c01e804f226a4bbc00c808301ca07dc93b96ff0822456401a916881b3108c824800d1ffe065c0779166816305ec05840d385464562058d08301034124006818b1ffd01f60c59048801b00348b3406fa106036c06c8ee6801b23ac006406381be01f43cc915909a63792006c00d00c601bc77380df11224582031c0631dce01be0bf800c80c7018c89a916502b24124006815d0102456c28f806f2e1657ac01980fd1f3e54548b080d100d211148ac80b100e61e62068c4d32dae612a040d0490076018c89a916502b2014c20280d124ee1edc04084d32a623e7cc25969b2ffa434417783dc8103018c89a916502b2101401d805301a249dc3db9049001a545c04040d1a092025c0319135001a05740fb81fb2a6201cc88a9169007e15448b04063801a5c14a70403fa2b2612c3d3400d807e57ac841800d11d64c44824818d1e8e58240c4400d807e5714068915b007e420c078913502aa034c8b2806f01e611bcb438e8d2a1257ac8ac984b22c23b9c0068063131903ce068915b01a645940379083007e03c427595eb0019034e068915b2092106401f9083031a5a441258f4681a323ac01f95eb22ca10148418053007e03c4ae2800d9f3e00f4841916502ae0034c2592bd00e744d40f980d0801b420c01e8157257a44d48418157034e1f24006403fa10603c428085150a3e45948ad815700a61014a988f9f007a00fc0398ee701a650b41eb40d181a24342069d165080a014c8418157262203cc8419165262244d47cf81570106034c0fb8b4912161edcc259517209103ce89a8f9f007a4594ba8916930ea07eca5784d33072612a039d5310a2a147c8ad908301e64c44b0480731e8d03ce7cf9165080a1404a1692c30202412201fd049007e54c47cf851522ca147c8ad84050a020404480403f9cb213fc09c80f702be54c47cf851522ca147c8ad840500a6420c078931101e61a4c8b49049020200fc04181f92f964df4269984b006636c201fc15f01e61a4c8b48f9f007e3a94c2581f521a103dea98818881e3038c06d80d522c23b9cb048f4681df5c8c7a3406f881e01bca8a916081a73d1c8418073831a4122005c14d0a1245648b484070076013c077911500161c3c505881b102e209c32488010b4e16a42e8845121e6034c039400b809e45a48ac8509029a03bc88a8407007603c4413885b0a8a176c3c480db210605ec00540f181de4454203803b0c9220042d385a90b8e172422890f3295e034eb4280d31e8d03be203803b01ba07e43c98789295e2074413870f0b8e1922005c5311f3e612ca7c853130ea002a06cce5901c6038406a9161222a3d1ca79824704aa10ea06bc327102a43ca068d1351cb207b40fb81fb21e6445412191688163014c275968722b502be7cf81b7226a4bbca978a34812b10642898cbe810305ec7cf406f880a102c8ad83bd22b101a60819516808f19cc428401f84125c94af44019840a0e52002c41d01e65d5a001c01f000a38fc20e806f1b8203dc251845100d2392402380031b0602046b180ff0032013c2cb85950b2605fc68e80951c860fb44148785012e368a04ac01f08c23932034c0051c7e13b40028e3f003e107403782671b81006601e803b0032358a00fcda300d2001471f80af1c92107c72280031b06013c00f85970b2a05ac6d1810702fe347401d80df012e1e143c187b10162350c074807b03ce02543c98d630806545c6e48e428163000c0cb8d82812b16542cb80031b06368c083817f1a3a00ec02780970f0a1f6472280df000a)) (q (ReplayFast.packedGroup 6 0x12c54a85710ade306c5fa8c3923be21ac9688259189d01be008806e81c71cd48d294070f3901be2b88a8680d31454152404b8f2a01a4025806f020e00442bd85770ae20bbc0fa86731d6a1bbc07189e72ba62f92083c56f00d201bc38e804b05de00442b88347024e07f4083969d0d1207dc76e8ba502e6410a083c06900de012c38e80110ae2049c0fe96cf05de0d1c33986ef26aa0eac166811700ce041c730863302a2442c88982f503d105467698151186907f617783470ce607f4a388067059a07fc769910a83ff0d1cae98efb2215049e0378069009615c4008871d024e07f4a388067283a574c55941fd8dde1a2407195d30621049e0378069009615c400896cf0726049cb4e868903ee2a1c5d28d45182907de39b84b103ee1d5c0978a7c83ef0bbc1a38f0308822d447188988824f01bc025867300d2049ca0e811709621cdc08382ab159e351c573410794fa2a44c5a8a6881c7019c5438ba517f618cc16d817306da085432784312c661b0435d856280df01bc02586ef0ae236bc0718c0f0ade3084083872d118248fc8ef84d6820f1c345af40e3809615c43858daf00de1bbc39688c90f1e041c26b406f8ae20ce43d5804b8ae2012c177856f03e9012e034855b009639846d78c1900ce56742bd8011174a2fec54382db042a0db421880e28097156c008804b00de019c5438ba505b608541b69477101a21b4a2f8be680df0bbc1a3806909621dd439b86ef03ee22fc037855d10d207f49948b650dde0ce4386891f0e5e38c471685c30a9e4fcc408857b19e507f65ac870d07f22fba037c609111610bc99d8b5900de2fa20fbc73724c64cbc2ae8b590c1224820f4c4b10e6e1bbc29184dd0c1210bc424892116b1012e1778c1900222a4c3ab8bb1068e12c439b86ef16d2340416c870d0096241442b8bf31c62180c3d741db832e411a0a8c70903b501a60349872814f15bc54540698ade029c00881e900d215c45d28c89150d029e053856f0ae2304473088ad16c1029e2ad80a700d31c1c3778d551cc201a417881510c0a148a0fac1f5187207f461e8c33037616440fb8ba9068e3b4c5b097cd186a07fc10285c3042108166108c33187a1c1c48d8c370cbe5244a23831d0b0643220ffc2d90e0e30c439a86ef0a6e3bac46088b3095e029a0fecc33037608c461c8ed316c20b64386891b186e07f42e381ff0e3630d20fec775037618e437c8a7706d6398437e8c1083ef07d40fb8ed303f907fe6198c390b86334c2e38c37186a0904443881125b603e46c541fd98660db416d87ef0df20aa42e18cd3048230da0fbc35119c507d60088a8a83e7004454441ef8cca0a0a0f6c64d0bde19ea0f5c2cd1dbe020a0edc5cb03b5079e009834683c70e6c5a8406f85b201ba0ebc31117f501163a4874b0d6a1adc2ff804506b50226044808283ab0b6c37788b483a701fc56b41c18ca2124a0d8c0131639069e7508249207e06347a041a39e5240fcbdf907682fb3b7c98d83e7011105de821816d9e86063483d4169a0863d0c0cb8ff482cf049c60c415face20b0ca794017802e1e220adc13906020d3a03bc07720e505661d3834482af075c57741559cc21bb438380690962355416b89fd06660c5c42497f2807300e42a741518dde1c1c39a84b12fe23b84082c6c10d8604120a5c48f1559052645e856a828f14449ba41458d0e1a441ae4137821604dc1718f1b06cd04de0a2944128da04dc048c2e324c204e43a0836306ce5594117862701221da41a7414585c60c6c1b38229049a062209fc5f1185904a63a0930901da1384057410ba7ca042c09f81b102520b8cc1a836306ce1da403d83b482530b8c56981292afd04fe3a0813905c60d3c296874102720b8c1a7813f0ace08ba09fc1391ebe15ca085c2e302724f947af8525021615ca09bc12d0ae5049610294c4824707341dd411ba1f626ca088c1f903d64412085c4bf09ed041e24788668207235447193b881ff2bec58240fd8c220a8203ec17f044603f407f80f704ba06dc111988d00fa2cc40819781063a068c2f6877922a63c8471c82b68207088cc468b3104ba040c0d197810639040e111988d04fd03fe1118b7701ee623403e8779068e5b7ca00834d10a21fac5c88013188503de11180f701fb1b5c1b340f79662088cc46807d0f021daa02dc73d00b503ce0e88bf081e3314c61e8c1f26522fe2077c7770015039646c870b0a6e1d3a071d28d101e51da06fc21506e205cc8f1896706b621b435b88d912b503668f188cf24c6259a06bc75b11c2201c26f886d10f9034e15682af24ed008e166802281a30e44a7a800a81871704bb985bc8123159c04840b1ab2a60e435640af819a198c1c24095885a1ce410c94250cba226a049c6fb023502261288c2881030e5c182406588e60192013c73d004d01f63a08ef880f7189430f407391de143a038c0c32b7d01be39b812280d31cdc63a406581d60b52031c3230f5101363678830807f0d8c01ac2eb27ed006609d81410996044427b400d88ce14bc30f844e8017002c037800d1ffe02548b3817f0016396477380df01ba458412791148017002c7a3800d00fa3ffa005d1670032459400583ff081e5c8c8b0400b806a0064031915b0016458498880e9209200fc228817f1dce01940268035003245940588f9f001a3ffc03880ff028e) (q (ReplayFast.packedGroup 6 0x2c9c16c86f51dde30e2176c1c90dae1da43b0857905da0d8c0c0812280c70bdc3b087690e3a1b5c3648063004e00640a1808500565edc063812280c70be417b87610ed2042c38d86d700c647944c382b3026a3fe217cc2f70ec21da436b834729ba479c9e8837f306a04dc16342f782161c7417b876305f214dc07842f9a336153c28c93d70566454217bc0f1021614dc085871d0d9204d417c802728260bda17cd0170a9e14649eb82b31fe90bde757906085eb2a54078863d0e36315c2c9810b18720bd4575821317ea4cc432b886a85eb1b5cbdb42f187422d7a176c2c106d1042e38d871d0dae309c61582f11512042c56f983506fe16c458d97cd1849042e176871d05e22a2461586e90e36309c5af810b06d64d6c46b888d25ee3092085c71d05e20bb413480890dae0bd4085861906cd0bd638e8b5f0e36309c0e882690dae1d843b18361289e0e8487b410b8cc22a2400583731636042c09b98bf0d550bc6176871d18561c6c6138b5f0dae088c1788adf03a23414614864307064fac3b487630932440a178c6d70752528a176c71d00cd022613a808885cf359c9c3945285cb50940e942df9cc23baa16ed065203e065c7b042d584f2002a169cabd04990b1e14087e4858308a49e94127959e2d6c5b08d0914f90046008812682fb00440be413f802204fa077c01101dd031600880c4857f00441f242bb80220eb2159c0111e4109860088260855f00442e642a780221cc2152c01119b10a8e0088e0c85430044a7a429f8022213214ec011131d0a6e0088840852700446dd428780220d02141c01131390a06008931a84f300443bd427580221e02133c01119ed09960088c5084bf00444e1425980222a5a12ac01117ed094600889c6849f00445cc424d80222db2125c01115d909260088c9a848f004465a4243802233c2120c01119b5089e0088c58842300445cf420d80222e72105c0111a0508260088bb4840b004464341ff8022302a0fec01118cd07d60088c9c83e7004462f41e98022329a0f0c0110721072e0088b28839300442b941bf802231ba0cfc01116e5064e0088b8282bf00446684159802230720aac0111949052e00887028233004456d8adf15da2ba42db8adc82273b0c759818b1d71039e06e92c0813f00440f2860f2a620624b3897bb02320accb2f809f0efa45d204fc0e7013e59c40af8113044e55ac93680b923ca5d6a089c15f01ce5424ba2809f2ce2052c14980b9091a190c12f86a909ca25544998112829759c465e94f2823300440f2860f2a9654c40c49671013e5424073934f2d9e050c0a080310116078405c8cbd0f0104360088c46820f004461d40f18022318a049c433270e5082001cb911a7e0dbc63b88d510aa000ca10853316e24fb45b240039a7e1bec1b78c7711aa212c9d381190bca12bc0498a510e660b6c44088550a02153c299870b27c24accbd584b70fe6182c2fd8003081a0cfc0e58597030e06046948dcd012e5f7a068c6e90e1614dc35c97d2814f5f4c46b8897100a18bc24495d504de1b0449140738e7a0ed40f287630b3501be00880d080db004413c4067802230b202bc42d09f5008e008877d0045012e16681c8802301bc03680670022015c0398aa7154a012c3ba8af914d9015e037805700da019c00880f1152501ce0368067002215c45c880a7020e232c54a80110ade012c730807314e5041e0378067002215bc5608c5d0296279a053c06f00da019c0088abb1572012c4658a7080df041c037806702b101be033801100262a1c00980a71722019c008806f0b722a52037c06700222a0a02bc06700ae07ca036c0a700da019c0088107152a29ac037838d02a9029e03380a680df019c037406d833e019e036856f0ae2304403381fc81e315ecace406d80da03c4269856f0d1103c602b806d285a03c42b78c2117d630e40fa871f186a3d3461940f18ade041c58e4089859a0222039c865162d01b60c9863f09a650b40868073037e03c40f486cb09a6232c0368d0a81e304340df88cb00e650b40c9805701e218fc6158c2700da30a20dfc193021a06fcc7341f582720e0417183a280e7064ca16810d037e01ccc7384d3119607a42dc8c9683d32dac0408bb280e7134cc73813905c647ac1c098350e3615bc1d18073078506fe3a98b032cbe0e4c1c094c702aa2b52086c107037e064c5938b031cc204349948b0c837f064c0df810703ea07a43ee8b20837f50b40c9848f020e279c59341938326134c3004193820e2c5402b8be901e22fe41c3815517e903c61718139070e1c741d140578f2a15bc0838057163a15c458c8533162a4ca459040578ae214042b78139071a015c0ff8f5f0eca36bc998926310e6162c0df80f1266221a442a87111606064c2a941bf8ade019c0df41ff8ae2015c2808daf03fe081428084d717e508169948c4f06fa31320ffcc1b18320df45f341fd97ce2e940408b5c80af15bc6088beb00ae30dc2b78c39269630ca02bc0110ade2a2c5f5863f182212bc299838d02723d7c61e8c390e6a1c446199357113e0f3c02b884f05ae06dc464831906662bf20fbc63f0af90036006829a83eb041c5924159802229aa0a5caa102962a6c2448aa482af05640ab410f821e2da20f4c107165505460b0854a824f1dec38e985e822f4dd42b48510814f004405341078022) (ReplayFast.packedGroup 6 0x62b402186f506e60b64c2c88d7119e24bc0be8adb107216bc256849d15cd059e1c1816683d72b6c1258ae31596616457041af84ea519a0b3c275297503460c0822e819f08dc92f403384ea00ca05fc48908b10226126843316b900ce04480bf006609a408780cf01a23cac94f82711a9903460878a8104ae033499f8e751561033e4778142811302240878033000e09a400c984331360e4c1a380cf010652d49399535028255040688f0504a503461a3810f18fa018476982b30b6207240d78135268603445b840cf868e001c13481df019e0434159827b00cd033e37497d3019e23546118b63163e1fdc4514139868e0acc09f8ff8819f1ba4be988d5119e498c09c80cf119904e65af80d116c1033e44086e91a0a239c77a40bf8112043c019800704d20b440f980830556200cc5682ff068e576453e4089806609a400c84632f0202fc08782d1011207cc16380830c5e1ba44018ab30d5e16dc0f584c102cd02fe08797810032118c019800704d24a3c6bf82d1011207cc04182ab1006217453e4033aaee0064019808582720b8c1bf83a2806709a499d834700663c141818c01017e3d1406680cf010a00ac09d8252860709a47958f45017e3002019c34704d24cec08780331e564a7cb898efb04e2451a019c3472676043c181803317fe3b4c1934033a676043c134832500660cac3179359108a25843fa818b031e30245ad8613162d0cae0ff95d301e10c961a3933b021e0c940ff82b3064f12242824325821e18bc0d78745014e23546048b5b1df62c5c1d083592f363012181c347021e0c0c83f8efb05664cdc0d78b38820b1aec08240d7873e035a17bc2bf05ed06461c4819085db5a74176426b8cda09aa0e0c63103810a7e048946c850b23b40e5427d8c4a09f20f9c019053d043e0878bb103e60c941bf833c83e7043c5d8833f07060c9c54981f3164a1bd41958c610676233c93188d7100a0a14621832510ae042c5f98ae907ce5094997857d1852301c256807118a90cfe192833d84ea002a19dc3250e9207ca087c28506a20c940f98b69021e0b84a0a4325850a07cc1928173189a50145f9432586762ec4621833d15d20cfc41f834118522fcca12832486830cfc4298b69050a359c62e433f850a179c0f9433d86d65ef219dcc6106572da414281f32916489c5f94327a89207ca191c4ef00490a1661b856d183207cc193828503e61bcc1918c61293a2da438994cd28b50c8e1918c29065315dc1418eb5094209d48cb43258506301a142c32515d20c8c61481f30de60ca4603969d18c247141428c36865307cc62186f317e64ccc29d8c5c864b07cc1928327986e4fc45f94325864630a419291c5180d0c9662181f30de6197405f8bf3265a4d22191cc4303e61bcc5f9934911aa2154a108b68804305cc010836f05b617fc2fe835b101e5e9203ec38300f90c8625a943a863f4b7cb038be886375d9c0e141f199aa54c43f340e783e2039a08dd4f101e10106020811a85eb0bd479a41b5820e07fc10481b50495078e58481e3159d0c5e4b78173134d0c5614b97ba81d7261494a4031806203ac78d4313845a1d12129d04720fe062c7fc406580ca094a07cc0f91e390c468328199203d0c3e657913e861b08d451d430984ea020a152c2a517210c163838735095e6094bd5832111650c061d494a5009a0614bde41e783ce451a15ac86f11b60ad217fc275011214dc02542f9ad3a0ea408a409186fe0242164c2c91b6d01f641e807c84d715ec23d4191825a130c262826b032108de91f878d16aa4caa073c23701cd0bde15d8b1c85eb3d742c38f588193603c06442ed80fe2e82174ca1d269109fe0dd88250fda52348de838b05fe07ec2068d26847708ec45c41df85d22c9c168867304ea03c45758bf50086235c40281df187231143fe927f284a30220efc2e9164e03c416882a917ea010c46b883903be02a4c03848f1889077e3398bf503be06dc627831d1c7222ec2e1827f2fb63192174d78105a10b9e37a871908ed0b4633982e6824f15e427389f282170064a3840c7a7ea4df2031cddd021900ce0ac8b3918322b740538bfa80633c6c16882e8804f048ca3080488033006462280270dd22e44085856d18624d0c5f64027821a006600c8033004e042c018806314f9022e093824c80c71b5c031836b0116466c3b4836281171b5c3b1836280c71c6c031837f16d609345b38b072386235c96894b916c9018e005876122c500ce01380190dae528c3b487632336042c018c53716d5009e013871d282650242718c8e804f1c743b187612826502430740198e3a018c00c94132812009c3b1860e804f49ac08540198dae4dd4031810b004e1d8c935876302161c7436495eb0032050cae28621011600c40e387a310fe2c9a013c0630e361c7436b86c9004e1dc413a82ed0032050c0468085006600acbdb8369018e0fec313847e804f018c01382ed80c61b5c1b181810c1d009e36b86c9004e006404297b7019a0792173c2750095018e17687610ed2018c08587050dae528ca52856d06020b9c34582f90e8a14dca2282f685cf018c3b483010dae528c085934305ea0b9c54142f58ed20bb436b856d29460bd2180c6e90dea511459342f983d61a2c17c86e918710be63a288d90f1e162c0d082f9026f0dfc09b42f991aa2204769872d05ef)))) (q (q (ReplayFast.packedGroup 6 0x46dc32683830376057c07e87070726489447288972ed620e4318848f03da177401986ff01de11240cf864d0e0e489447188810fee1774377835104620de4409803328de092c128824d05ae0484069419f872619341188269068e53440d281f104a2098a07ec0330416090c1248c450c9a10bc318848f272a0c2c6158839112e6014ac6976b0152170c15481df166203f447e829d052e511a0afc033236e0e4c2b68b9101e2057c0fa82410422123c7308aff1dd5057e27e88e31102057c0cf82df17cd057e0de950702bd06ee0e58b27006606ec76788cf234a13f459541bb80662cac1d28b0682e30afc00540dd81ba0384763405180a2013c7f24167803200cc15d40fda8fa097418e80fc828f1094b9140f7a2ea066c7b040e381b2260a05ac6f308664eb49d3408b83d61ff408b82d080fb038c45f4037987a2ea446f8b6080073c147938011000600dc2b68ed3056604549a49343085e4b949a088cf0b6201f444492632d3a4b7c9978f0b02e212ec00185b1097e00442bd8071056604549a488d71072292c0b3842f0c76114404582b71dae051c10b80b500a6622205ac2030b56171c5b540378022000c15981151df63c9c9a480b50906235c46788d9100a498c3c792fd0b1a063496f803680fb0acc08a80f7268e3c52008d8e70566045403e80111e5e0fda03ed8e700060acc08a85b12bba00de2b68ed28023639c78282b3022a004477d84d11e4d004600885751da6639c78282790006134c15981151e4e18ec9a494a1244e4d0446b88d502ce0e4c1d292cf02ae1d549e087e1160e25243a080370682181c36282b714fa09fc0dd823c8023000c25f98e7056615b40388ed31e4e489c941808a80070d0c00883931dba0acc08a8f0505f234fc15f80031e0616c416d91c51e4e3bec24f933309aa01f446942f99dba3c1417c85b11b5e0acc79393ed056d0be600882f907523c2c7828edd05663c9c9c988d7100a50948e28efa86873b7476982b327e23c9a008c2f9068615dc008984686870be478282b3022a16c46d780030032618c77d93331e4d000e76e82b31a7e000c78142f985f2639c1598b6b074a045459d863b1e4d0be676e82f9285a639c77d897d1e4d0be679782f931ce3b7415981151012398413c8ee304a6040c734888109024c2c2e1817d1e4e18aca2d82b7238a0e949f68b5e85f3639c76e82b31da63cbc9da40338ce600ca011c6730045043e17c810e806300c4087404b8ce6012a09bc137021d0b26164810e857b0af40874145828a043a02dc05b021d05260a4810e81df19cc07741298252043a058c0b1021d02be057810e818b19cc062417982f2043a110c221021d0a16142810e86831a3c08741ef83de043a13ec27d021d09de13b810e867f3afc08740018002043a19ec343021d0cee2ef810e86633a0c08743299e36043a193cea7021d0c9668d810e8637166408743098a9a043a183ca03021d0c0e3398a5e850719cc14142ffaeba043a179c4e5021d0b46270810e859b125c08742c788f2043a161d2a3021d0aee937810e84eb19cc13a42ab8d42043a140c699021d09ee34b810e84e31a4408742578cca043a129c663021d07ce330810e83d7190c08741af8586043a0c1c6ab021d05f6352810e82331ab408741158dd22cba045cb2316ce0ce462b40379e4e046407b836b056e05f446b8839022a00dc0c195652f7a29ac78581f701166174591411582fa233c8d282b301ee0dacc738f2f29421d541c9865b2f763c2a01bc17d119e469446b883925a2046407b836b05660bcc08a97830b86060cc738037035e4a0ca48833916cd060e159863b0066060c05491d504ee3bea0d7d8e7006e4a0c90f41838066190ca80417da7aa0aca0b3c4bd119e498c997414789160f2c223408b9e160acc2ad8efb0116342453583391529046615985b102322c9c3748f2726860aca08cc2b30dea4d0c793411585660dcc54a833905a503de15982bb06de3c0a05ac0f7016a3b4a07bc2b326ee0acc32e8f0b0c0e18ec29880f712c23b7408a86e9283e575446b86c5107208ecc6081d307920c0208ac2b30c76181c32e8f0b046e1fd424180cf2682193c0878451164e1bd44b993492baa074c46786c528ce0ea408a9263039e4b7c0c5833116d503de24182b30c76033c327810f05660a1437a9349119e498c0c792de816b19747858607056602d42d881c5164e1bd499985330ada3b7205ac63b30ca0e4c1d481d312e60efa03ec2b30c763bec24188d10e9623643c78589119e469401b842d11ae201435886bf0e4201f422a84570c0e1974785819516d6388438c81d30b620ea4c32407d8a620f84283925d0b6100de77d98e70cb23c5c3aa4033835e01f40198ad915c2092c05a80372a6a52d4166810f107a5504571848f25ca4d3447788750a6204ec2c686750ece0c6c3dc40b5806e06bc0b382cc80fb06bc019807d006e051c1664037821e00cc0d78ae3049600dc0488acb0dea5f4c46a8855159e15b456e942106522b7a03ecae30af215dc2b68118806f06bc019803702fa0c2201bc10f0066072401b801300fa15ec570824b15b22b7c566934280fb07ac0874037870623bc11180f700fa02d40c196710a5a0d9cab283b50d9e445c4b680372576509a0bec10f1dbe0c1c4018281159e29a4247934d26824fc42988add0026) (q (ReplayFast.packedGroup 6 0x53dc08a8d73009a2c9c535870d2526514c6848b1911aa2c5c0178881013e1cac44894610b860c9c135404daf7a00fc0d0803303e60dcc54a9293150e00bc04f81310c261fd43c68312805f03a42eb962b2d9206a430c802f011a04ac1b383d90099027e115829302d100fea1f803f2c5602ca002c2a10066018c01597bd068e000c04f9531031259c40bb81a7052623ac63e800503925ca402680a0813f00ac53781ab034659c4bb38293031231f427881c880e72b2c125837314d1012e01986ff0116008e01180c51dc6012a01cc0cd0902027c2b6854f27e600e40c084c70bea4a5430b861d260a0ed40b096e900e605f204fc103019a4f1c263856d31224fcc0ec80b7090215ac94a822f013e4c141da953102c20624b7480b9025e0af41d841038ada502a066c56d281602dc5c8854f0aea04bcc6693f30a62040c2418be7028a033405b84830902095412b86f317ea4adc47f88e10b861e34ab9862b02ab09e40be41459722040c24180b717f1033606680731501040e05b854f0aea30342a781450aea2e440818c6d19464e4c46791a529162de2081c5310a9e63340a28575016e2e4409786e90e0e4eec081858b1102055431d8e67072601cc122415593a6275424341458aea07fa097c303091e12241078ee3037d02de01580330ada02dc5c841279826123c5f341258e321ccc257942110a61e34a2588b282270ec41d782c281d707f46178bf904b63192068c33d0321030e81a88b120450296317848911a1024623e80910409028e0b984b50e160b846768135072e44e43fa88530a190246244864f100a225c22a93b32b7101de04880771722028c0528b9100ee574c0ac40a59722028c1958154814705cc31786e9266e21145fd409180ee30440978b6080ef03c461c862f006602440b980e3108a01da048c033176501de0168013183501d6325859302e618c4217848f25be21ac41c88970972561cc02976b0cf6086410e85cf2b5d01ce13c82750055017681d8fe7032e3cf202dc17300fe0a1a016c36f05ed00ae02e85790aee1cf4015802d0032024402d876700e60b041b483650d9e06043ff8003034501ce016805d00b61d9c2b68b910aee05ac0398daf030200fc0ce405b80ba00b4048802b0af215dc0b5856d28ce2e44001805b00e65184115405b9e565d9c63e402d80ba15e42bb816b0ada01d43b38b91005a01cc6d782c50d0500b603a805d0ece15dc2bc873d2e0a01dc79580e926064c140d4802d014602340a2805b05160a0469e8d3280ef01742b6807517221d9c2bb816b1b5e51840ce40758ada2e44015805d0af215dc0b58daf00ea06b40c0817b02fe46543d2991f20361c0409a85ea80eb15b45c8805d0af215dc0b58073058a6132015c05d0aee57142bc856d0e7a2e441a394dd23ce01cc14895090056159c03a876109c501d60ad862880e701742bb80730ece05ac2b68daf0e9901ce02e857702d615b46d78aaa80bb07cc06881270ada2e440b5873d00ba006cc338003068e185c8218075001a05b202ec1f301a2049c39e807324fe03ac1da805d04f6003202ec0d100e603ac1da927f086e07cc09382890e7a621c02e83472a8602441fd85431af609c4bed405d8ada01cc21b98872dae034407583b5044253cc089803b24fe27cc37181f3024e2e440b5873d035639ac001809106320eac2a18125213609a413880770bee363c02e8f0926c501ce068856d172205ac05283b52b8a0504b4c87eb00ea01cc00140a583e60344093856d172205ac39e80c30752059c04880a500060d1c03a40c383e6049c14483ab052e05c41fe871b018505c60f9812707560a5c2b6872502e1049eae481270c1e0b140f240a5814a5cac051831a82e336bc0eb870123121b2a068c0d1030205c4371817b033e2b4c15f419f82f61b8c56988b1033d05c60dd82890e7a15ac21e817b02e2005415f8347033d05c636b876315a605c20ddc56d172205ac0f995c90ee619a436b817b03022b4c1a382bf000636bc897416b8ada153c9f981bb2dd205840b584c70aee27ccc339305076906ee2b6940b03e6153c26385772b9250a49f989f30036619c1578617260a0c9c1da9211037a06ec147808b059506ee0dd81e0837b62441178189017206ee15e83aa833f000c89840658c2e019407e415f822a1d120a1c279024104a6293846b140904861889174804b1b3c012411784f604a2085c279191d03f6984832481ab07fc2428254814b029422f972a81a73d1489e819b208d022ebc0803d8116088c1c183470006034c0f5805b022e23bc01e80d501fa088c1c188ef02861d0416481eb021602bcaf0817f2a0103f63a082930afe579417940d584460e0c0f5805b022e006415d82770afd00f6045822307060d1c00180d303d6016c08b8019059223bc3a080fd05764cecb458f45039200f49fb81db1ff100f62698f450a0241fc56880d503e204eca9883230a3e5a647cc914d2282451c2298c7d007a55448e440fd8116088c1c183470006034c0f582c911de1d0407e810b015e410c7a1816d032e4fdc7fa40fd852646da045c0d30706022c13c8003068e454413b858281a700ccc7380d3022a048407e928716d50486069811504da03f61c991b681a7034c01981fc81a709541c181bb02be03f431880d3236e0e4c090829b03d904862e9826681a7) (ReplayFast.packedGroup 6 0x225c41c848f0c5e0e5c3b78355282e181c306976b05d200bc2254037800e639c01b80550036008445d8c1103622a2c8e188cf234a495c5b04037806e006c61e8055183e022c0098007176e00b459586f50c5e1d1c467926323b6259c5db40378116006c0038059006e001c45d802080b3001c02a801b0042004c45d8c1080af2ebca488ba680ab134c00ec1c90037001c2b6801b003a01540198c49181a307c8e28c2f01262dba02ac01b0ada015460f8007189210cc46c878f11aa220446b889710721bcc010848f176e007460689cf13961bfc3998c651cc246c42c791c512f230bc2a780eb095e02d438589bb1d2607ec2ee81d5029e5a3a02ac01d0ada008400380b700aa2fec2bc827518364f0c655813c80ab00742b681d7000e18bcab988d90f1e02dc13a8b9126764734380402f83f2640a00ec01b0ada008422896f7003a00ccc73401d803a2e4400382010c5e55cc46b889724ce07e441c8485085a112c4028055005e0b945db4055890a015200ec64f000e18bc6098c1f0066007417486f1182900765d28007003a235c44b805724cd007600e8c1480af07e4242842d000e18bc41c844b005e015613a8e86805f10b4327862f0e66561c441809b0449006e01080070c5e1d4c32686ff0036114421684852dee3a1c10f8839112e220c02b844b24ce1e5c04c823330dd006e003864d0ada0084317801b182626644ca812717f64714607923106961c445c688e511c61adc37a805500b2038444b87f72b1a2d741f783a5293d006e01080072726233c8d2801b238a495c5ad401b8042001c9c988cf234a1934c008a210ea9001e00d8753000d006e07881fd021a62bc472889700365634010401b805e140407885c30b96006c113402f80ce01740fe980111c248fc010856d005d0176031805d00cd018e0ac80f1021a07f438398af11c6220498584710b86089ca4881ff12fa008202ec1fd01e2056429a85010dda09d4c00854f11c62384749885511021e3418280888037019ca4881ff0c9e1c7c13a80f100420354318842d2dee3a1c745801b03fa4adc4728805112e024444e826f0cd6092a00dc0330035001e0198006809b384c07b404b8ca223643c788cf24c6235c44b88390c5e156c2478a4b25be601c0e0976b269a163433d83172cce0ab473740458026013402582a1130601145888b5105ce2e9a026c0130096078415080ef07560114b678b110dea2b5c0538ba2808f489c010404582e603640224037806e2c7201ec18f27dd001e00381fc805f019c9988106800f043401780b70036001c010803d008e5bdc0a0866d0af215b415382a5202e04d4106819300f2219c127847510ed00f601780b70036001c01e85790ada0a948c8403d816e001c01e804d0ada0a92026d01128c20b1482c909f031a3d5201ec0b7000e00f413a9194807b0a940098275026204e2017c1070036019c1268209014603c200dc02f00360084318803d036900fe216842f03d100f613a986a805f006c014c3ab2d9d006e14180290aee5bdc06a802100fe006c13a81e700ed00a613a9350803700a405b857705065bdc128810d049a15b40ac801b057e072c8ae8335066e3d240c3818503020bec8c88eed2142416c29c81a5054500a61418029004218c40da80d507260084318826900fe094412f81ff020e0934216864f251a05cc04082e110d621bc11d8839100a225c10d821d300a111c21f80bd015a2f6c1dc87a10cfe1e1c6708133097a0422014c71d004218c4b6780d52dee08240ff810d005210b4125866f30ca041c946807510d611f411340298736397404a402184aa00bc5d0802117d605cc01e802d01c600a2010c03d0ada2d640178ba1162a00a401f8bf917ce00845f58bed2e22233c8ed88d7100a0b6c37a802d0c5e0e5c46e81252752181c3068be9098e27cc5f280a5031a02fa01ec029002600bc3004029807e2fe40178ba100562fac01e8ad900522d6201ec03f17f200ac5f5802f17421cf406f8a83059a10ac946886d11b25702017c03f06a201745fc8063006660eca338b1517da1bd401e8bf5045a00bc02682b5119e03943fd926317d20bb40878be5039e5754c3f86bd0d8a2d6477e94d703320cba02ecbed00ba018e01f8bf917d600cc015405d95b201740458a8280bb01741d08b5880bb0174a2986e917e9017646a88550fee00fc5fc801916b22fd43868d6717d202147938b1529ae0d64079403f8ea6018c1d9805d007e09545418ad92ede511458a406380ba00fc12a822915062d64a4588e10f1a470c9b88b1480bb022c01f404d809a0954017935b1505013637a8b14807f2d645d086c717e900c6002802304f200fc0188122807f00141d940319162000c069402f962a2cb412a4023800a00bc15082790eba01ec0118030805f00141508347000600bc13c907f31ce3cbc16983a52916238c3fb93e3208e0b5ca1e402f81d20a840018347000a09e4709970503523fe40b18f992aca0c54bdd81c721de0a34041830d2199001615095652f7a0014019970503ba071cc5f8003068e068403181f329ee01cc01f81cb04b2013402e96711e565b2401787910af6229a02ec0a1046a0172050c0c31e6e065c7ec404daa6205747098ac70366265c11c82731da100fe15080052f7a0d1c00182d300e60e8401f8033317e068403181f30056))) (q (ReplayFast.packedGroup 6 0xac618803d004100fe0458baa807b00bc37782ef002a18ec01b808b000a2a343a3821311ae235476b8b63074200541ac8c40806f00545d5402f802a0432016c09f016500a631d8020803360cca0f4015805e001c0158037002a0064014808b2d3a60ec0028a89184230ac58d82b50fe22d7c1678c24805300dc00c8021002a00bc003802b00fe00a4b678c211856517c90b941e80530064010807f006e001c00a802f006a1cf4014802d28be037c43688d9283e30ac54a871d07c6167c166402d806a001c015873d184230e45b0871d07c61ba43b7859f059a2a2a014c0190726008403f8037002a18ec003802b005e07cc08a802d068e000c3a388d5119e1fdc440926323b6517c6108c39163a2d8438e857b2b164ea477586131516065c298813103d604a47a14019802a00dc01780290032022c1d5954b2d9e309c6158adf184a62e45af4019806e0064b6783ab006e006499d96cf072600a401a84bf00e21c7400a80210c76001c0158463022a057c0028347000623543fb803d18722d845708c35163a1c34025403d806a001c48b91310a8e061c0c084f9061e045c0b64019802a008431d802f000e00ac6108c2b15be2a24a0f80df0426235c46a88cf174e3b5c9318019184e4cbc5af82f1095a0d642318b1a80530054010863b000e00ac01b802f006a134c2bd89a1184230ac56f86e9283e4b9446b88d5119e21d43f0926306ea0c7c9978ba702de12b4362808b0032118c5448b1b000a084c11f827f184900560108037005e019c01e83c9099215ec38e80070056041c014969d05da016c126808104b200541a38003208500a601b802f00ce15ec01a84bf00e2089cb6783930e3a092c01480070056041c045805304b207dc3fc4029806e00bc0148066807b008401e80070056041c2178037005e019c2bd8035097e01c4113803f04965b3c1c9871d00861fe44358053251a0822029c0f10e12118c0e58003049a012e0e894d6808707dc76b82590432022c104403f806e00bc03396cf0726001c015810705da09340b9802105c2020496f842f04760964435886f0bfe20e494b844d282e02a402a4037806a0084021871d097e00dc0ff804b0116118c12c81cb0c7e00fc1e498c1106e20948de8264807f008401b80070056012c04582590c7e041c39b803f03fe014c02c824b0426509441f923f06921b049954059806e010c38e8035097e012c23181cb004207fc24180f1060214c42c4887710420932029c0430e3a00d425f804b08c600dc0ff80f1000e00ac08380210cba092c180824d000614c43868d0e8097008401b81ff0906001c0158107007e0824025805b25be21ac437886d10724a5c02c91d501520174303805280bb201400381f308b202ec02e821504b205e40d782ff00be50d202ec0070056041c39b879b04c901662ff805382ca0932025c0370042001c01581b5007b18dc1324037800e00ac010804b17fe10b40298ba9007a2b8432e8219006e30ca01ec0070056012c0298ba900422ffc31d8c39283e235c41c91d5015263041e488d90f1e233c8ed88d50fda120c3748035008612fc99985310b1a510c0168b1d007a2a2c0bc81b70006257a029c0210c76001c015804b17fe30e4a0f88d7107263041e488050dd200d4a12933315c214c4180404b804200d402184bf0e3a012c6048c03283e23543f680530116118c5428005162e0b3c5ad40538042012c604941f119e498ca2f8ba280970084025883914962014445863b006a010c25f8007005e120cc6091d507920164374941f26ee033caea88d5119e14c425e84bb0fda498ca2192df050a014ca2f82e480a7025c06d8483006a134c0458005031a4bf422b865500a61924414879f0f661e1405696b103710166010804b107218ec8ea888b006a010c25f871d09a626fc62785910de201645d9808b08c62a54593800510b202ac8e1891715d623540b797b705ae09fa02cc04b189e1bc42c88021000e20e431d91d50152258c575817301be245c54a805586d60bfa025c02110d6235ca0f8c0928d24caa021c00700560084017803500ce30845fe8c2b0c76120c374941f046e57549a680cf2682235c46a88cf118212b4362853110721fb4931971723aa0c7c1e49443184a2c6c06d806718561ba44d0899d0b6220d439596670bb639ba017c021000e00bc078802b18724cc443688d927aa313a017c043005e001c0158c3280871bac01785370e16001c01581070c6a0084a0f81c50e2a23544678bff0b86171c44091db186a26ec38d88e906660fcc00180070056041c01a812d0c422ea402180151516085446e8b60802b00d4003873d067a034400a4043806a04b4310800700561cf41b586e1067a1c5a017c02f0a6e1c2c280813f06420082002c36b000900de39985d8806b001c01581c88067001c0158c30805f4d14010401db23e0a4c1948035003706041b34013a3063bcc2229196800f001c010803700660074009801b005e010c0168b1f02e61bd4a2888cf24c6476c1ab8045872e2d8a021c02f006e00cc5d5402f8042001c00d801d002600dc019802f00fe074c5888045008608c4025402f800e008400d801d002600dc019802d1306233c931945e8037006c6188037000e006c00e81b10dea004c0198ba90db20084455802f16c100f601e958a805f4d2446791db11ae) (q (ReplayFast.packedGroup 6 0x1c1c00684510dd20054010863b23724eec73383a50006120400c8589031e14dc96f88848007005400880210c76399c3748707277646e400185310b12162c01c818f25be56a2001c01500220014010863b1cce0e4c3749349119e4694941839f00061fac0918007001a094c236846f04fa00243a086150da2078c5d7800f03050026003836b001a0c240118137006d001601080110dd200549a488d90f1e233c8d2863b03421c1c00c8e670eaa162c20784910cb6002400a88d90f1e06842c580050076150438388cf234a1d5432d839323b62354440800306d652141d2801701d231cc5a84017800e004438386e909d603ecc40991f01050026003800500060ae40418009323e03ea004c0070006001415c808301ea000c1a9839306d631cc1e84005872605fc75d819b1c82384c75440038e0e004400185f908861d52001c0050302004400a86e90e8e233c8d294b1000a000c01a87070dd21d1c46a88810b86081c46791a52962235c41c98951d0a008400385c30e5214c400b833f030a061c6548c7b031e00242858cc520d5005e00385c30e52150429f86e909020aac00c97ff0106069400d4003802e004400a86e90e8e233c8d294b1001a000c2989365246a06540c7939908ca32a2001c0110dd21d1c46791a529622354440845b000600bc9674017802a0044374874711aa220419980170b8626ec467970f0ca6003417e8347005e015a00dc9493101005e37482071cca23042fc95bc8023007408380070022007400f8015008203c429d8159097e00cc0e586ef00361c1c006853101ae04140108209085e022c12c863f1dca092c1308003068e093400b8833227a0b6447187f711020cb410381310316170c04f8d4b20fe00fc232828d2e0a0234198401180660042020c0330396006c07888ad049900fe003957f24e6046200ec01d039600ce0178032803b006c00a800d01e24714033856d0a6e0564257824d0e0e1bbc16c807d1dd5005e00d948b003652c410640138026006c31d957311aa212c00e9357002d00be171837f005d00f659c8312800b001416a4037800a597a01ac00502ad00ce002806c80630014c39402f800a4f8a016c00504f100a600283b0804b0014632401f800a160200ec005185d006e00281fc802f00146294013800a307a008c005068e00a2006c00504f20034008829f075e004cb829401002e06047118048802f0014b82829f075e1cfc0038f2b068205ec0c08b8a802700140068011053e597c00a8f0d31ce196492d88e5100a004c05d92fd0041004e002800d00220a7c1d7827902450046002801d06a20034010801b00261614280873f0ab609e42b680111502145428f85212a62005cb4c814b0fbd005e00281cd002a32a417a818d013a4e6c8559095214a42747bf84910202054c0ba87c10f8620643da87ad07d6047408f80c11cc21bec1348247249e03fa008c005001a006c0098279005a00440668a0703850046002802d04f2542400d801d058200945ef808301ba00342b6808b0042004c2c28501000e007c99f81472e46242443c8269052e5684020811107fe58bc00890ef00a239ac8a0801722a5007ec268083002a04640308ca91d5a070c027818b029a00ec04b840f0a16039c00f906a805b001400e82c1004a5424006856d0036004c2c295310a4206241af814b09d10096002801d001a006c39f8279002a0da412282eb004a031c008813b2d3231f200ec0050036004c006873f04f2001c00a806f03d6007403282cd076212a40579767048a01a4158401d800a001c0898122803722c40068013035a0604002800705aa0afc045803100465eec0088393003a00b2009c005001a004c0c0801b05aa08bc15f401b82f606042f98ad28027001413c80130d2a005400d969902c21faa00dc005001a15b413c8015005e03e40098695121a001c00d856b0c2e187401987eb0946023ca709151000a2efc0084033800a5ba46798154805f0014006856d04f2004c34a8007005e05841838558805f0014006827900261a544868007002a1facb4c801b0292021c1d794e1026e00a6008915080371cfc36686d5098e152a009c005001a1cfc13c8007002a15945ef80fd0ada042c2b586cd0daa131c0a88daf2335003600285830052003400285830052001413c85831d36001c0d6801300363cac5ef80fd03dd006e002970504f2006c0c0817b05ba5384c8f869a8037001413c81b302ba0b72009c005035a160c13c80070c3200bc0bf800504f20084009829905ba0ebca308d4f003500be010950917be4c0c00980cb0231003600282790b06419474d8007002a042c857818d1ec254245ef829501fa00840e4802f267e5a6419d800d10f203b412b829714fe18ac0649447044e316c60284a7186900be3f584ed002500ae00283ae8053001413c81430aca01348324015800a07646188c49021a005462280472961005698a8005802a311400a810d0dd2001401993430041001600a810d00521c7401a84bf000a0054003802b163e30c42318bab02e6364a014c0151845001600a8c23005e00143778015000e00ac6188173005201149d44005802a00fc01b82ef000a00cc01e802f0dde00540038a8d26b623543fb8ae328ce043c0e78b6305de0014017870d06720b64a6b832f004206647644033802a00ca01ec015000e) (ReplayFast.packedGroup 3 0x2d001a00240158005238a002400a800f0002048c1228465282600dc1584001800e001400484370e7e000416680030302046c005400fa38a4a540908565099e575a000c009000a078c01480010aea45d2000c0090052078c8ba8007001200a40f180050ada008439f8015001e0004bb3967103d645b4774844522d62f3405898bf0561003e01480268013001c002829f238a0b1c2b68021002a004401e88d5119e212c8d2800929162d9453e85b516f601ac5854009800a15b400a91c500260082002c003002230e401080250bd22daa001c0310022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37516 : (runProg 6 (evenMask 217) (s37516,get4 s37516 0) p37516).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4471 := (m.poolC true [37, 38] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4531 := (m.poolC true [38, 49] [2] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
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
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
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
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [48, 60] 1 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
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
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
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
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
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
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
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
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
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
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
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
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h47 h64 h77 h78 h91 h96 h102 h110 h112 h114 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u46 := (R u110 Z2348 110)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s37516 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3585,Z7259,(R u1 Z5 1)⟩,⟨(R u68 Z1004 68),(R Z4563 u112 112),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1822 4),(R (R (R Z5601 u32 32) u96 96) u112 112),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2726 53),Z6430,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z166 68),Z3778,(R Z7450 u47 47),(R u68 Z166 68)⟩,⟨Z1156,Z5104,Z1156,Z1156⟩,⟨Z2030,(R Z5685 u102 102),Z2030,Z2030⟩,⟨(R Z2883 u64 64),Z6654,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u1 Z392 1),Z4159,(R Z7626 u64 64),(R u1 Z392 1)⟩,⟨Z1315,Z5305,Z1315,Z1315⟩,⟨Z2189,(R Z5866 u124 124),Z2189,Z2189⟩,⟨(R u121 Z2982 121),(R Z6901 u77 77),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u110 (R u78 Z694 78) 110),Z4392,Z7810,(R u110 (R u78 Z694 78) 110)⟩,⟨Z1533,(R (R Z5470 u91 91) u124 124),Z1533,Z1533⟩,⟨(R (R Z2450 u79 79) u112 112),Z6190,(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u124 124),Z7083,(R (R (R Z3316 u96 96) u112 112) u124 124),(R (R (R Z3316 u96 96) u112 112) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3637,(R Z7292 u64 64),(R u65 Z23 65)⟩,⟨(R u117 Z1056 117),Z4615,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1860 68),(R (R Z5617 u32 32) u96 96),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2747 117),Z6497,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z207 65),Z3809,(R Z7476 u47 47),(R u65 Z207 65)⟩,⟨Z1178,(R (R Z5131 u102 102) u112 112),Z1178,Z1178⟩,⟨(R (R Z2077 u102 102) u112 112),(R Z5710 u112 112),(R (R Z2077 u102 102) u112 112),(R (R Z2077 u102 102) u112 112)⟩,⟨Z2904,(R Z6715 u77 77),Z2904,Z2904⟩⟩,⟨⟨Z464,Z4214,(R Z7677 u64 64),Z464⟩,⟨Z1344,(R (R (R Z5346 u32 32) u96 96) u114 114),Z1344,Z1344⟩,⟨Z2234,Z5994,Z2234,Z2234⟩,⟨Z3062,(R (R Z6929 u47 47) u77 77),Z3062,Z3062⟩⟩,⟨⟨Z758,(R (R Z4435 u32 32) u96 96),Z758,Z758⟩,⟨(R u15 Z1570 15),(R (R (R Z5509 u32 32) u96 96) u102 102),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2581,(R Z6250 u77 77),Z2581,Z2581⟩,⟨Z3375,Z7143,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3684,(R Z7347 u77 77),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1101,(R Z4656 u112 112),Z1101,Z1101⟩,⟨Z1928,(R (R (R Z5633 u32 32) u96 96) u112 112),Z1928,Z1928⟩,⟨(R u117 Z2781 117),Z6538,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z304,Z3859,(R Z7511 u64 64),Z304⟩,⟨Z1211,Z5168,Z1211,Z1211⟩,⟨(R u121 Z2115 121),(R Z5758 u124 124),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2926 57),Z6787,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z4303 u124 124),(R Z7717 u64 64),(R (R Z544 u79 79) u91 91)⟩,⟨(R Z1415 u32 32),(R Z5394 u124 124),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2261,Z6058,Z2261,Z2261⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6983,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z888,(R (R (R Z4460 u32 32) u96 96) u124 124),Z888,Z888⟩,⟨(R u65 Z1698 65),Z5532,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2665,Z6309,Z2665,Z2665⟩,⟨Z3445,(R Z7182 u77 77),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3729,(R (R Z7389 u47 47) u77 77),(R u4 Z145 4)⟩,⟨Z1125,Z4716,Z1125,Z1125⟩,⟨Z2008,(R (R Z5649 u32 32) u96 96),Z2008,Z2008⟩,⟨(R u117 Z2834 117),Z6581,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z351 4),Z3882,(R Z7566 u64 64),(R u4 Z351 4)⟩,⟨(R u57 Z1248 57),(R (R Z5239 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2162 u46 46),(R Z5802 u114 114),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z2943 121),Z6837,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4350 u91 91),(R Z7758 u64 64),(R u68 Z581 68)⟩,⟨Z1495,(R (R (R Z5435 u32 32) u91 91) u96 96),Z1495,Z1495⟩,⟨(R (R Z2319 u46 46) u47 47),Z6126,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3243,(R (R Z7035 u47 47) u64 64),Z3243,Z3243⟩⟩,⟨⟨(R Z967 u91 91),(R Z4498 u102 102),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1765,(R (R Z5574 u114 114) u124 124),Z1765,Z1765⟩,⟨Z2689,Z6361,Z2689,Z2689⟩,⟨Z3531,Z7221,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3593,(R Z7269 u47 47),(R u1 Z10 1)⟩,⟨(R u68 Z1012 68),Z4572,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1831 4),(R (R (R Z5605 u32 32) u96 96) u124 124),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2731 53),Z6453,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z170 68),Z3786,(R Z7458 u47 47),(R u68 Z170 68)⟩,⟨Z1161,(R (R Z5118 u32 32) u96 96),Z1161,Z1161⟩,⟨Z2038,(R (R Z5692 u102 102) u112 112),Z2038,Z2038⟩,⟨Z2891,(R Z6670 u64 64),Z2891,Z2891⟩⟩,⟨⟨Z410,Z4170,Z7635,Z410⟩,⟨Z1322,(R Z5317 u91 91),Z1322,Z1322⟩,⟨Z2198,Z5923,Z2198,Z2198⟩,⟨(R u57 Z3001 57),Z6908,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u78 (R Z699 u77 77) 78),Z4406,(R Z7824 u47 47),(R u78 (R Z699 u77 77) 78)⟩,⟨(R u78 Z1543 78),(R Z5479 u91 91),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6210,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3323,(R Z7094 u64 64),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3644,(R Z7298 u77 77),(R u65 Z27 65)⟩,⟨(R u117 Z1064 117),(R Z4628 u114 114),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1865,(R (R Z5621 u32 32) u96 96),Z1865,Z1865⟩,⟨(R u117 Z2752 117),Z6509,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z228,Z3828,Z7481,Z228⟩,⟨Z1182,Z5139,Z1182,Z1182⟩,⟨(R Z2081 u112 112),(R (R Z5735 u112 112) u124 124),(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨Z2908,(R Z6730 u64 64),Z2908,Z2908⟩⟩,⟨⟨(R u78 Z478 78),(R (R Z4262 u32 32) u96 96),(R (R Z7686 u47 47) u64 64),(R u78 Z478 78)⟩,⟨Z1358,(R (R Z5350 u32 32) u96 96),Z1358,Z1358⟩,⟨Z2238,Z6009,Z2238,Z2238⟩,⟨(R Z3073 u64 64),Z6935,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R (R (R Z809 u79 79) u96 96) u112 112),(R (R Z4440 u32 32) u96 96),(R (R (R Z809 u79 79) u96 96) u112 112),(R (R (R Z809 u79 79) u96 96) u112 112)⟩,⟨Z1594,(R (R Z5513 u32 32) u96 96),Z1594,Z1594⟩,⟨Z2623,(R Z6266 u77 77),Z2623,Z2623⟩,⟨Z3382,(R Z7160 u47 47),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3707,(R (R Z7361 u64 64) u77 77),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1108,(R Z4665 u112 112),Z1108,Z1108⟩,⟨(R Z1946 u46 46),(R (R (R Z5637 u32 32) u96 96) u112 112),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2806,Z6549,Z2806,Z2806⟩⟩,⟨⟨(R Z329 u79 79),Z3863,(R Z7519 u47 47),(R Z329 u79 79)⟩,⟨Z1224,(R Z5190 u124 124),Z1224,Z1224⟩,⟨(R u121 Z2123 121),(R Z5772 u112 112),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2930 121),Z6795,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z551 4),(R (R (R Z4319 u32 32) u91 91) u96 96),(R Z7724 u47 47),(R u4 Z551 4)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R Z5405 u114 114) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨Z2268,Z6074,Z2268,Z2268⟩,⟨(R (R Z3181 u46 46) u64 64),Z7003,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R Z913 u114 114),(R (R Z4464 u32 32) u96 96),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1712,Z5542,Z1712,Z1712⟩,⟨Z2670,Z6322,Z2670,Z2670⟩,⟨Z3471,Z7190,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3737,Z7409,(R u4 Z153 4)⟩,⟨Z1129,(R (R Z5060 u32 32) u96 96),Z1129,Z1129⟩,⟨Z2014,(R (R Z5657 u102 102) u114 114),Z2014,Z2014⟩,⟨(R u117 Z2844 117),Z6594,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z365 68),Z3886,Z7580,(R u68 Z365 68)⟩,⟨(R u121 Z1279 121),(R (R Z5243 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u110 Z2169 110),(R (R Z5820 u112 112) u124 124),(R u110 Z2169 110),(R u110 Z2169 110)⟩,⟨(R u57 Z2947 57),(R Z6855 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4368 u91 91),(R Z7768 u64 64),(R u68 Z589 68)⟩,⟨(R Z1499 u77 77),(R (R (R Z5439 u32 32) u91 91) u96 96),(R Z1499 u77 77),(R Z1499 u77 77)⟩,⟨(R u110 Z2323 110),Z6142,(R u110 Z2323 110),(R u110 Z2323 110)⟩,⟨Z3256,Z7042,Z3256,Z3256⟩⟩,⟨⟨(R u4 Z973 4),(R (R Z4504 u102 102) u124 124),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1789,(R (R (R Z5589 u32 32) u96 96) u102 102),Z1789,Z1789⟩,⟨Z2698,Z6378,Z2698,Z2698⟩,⟨Z3548,Z7233,Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3601,Z7278,(R u1 Z14 1)⟩,⟨Z1023,Z4592,Z1023,Z1023⟩,⟨(R u4 Z1837 4),(R (R Z5609 u32 32) u96 96),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2737 117),Z6470,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z174 68),Z3794,Z7466,(R u68 Z174 68)⟩,⟨Z1165,(R (R Z5122 u32 32) u96 96),Z1165,Z1165⟩,⟨Z2045,(R Z5698 u102 102),Z2045,Z2045⟩,⟨Z2896,Z6682,Z2896,Z2896⟩⟩,⟨⟨(R u65 Z427 65),(R Z4179 u124 124),Z7647,(R u65 Z427 65)⟩,⟨Z1330,(R (R Z5327 u32 32) u96 96),Z1330,Z1330⟩,⟨Z2219,(R Z5966 u77 77),Z2219,Z2219⟩,⟨(R u57 Z3011 57),Z6915,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u15 Z710 15),(R (R (R Z4424 u32 32) u96 96) u102 102),(R Z7834 u47 47),(R u15 Z710 15)⟩,⟨(R Z1548 u96 96),(R (R Z5495 u91 91) u114 114),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6224 u47 47),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3341,Z7108,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3651,(R Z7305 u77 77),(R u65 Z31 65)⟩,⟨Z1076,Z4642,Z1076,Z1076⟩,⟨(R u53 Z1885 53),(R (R (R Z5625 u32 32) u96 96) u112 112),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2756 53),(R Z6521 u47 47),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z251,Z3833,(R Z7488 u64 64),Z251⟩,⟨Z1195,Z5146,Z1195,Z1195⟩,⟨(R u57 Z2089 57),(R Z5744 u124 124),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2914 57),(R Z6747 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z493,Z4270,(R Z7694 u47 47),Z493⟩,⟨Z1367,(R Z5361 u102 102),Z1367,Z1367⟩,⟨Z2242,(R Z6026 u64 64),Z2242,Z2242⟩,⟨(R Z3078 u64 64),(R Z6943 u47 47),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4448 u32 32) u96 96) u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1603 u79 79) u96 96),(R (R Z5517 u32 32) u96 96),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2646,(R (R Z6284 u47 47) u77 77),Z2646,Z2646⟩,⟨Z3412,(R Z7166 u64 64),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3716,(R Z7368 u77 77),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1116,(R Z4679 u114 114),Z1116,Z1116⟩,⟨Z1977,(R (R (R Z5641 u32 32) u96 96) u114 114),Z1977,Z1977⟩,⟨(R u53 Z2810 53),Z6561,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z334,Z3874,(R Z7530 u64 64),Z334⟩,⟨(R Z1232 u96 96),(R Z5211 u91 91),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2131,(R Z5777 u114 114),Z2131,Z2131⟩,⟨(R u121 Z2935 121),Z6807,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4326 u91 91),(R (R Z7731 u47 47) u64 64),(R u4 Z560 4)⟩,⟨Z1447,(R (R (R Z5418 u32 32) u91 91) u96 96),Z1447,Z1447⟩,⟨(R Z2290 u112 112),(R Z6098 u64 64),(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨Z3206,(R Z7015 u64 64),Z3206,Z3206⟩⟩,⟨⟨Z935,(R (R Z4468 u32 32) u96 96),Z935,Z935⟩,⟨Z1734,Z5557,Z1734,Z1734⟩,⟨Z2675,(R Z6338 u47 47),Z2675,Z2675⟩,⟨Z3491,Z7196,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3756,Z7428,(R u4 Z157 4)⟩,⟨Z1134,Z5078,Z1134,Z1134⟩,⟨Z2022,(R Z5662 u102 102),Z2022,Z2022⟩,⟨(R u117 Z2848 117),(R Z6618 u47 47),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4138 u32 32) u96 96),Z7595,(R u68 Z372 68)⟩,⟨Z1291,(R Z5256 u102 102),Z1291,Z1291⟩,⟨(R u110 Z2175 110),(R Z5835 u124 124),(R u110 Z2175 110),(R u110 Z2175 110)⟩,⟨(R u57 Z2951 57),(R Z6877 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u15 Z614 15),(R (R Z4372 u32 32) u96 96),Z7789,(R u15 Z614 15)⟩,⟨Z1509,(R (R (R Z5451 u91 91) u102 102) u124 124),Z1509,Z1509⟩,⟨(R u110 (R u78 Z2393 78) 110),Z6162,(R u110 (R u78 Z2393 78) 110),(R u110 (R u78 Z2393 78) 110)⟩,⟨Z3261,(R Z7053 u77 77),Z3261,Z3261⟩⟩,⟨⟨(R u4 Z982 4),(R Z4526 u112 112),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1802,(R (R (R Z5593 u32 32) u96 96) u102 102),Z1802,Z1802⟩,⟨(R Z2715 u114 114),(R Z6398 u64 64),(R Z2715 u114 114),(R Z2715 u114 114)⟩,⟨Z3570,Z7242,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3620,Z7285,(R u1 Z18 1)⟩,⟨(R u53 Z1038 53),(R Z4600 u114 114),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1853 68),(R (R Z5613 u32 32) u96 96),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2741 117),(R Z6490 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u1 Z181 1),Z3801,(R Z7471 u47 47),(R u1 Z181 1)⟩,⟨Z1174,(R (R Z5126 u32 32) u96 96),Z1174,Z1174⟩,⟨Z2053,(R Z5704 u102 102),Z2053,Z2053⟩,⟨Z2900,(R (R Z6706 u47 47) u64 64),Z2900,Z2900⟩⟩,⟨⟨Z450,Z4198,(R Z7659 u64 64),Z450⟩,⟨Z1338,(R (R Z5342 u32 32) u96 96),Z1338,Z1338⟩,⟨Z2225,Z5982,Z2225,Z2225⟩,⟨(R u57 Z3015 57),(R Z6921 u77 77),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u15 Z717 15),(R (R Z4431 u32 32) u96 96),(R Z7842 u64 64),(R u15 Z717 15)⟩,⟨Z1566,(R Z5501 u91 91),Z1566,Z1566⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6234 u77 77),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3355,(R Z7127 u64 64),Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z35,Z3675,(R (R Z7331 u64 64) u77 77),Z35⟩,⟨Z1090,(R (R Z4652 u112 112) u114 114),Z1090,Z1090⟩,⟨(R u117 Z1913 117),(R (R (R Z5629 u32 32) u96 96) u124 124),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2760 53),(R Z6529 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z277 u102 102),Z3840,Z7502,(R Z277 u102 102)⟩,⟨(R Z1206 u32 32),Z5153,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u57 Z2099 57),Z5753,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z2919 57),(R (R Z6776 u47 47) u77 77),(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨Z523,(R Z4286 u112 112),Z7700,Z523⟩,⟨Z1398,(R Z5376 u114 114),Z1398,Z1398⟩,⟨Z2253,Z6042,Z2253,Z2253⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6958 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z869,(R (R Z4454 u32 32) u96 96),Z869,Z869⟩,⟨(R u1 Z1663 1),(R Z5521 u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2659,Z6294,Z2659,Z2659⟩,⟨Z3418,(R Z7173 u77 77),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3722,(R Z7383 u77 77),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1121,(R (R Z4684 u114 114) u124 124),Z1121,Z1121⟩,⟨(R Z2001 u47 47),(R (R Z5645 u32 32) u96 96),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 Z2820 53),(R Z6568 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3878,Z7555,(R u4 Z341 4)⟩,⟨(R u57 Z1239 57),(R (R (R Z5235 u32 32) u96 96) u102 102),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2151,(R Z5786 u124 124),Z2151,Z2151⟩,⟨(R u121 Z2939 121),(R Z6828 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4340 u91 91),(R Z7747 u64 64),(R u4 Z566 4)⟩,⟨Z1471,(R (R (R (R Z5431 u32 32) u91 91) u96 96) u102 102),Z1471,Z1471⟩,⟨(R (R Z2294 u112 112) u124 124),Z6110,(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7026 u64 64),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z950,(R (R Z4488 u102 102) u112 112),Z950,Z950⟩,⟨(R (R Z1761 u102 102) u114 114),Z5564,(R (R Z1761 u102 102) u114 114),(R (R Z1761 u102 102) u114 114)⟩,⟨Z2680,(R Z6348 u64 64),Z2680,Z2680⟩,⟨Z3500,Z7204,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3762,Z7439,(R u68 Z162 68)⟩,⟨Z1146,Z5083,Z1146,Z1146⟩,⟨Z2026,(R (R Z5677 u102 102) u124 124),Z2026,Z2026⟩,⟨Z2878,Z6634,Z2878,Z2878⟩⟩,⟨⟨(R u68 Z379 68),Z4146,(R Z7604 u64 64),(R u68 Z379 68)⟩,⟨Z1305,Z5281,Z1305,Z1305⟩,⟨(R u110 Z2179 110),(R (R Z5844 u112 112) u124 124),(R u110 Z2179 110),(R u110 Z2179 110)⟩,⟨(R u57 Z2955 57),(R Z6885 u77 77),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u78 Z690 78),Z4382,(R Z7802 u64 64),(R u78 Z690 78)⟩,⟨(R (R Z1524 u14 14) u32 32),(R (R Z5461 u91 91) u124 124),(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩,⟨Z2441,Z6174,Z2441,Z2441⟩,⟨(R (R Z3312 u96 96) u124 124),Z7071,(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩,⟨⟨(R u4 Z989 4),(R Z4542 u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1814,(R (R (R Z5597 u32 32) u96 96) u102 102),Z1814,Z1814⟩,⟨(R u53 Z2721 53),Z6410,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3577,(R Z7247 u64 64),Z3577,Z3577⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3586,Z7260,(R u1 Z6 1)⟩,⟨(R u68 Z1006 68),(R Z4564 u112 112),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1825 4),(R (R (R Z5602 u32 32) u96 96) u114 114),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2727 53),Z6442,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u68 Z167 68),Z3780,(R Z7452 u64 64),(R u68 Z167 68)⟩,⟨Z1157,(R (R (R Z5115 u32 32) u96 96) u102 102),Z1157,Z1157⟩,⟨Z2032,(R (R (R Z5687 u102 102) u112 112) u114 114),Z2032,Z2032⟩,⟨(R Z2884 u64 64),(R Z6662 u47 47),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4162 u112 112),(R (R Z7631 u47 47) u64 64),(R u1 Z395 1)⟩,⟨Z1316,Z5308,Z1316,Z1316⟩,⟨Z2191,(R Z5872 u124 124),Z2191,Z2191⟩,⟨(R (R Z2998 u114 114) u124 124),Z6902,(R (R Z2998 u114 114) u124 124),(R (R Z2998 u114 114) u124 124)⟩⟩,⟨⟨(R u110 (R u78 Z696 78) 110),(R Z4393 u112 112),(R (R Z7816 u47 47) u64 64),(R u110 (R u78 Z696 78) 110)⟩,⟨(R u78 Z1534 78),(R Z5471 u91 91),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R (R Z2451 u79 79) u112 112),Z6193,(R (R Z2451 u79 79) u112 112),(R (R Z2451 u79 79) u112 112)⟩,⟨Z3317,Z7084,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3639,(R Z7293 u77 77),(R u65 Z24 65)⟩,⟨(R u117 Z1058 117),Z4616,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1862 68),(R (R (R Z5618 u32 32) u96 96) u112 112),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2748 117),Z6501,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z213 65),Z3823,Z7477,(R u65 Z213 65)⟩,⟨Z1179,(R (R Z5132 u102 102) u114 114),Z1179,Z1179⟩,⟨(R (R Z2078 u102 102) u112 112),(R Z5714 u124 124),(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,⟨Z2905,Z6716,Z2905,Z2905⟩⟩,⟨⟨(R Z465 u14 14),(R Z4230 u114 114),(R Z7679 u47 47),(R Z465 u14 14)⟩,⟨Z1346,(R (R Z5347 u32 32) u96 96),Z1346,Z1346⟩,⟨Z2235,Z5998,Z2235,Z2235⟩,⟨Z3067,(R Z6930 u77 77),Z3067,Z3067⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4436 u32 32) u96 96),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1571,(R (R Z5510 u32 32) u96 96),Z1571,Z1571⟩,⟨Z2582,(R Z6253 u77 77),Z2582,Z2582⟩,⟨Z3376,(R Z7144 u64 64),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3686,(R (R Z7350 u47 47) u77 77),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1103,(R Z4658 u112 112),Z1103,Z1103⟩,⟨Z1931,(R (R (R Z5634 u32 32) u96 96) u112 112),Z1931,Z1931⟩,⟨(R u117 Z2783 117),Z6541,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z317,Z3860,Z7514,Z317⟩,⟨Z1212,(R Z5174 u112 112),Z1212,Z1212⟩,⟨(R u121 Z2117 121),Z5759,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2927 57),(R Z6790 u47 47),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z4306,(R Z7720 u47 47),(R (R Z545 u79 79) u91 91)⟩,⟨Z1418,(R Z5401 u112 112),Z1418,Z1418⟩,⟨Z2264,Z6061,Z2264,Z2264⟩,⟨Z3158,(R Z6989 u47 47),Z3158,Z3158⟩⟩,⟨⟨Z895,(R (R Z4461 u32 32) u96 96),Z895,Z895⟩,⟨(R u65 Z1700 65),(R Z5535 u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2666,Z6310,Z2666,Z2666⟩,⟨Z3446,(R Z7183 u77 77),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3732,(R (R Z7391 u64 64) u77 77),(R u4 Z146 4)⟩,⟨Z1126,Z4719,Z1126,Z1126⟩,⟨Z2010,(R (R (R Z5650 u32 32) u96 96) u124 124),Z2010,Z2010⟩,⟨(R u117 Z2835 117),Z6582,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u4 Z352 4),Z3883,Z7567,(R u4 Z352 4)⟩,⟨(R u121 Z1268 121),(R (R (R Z5240 u32 32) u96 96) u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u110 Z2163 110),(R (R Z5804 u114 114) u124 124),(R u110 Z2163 110),(R u110 Z2163 110)⟩,⟨(R u121 Z2944 121),(R Z6838 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4358 u91 91) u124 124),(R Z7760 u47 47),(R u68 Z583 68)⟩,⟨(R Z1496 u77 77),(R (R (R (R Z5436 u32 32) u91 91) u96 96) u112 112),(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨(R Z2320 u46 46),Z6129,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3244,(R Z7036 u64 64),Z3244,Z3244⟩⟩,⟨⟨(R Z968 u91 91),(R Z4499 u102 102),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1782,Z5582,Z1782,Z1782⟩,⟨Z2690,Z6362,Z2690,Z2690⟩,⟨Z3540,(R Z7224 u47 47),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3594,(R Z7271 u64 64),(R u1 Z11 1)⟩,⟨(R u68 Z1013 68),(R Z4579 u124 124),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1833 4),(R (R Z5606 u32 32) u96 96),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2732 53),Z6454,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z171 68),Z3787,(R Z7460 u64 64),(R u68 Z171 68)⟩,⟨Z1162,(R (R Z5119 u32 32) u96 96),Z1162,Z1162⟩,⟨Z2041,(R (R Z5693 u102 102) u114 114),Z2041,Z2041⟩,⟨Z2892,(R Z6671 u64 64),Z2892,Z2892⟩⟩,⟨⟨(R u65 Z415 65),Z4171,(R Z7640 u47 47),(R u65 Z415 65)⟩,⟨Z1325,(R Z5318 u91 91),Z1325,Z1325⟩,⟨(R Z2210 u47 47),Z5954,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z3002 57),Z6911,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u15 Z706 15),Z4420,(R Z7826 u64 64),(R u15 Z706 15)⟩,⟨Z1544,(R Z5486 u91 91),Z1544,Z1544⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6213,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3325,Z7105,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3645,(R Z7301 u77 77),(R u65 Z28 65)⟩,⟨(R u117 Z1065 117),Z4632,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1871,(R (R (R Z5622 u32 32) u96 96) u124 124),Z1871,Z1871⟩,⟨Z2753,Z6510,Z2753,Z2753⟩⟩,⟨⟨Z244,Z3829,(R Z7482 u64 64),Z244⟩,⟨Z1186,(R Z5141 u112 112),Z1186,Z1186⟩,⟨(R (R Z2082 u102 102) u112 112),(R Z5737 u112 112),(R (R Z2082 u102 102) u112 112),(R (R Z2082 u102 102) u112 112)⟩,⟨Z2909,Z6734,Z2909,Z2909⟩⟩,⟨⟨(R u78 Z479 78),(R (R Z4263 u32 32) u96 96),(R Z7687 u64 64),(R u78 Z479 78)⟩,⟨Z1363,(R (R Z5351 u32 32) u96 96),Z1363,Z1363⟩,⟨Z2239,Z6010,Z2239,Z2239⟩,⟨(R Z3074 u64 64),Z6937,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4442 u32 32) u96 96) u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R Z5514 u32 32) u96 96) u112 112),(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R Z1600 u79 79) u91 91) u96 96)⟩,⟨Z2634,(R Z6270 u77 77),Z2634,Z2634⟩,⟨Z3385,Z7161,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z88,Z3710,(R Z7364 u77 77),Z88⟩,⟨Z1113,(R Z4666 u112 112),Z1113,Z1113⟩,⟨(R Z1948 u46 46),(R (R (R Z5638 u32 32) u96 96) u114 114),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2807 53),Z6550,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z330,Z3866,Z7520,Z330⟩,⟨(R Z1229 u96 96),(R (R Z5195 u32 32) u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u121 Z2125 121),(R Z5774 u114 114),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2932 121),Z6801,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z554 4),(R (R (R Z4320 u32 32) u91 91) u96 96),Z7725,(R u4 Z554 4)⟩,⟨(R (R Z1444 u91 91) u124 124),Z5408,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2270,Z6078,Z2270,Z2270⟩,⟨(R (R Z3182 u46 46) u64 64),Z7004,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R Z914 u114 114),(R (R Z4465 u32 32) u96 96),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1724,(R Z5548 u124 124),Z1724,Z1724⟩,⟨Z2671,Z6326,Z2671,Z2671⟩,⟨Z3472,Z7191,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3738,(R Z7410 u64 64),(R u4 Z154 4)⟩,⟨Z1130,(R (R Z5075 u32 32) u96 96),Z1130,Z1130⟩,⟨Z2016,(R Z5659 u102 102),Z2016,Z2016⟩,⟨(R u117 Z2845 117),Z6602,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4130 u91 91),Z7582,(R u68 Z366 68)⟩,⟨(R u121 Z1280 121),(R (R (R Z5244 u32 32) u96 96) u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2171,(R Z5821 u112 112),Z2171,Z2171⟩,⟨(R u57 Z2948 57),(R Z6862 u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4369 u32 32) u96 96),(R Z7775 u64 64),(R u68 Z590 68)⟩,⟨Z1500,(R (R (R (R Z5440 u32 32) u91 91) u96 96) u124 124),Z1500,Z1500⟩,⟨(R Z2347 u77 77),Z6146,(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3258,(R Z7050 u47 47),Z3258,Z3258⟩⟩,⟨⟨(R u4 Z976 4),(R Z4506 u102 102),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1790,(R (R (R Z5590 u32 32) u96 96) u102 102),Z1790,Z1790⟩,⟨Z2699,Z6382,Z2699,Z2699⟩,⟨Z3550,(R Z7235 u47 47),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3602,(R Z7280 u47 47),(R u1 Z15 1)⟩,⟨(R u53 Z1027 53),(R Z4594 u112 112),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1838 4),(R (R (R Z5610 u32 32) u96 96) u112 112),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2738 117),Z6474,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z175,Z3797,(R Z7467 u64 64),Z175⟩,⟨Z1167,(R (R Z5123 u32 32) u96 96),Z1167,Z1167⟩,⟨Z2046,(R (R Z5699 u102 102) u124 124),Z2046,Z2046⟩,⟨Z2897,(R Z6685 u64 64),Z2897,Z2897⟩⟩,⟨⟨(R u65 Z428 65),Z4182,(R Z7649 u47 47),(R u65 Z428 65)⟩,⟨Z1335,Z5329,Z1335,Z1335⟩,⟨Z2220,Z5970,Z2220,Z2220⟩,⟨(R u57 Z3012 57),(R Z6916 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u15 Z711 15),(R (R Z4428 u32 32) u96 96),Z7835,(R u15 Z711 15)⟩,⟨Z1553,(R (R (R Z5496 u91 91) u114 114) u124 124),Z1553,Z1553⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6226,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3351,(R Z7117 u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3671,(R (R Z7306 u64 64) u77 77),(R u65 Z32 65)⟩,⟨Z1079,Z4644,Z1079,Z1079⟩,⟨(R u53 Z1888 53),(R (R (R Z5626 u32 32) u96 96) u114 114),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2757 53),(R Z6522 u47 47),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R Z254 u14 14),Z3835,Z7490,(R Z254 u14 14)⟩,⟨Z1198,Z5148,Z1198,Z1198⟩,⟨(R u57 Z2093 57),Z5745,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2916 57),(R Z6761 u47 47),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u15 Z505 15),Z4274,Z7695,(R u15 Z505 15)⟩,⟨Z1394,Z5368,Z1394,Z1394⟩,⟨Z2243,Z6030,Z2243,Z2243⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6944,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4449 u32 32) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z5518 u32 32) u96 96) u124 124),(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z1604 u79 79) u91 91) u96 96)⟩,⟨Z2648,(R Z6286 u77 77),Z2648,Z2648⟩,⟨Z3413,(R Z7170 u47 47),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3718,(R (R Z7369 u64 64) u77 77),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1117,(R Z4680 u114 114),Z1117,Z1117⟩,⟨Z1984,(R (R (R Z5642 u32 32) u96 96) u114 114),Z1984,Z1984⟩,⟨(R u53 Z2817 53),Z6562,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3875,(R Z7538 u64 64),(R u4 Z335 4)⟩,⟨(R Z1233 u96 96),(R Z5217 u91 91),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2136,Z5779,Z2136,Z2136⟩,⟨(R u121 Z2936 121),Z6823,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4332 u91 91),(R Z7732 u64 64),(R u4 Z561 4)⟩,⟨Z1450,(R Z5420 u91 91),Z1450,Z1450⟩,⟨(R (R Z2291 u112 112) u124 124),(R Z6100 u64 64),(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,⟨Z3211,(R Z7021 u64 64),Z3211,Z3211⟩⟩,⟨⟨Z938,(R Z4469 u102 102),Z938,Z938⟩,⟨Z1735,(R Z5560 u114 114),Z1735,Z1735⟩,⟨Z2677,(R Z6340 u47 47),Z2677,Z2677⟩,⟨Z3493,Z7197,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3758,(R Z7431 u47 47),(R u4 Z158 4)⟩,⟨Z1135,Z5080,Z1135,Z1135⟩,⟨Z2023,(R Z5664 u102 102),Z2023,Z2023⟩,⟨Z2859,Z6622,Z2859,Z2859⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4139 u32 32) u96 96),(R Z7596 u64 64),(R u68 Z373 68)⟩,⟨Z1299,(R Z5262 u114 114),Z1299,Z1299⟩,⟨Z2176,(R (R Z5838 u112 112) u114 114),Z2176,Z2176⟩,⟨(R u57 Z2952 57),(R (R Z6882 u47 47) u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u15 Z615 15),(R Z4374 u102 102),(R Z7790 u64 64),(R u15 Z615 15)⟩,⟨Z1518,(R (R Z5452 u91 91) u102 102),Z1518,Z1518⟩,⟨(R (R u110 (R Z2395 u102 102) 110) u112 112),Z6164,(R (R u110 (R Z2395 u102 102) 110) u112 112),(R (R u110 (R Z2395 u102 102) 110) u112 112)⟩,⟨Z3263,(R Z7062 u77 77),Z3263,Z3263⟩⟩,⟨⟨(R u4 Z984 4),(R Z4531 u114 114),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1803,(R (R (R Z5594 u32 32) u96 96) u102 102),Z1803,Z1803⟩,⟨(R (R Z2716 u114 114) u124 124),Z6402,(R (R Z2716 u114 114) u124 124),(R (R Z2716 u114 114) u124 124)⟩,⟨Z3572,Z7243,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3632,(R Z7286 u64 64),(R u65 Z20 65)⟩,⟨(R u53 Z1041 53),Z4604,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u68 Z1854 68),(R (R (R Z5614 u32 32) u96 96) u124 124),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2742 117),(R Z6492 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u1 Z182 1),Z3803,Z7472,(R u1 Z182 1)⟩,⟨Z1175,(R Z5127 u102 102),Z1175,Z1175⟩,⟨Z2055,(R (R Z5705 u102 102) u124 124),Z2055,Z2055⟩,⟨Z2901,(R (R Z6708 u47 47) u64 64),Z2901,Z2901⟩⟩,⟨⟨Z456,(R (R Z4202 u32 32) u96 96),(R Z7666 u64 64),Z456⟩,⟨Z1339,(R (R Z5343 u32 32) u96 96),Z1339,Z1339⟩,⟨Z2228,Z5986,Z2228,Z2228⟩,⟨(R u121 Z3036 121),(R Z6923 u77 77),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u15 Z719 15),(R (R Z4432 u32 32) u96 96),(R (R Z7847 u47 47) u64 64),(R u15 Z719 15)⟩,⟨(R u15 Z1567 15),(R Z5504 u91 91),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6238 u77 77),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3357,(R Z7134 u47 47),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3677,(R Z7332 u77 77),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1093,(R Z4653 u112 112),Z1093,Z1093⟩,⟨(R u117 Z1914 117),(R (R Z5630 u32 32) u96 96),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2761 53),(R Z6530 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z281,Z3841,Z7507,Z281⟩,⟨(R Z1207 u32 32),(R Z5154 u124 124),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u57 Z2100 57),(R Z5754 u112 112),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2920 57),(R (R Z6778 u64 64) u77 77),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z4290 u114 114),Z7703,(R (R Z540 u79 79) u91 91)⟩,⟨Z1403,Z5378,Z1403,Z1403⟩,⟨Z2254,Z6046,Z2254,Z2254⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z6970 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z882,(R (R Z4455 u32 32) u96 96),Z882,Z882⟩,⟨(R u1 Z1672 1),(R (R Z5525 u102 102) u112 112),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2660,Z6298,Z2660,Z2660⟩,⟨Z3420,(R Z7176 u77 77),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3725,(R (R Z7385 u47 47) u77 77),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1122,(R Z4700 u124 124),Z1122,Z1122⟩,⟨(R Z2003 u47 47),(R (R Z5646 u32 32) u96 96),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u53 Z2821 53),Z6570,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z345 4),Z3879,(R Z7556 u64 64),(R u4 Z345 4)⟩,⟨(R u57 Z1242 57),(R (R Z5236 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2157 u46 46),Z5788,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2940 121),Z6831,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4342 u91 91) u112 112),(R Z7753 u64 64),(R u68 Z574 68)⟩,⟨Z1472,(R (R (R Z5432 u32 32) u91 91) u96 96),Z1472,Z1472⟩,⟨Z2295,Z6114,Z2295,Z2295⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7028 u47 47),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨Z956,(R (R Z4491 u102 102) u114 114),Z956,Z956⟩,⟨(R Z1762 u114 114),(R (R Z5566 u112 112) u114 114),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2681,Z6350,Z2681,Z2681⟩,⟨Z3505,(R Z7212 u47 47),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3763,(R Z7441 u47 47),(R u68 Z163 68)⟩,⟨Z1151,(R Z5085 u124 124),Z1151,Z1151⟩,⟨Z2027,(R Z5678 u102 102),Z2027,Z2027⟩,⟨(R Z2880 u64 64),(R Z6642 u47 47),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z384,Z4150,(R Z7611 u64 64),Z384⟩,⟨Z1310,Z5283,Z1310,Z1310⟩,⟨(R u110 Z2180 110),(R (R Z5854 u114 114) u124 124),(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨(R u57 Z2956 57),Z6886,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u110 (R u78 Z691 78) 110),Z4384,Z7803,(R u110 (R u78 Z691 78) 110)⟩,⟨(R (R Z1526 u14 14) u32 32),(R Z5464 u91 91),(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨Z2444,Z6178,Z2444,Z2444⟩,⟨(R (R (R Z3313 u96 96) u112 112) u124 124),(R Z7079 u47 47),(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩,⟨⟨(R u4 Z990 4),Z4546,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1815,(R (R Z5598 u32 32) u96 96),Z1815,Z1815⟩,⟨(R u53 Z2722 53),Z6418,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3579,(R Z7254 u47 47),Z3579,Z3579⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3589,(R Z7262 u47 47),(R u1 Z8 1)⟩,⟨(R u68 Z1008 68),(R Z4566 u114 114),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1827 4),(R (R Z5603 u32 32) u96 96),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2728 53),(R Z6446 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z168 68),Z3782,Z7455,(R u68 Z168 68)⟩,⟨Z1158,(R (R Z5116 u32 32) u96 96),Z1158,Z1158⟩,⟨Z2033,(R (R (R Z5690 u102 102) u112 112) u124 124),Z2033,Z2033⟩,⟨(R Z2885 u64 64),Z6666,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4166 u114 114),(R Z7632 u64 64),(R u1 Z396 1)⟩,⟨Z1317,(R Z5311 u124 124),Z1317,Z1317⟩,⟨Z2193,Z5895,Z2193,Z2193⟩,⟨Z2999,Z6905,Z2999,Z2999⟩⟩,⟨⟨(R u110 (R u78 Z697 78) 110),(R Z4394 u112 112),(R Z7817 u64 64),(R u110 (R u78 Z697 78) 110)⟩,⟨Z1535,(R Z5477 u91 91),Z1535,Z1535⟩,⟨(R (R Z2452 u79 79) u112 112),Z6202,(R (R Z2452 u79 79) u112 112),(R (R Z2452 u79 79) u112 112)⟩,⟨Z3319,Z7090,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3641,(R Z7295 u77 77),(R u65 Z25 65)⟩,⟨(R u117 Z1059 117),(R Z4624 u112 112),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1863 68),(R (R (R Z5619 u32 32) u96 96) u114 114),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2750 117),Z6502,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z214 65),Z3826,(R Z7478 u64 64),(R u65 Z214 65)⟩,⟨Z1180,(R Z5134 u102 102),Z1180,Z1180⟩,⟨(R Z2079 u102 102),Z5715,(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨Z2906,Z6717,Z2906,Z2906⟩⟩,⟨⟨(R Z466 u14 14),Z4238,(R Z7681 u64 64),(R Z466 u14 14)⟩,⟨Z1347,(R (R Z5348 u32 32) u96 96),Z1347,Z1347⟩,⟨Z2236,Z6002,Z2236,Z2236⟩,⟨Z3068,(R (R Z6931 u64 64) u77 77),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4438 u32 32) u96 96),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u15 Z1572 15),(R (R Z5511 u32 32) u96 96),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2585,(R Z6254 u77 77),Z2585,Z2585⟩,⟨Z3378,(R Z7151 u64 64),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3691,(R Z7351 u77 77),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1104,(R Z4659 u112 112),Z1104,Z1104⟩,⟨Z1937,(R (R (R (R Z5635 u32 32) u96 96) u112 112) u124 124),Z1937,Z1937⟩,⟨(R u117 Z2788 117),Z6545,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z323,Z3861,Z7516,Z323⟩,⟨Z1215,Z5183,Z1215,Z1215⟩,⟨(R u121 Z2119 121),(R (R Z5768 u112 112) u114 114),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2928 57),Z6791,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z546,(R Z4314 u91 91),Z7721,Z546⟩,⟨(R Z1420 u32 32),(R Z5403 u114 114),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2266,Z6062,Z2266,Z2266⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z6991 u64 64),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z901,(R (R Z4462 u32 32) u96 96),Z901,Z901⟩,⟨(R u65 Z1703 65),Z5538,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2667,Z6314,Z2667,Z2667⟩,⟨Z3460,(R (R Z7185 u47 47) u77 77),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3733,(R (R (R Z7396 u47 47) u64 64) u77 77),(R u4 Z147 4)⟩,⟨Z1127,(R Z4722 u124 124),Z1127,Z1127⟩,⟨Z2012,(R (R (R Z5651 u32 32) u96 96) u124 124),Z2012,Z2012⟩,⟨(R u117 Z2836 117),(R Z6590 u47 47),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z353 4),Z3884,Z7576,(R u4 Z353 4)⟩,⟨(R u121 Z1270 121),(R (R (R Z5241 u32 32) u96 96) u114 114),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2164,(R Z5814 u124 124),Z2164,Z2164⟩,⟨(R u121 Z2945 121),Z6843,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4359 u91 91) u124 124),(R Z7762 u64 64),(R u68 Z586 68)⟩,⟨(R Z1497 u77 77),(R (R (R (R Z5437 u32 32) u91 91) u96 96) u114 114),(R Z1497 u77 77),(R Z1497 u77 77)⟩,⟨(R Z2321 u47 47),Z6130,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3246,(R Z7037 u77 77),Z3246,Z3246⟩⟩,⟨⟨(R Z969 u91 91),(R Z4500 u102 102),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1787,(R (R (R Z5587 u32 32) u96 96) u102 102),Z1787,Z1787⟩,⟨Z2691,Z6370,Z2691,Z2691⟩,⟨Z3546,(R Z7226 u64 64),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3595,(R Z7275 u47 47),(R u1 Z12 1)⟩,⟨(R u68 Z1015 68),(R Z4580 u124 124),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1834 4),(R (R Z5607 u32 32) u96 96),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2735 53),Z6462,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z172 68),Z3789,Z7461,(R u68 Z172 68)⟩,⟨Z1163,(R (R (R Z5120 u32 32) u96 96) u112 112),Z1163,Z1163⟩,⟨Z2042,(R (R Z5694 u102 102) u114 114),Z2042,Z2042⟩,⟨Z2893,(R Z6672 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u65 Z421 65),Z4174,Z7641,(R u65 Z421 65)⟩,⟨Z1328,(R (R Z5321 u91 91) u114 114),Z1328,Z1328⟩,⟨(R Z2212 u47 47),Z5958,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z3003 57),Z6912,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u15 Z707 15),(R (R (R Z4422 u32 32) u96 96) u102 102),(R (R Z7831 u47 47) u64 64),(R u15 Z707 15)⟩,⟨(R u78 Z1545 78),(R (R Z5492 u91 91) u112 112),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z6214,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3331,(R Z7106 u64 64),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3647,(R Z7302 u77 77),(R u65 Z29 65)⟩,⟨(R u117 Z1067 117),(R Z4638 u124 124),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u53 Z1874 53),(R (R Z5623 u32 32) u96 96),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2754 53),Z6513,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z249 u14 14),Z3830,(R Z7486 u47 47),(R Z249 u14 14)⟩,⟨Z1189,Z5144,Z1189,Z1189⟩,⟨Z2083,(R Z5738 u114 114),Z2083,Z2083⟩,⟨Z2910,Z6740,Z2910,Z2910⟩⟩,⟨⟨(R u78 Z485 78),(R (R Z4264 u32 32) u96 96),Z7691,(R u78 Z485 78)⟩,⟨Z1364,(R Z5358 u102 102),Z1364,Z1364⟩,⟨Z2240,(R Z6018 u47 47),Z2240,Z2240⟩,⟨(R Z3075 u64 64),Z6940,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4444 u32 32) u96 96) u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R (R Z5515 u32 32) u96 96) u114 114),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2635,(R Z6274 u77 77),Z2635,Z2635⟩,⟨Z3386,(R Z7162 u64 64),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3712,(R Z7365 u77 77),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1114,(R Z4668 u112 112),Z1114,Z1114⟩,⟨(R Z1949 u46 46),(R (R (R Z5639 u32 32) u96 96) u114 114),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2808 53),(R Z6557 u47 47),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R Z332 u79 79),Z3868,(R Z7521 u64 64),(R Z332 u79 79)⟩,⟨(R Z1230 u96 96),(R Z5202 u114 114),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u121 Z2126 121),(R Z5775 u114 114),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2933 121),(R Z6803 u47 47),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4322 u91 91) u102 102),(R Z7726 u64 64),(R u4 Z555 4)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R Z5409 u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨Z2272,Z6082,Z2272,Z2272⟩,⟨(R Z3183 u46 46),(R Z7006 u47 47),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R Z915 u114 114),(R (R Z4466 u32 32) u96 96),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1726,Z5555,Z1726,Z1726⟩,⟨Z2672,Z6329,Z2672,Z2672⟩,⟨Z3488,Z7193,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3739,Z7412,(R u4 Z155 4)⟩,⟨Z1131,(R Z5076 u102 102),Z1131,Z1131⟩,⟨Z2018,(R (R Z5660 u102 102) u124 124),Z2018,Z2018⟩,⟨(R u117 Z2846 117),Z6606,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z367 68),Z4134,Z7586,(R u68 Z367 68)⟩,⟨(R Z1282 u91 91),(R (R Z5245 u32 32) u96 96),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u110 Z2173 110),(R Z5826 u114 114),(R u110 Z2173 110),(R u110 Z2173 110)⟩,⟨(R u57 Z2949 57),(R Z6871 u47 47),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4370 u32 32) u96 96),(R Z7786 u64 64),(R u68 Z592 68)⟩,⟨Z1505,(R (R (R Z5441 u32 32) u91 91) u96 96),Z1505,Z1505⟩,⟨(R u110 (R u78 Z2381 78) 110),Z6150,(R u110 (R u78 Z2381 78) 110),(R u110 (R u78 Z2381 78) 110)⟩,⟨Z3259,Z7051,Z3259,Z3259⟩⟩,⟨⟨(R u4 Z978 4),(R Z4508 u102 102),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1791,(R (R (R (R Z5591 u32 32) u96 96) u102 102) u112 112),Z1791,Z1791⟩,⟨(R (R Z2713 u114 114) u124 124),(R Z6390 u47 47),(R (R Z2713 u114 114) u124 124),(R (R Z2713 u114 114) u124 124)⟩,⟨Z3566,(R Z7237 u64 64),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3603,(R Z7282 u64 64),(R u1 Z16 1)⟩,⟨(R u53 Z1032 53),(R Z4596 u112 112),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1848 68),(R (R (R Z5611 u32 32) u96 96) u114 114),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2739 117),(R Z6482 u47 47),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u1 Z176 1),Z3799,Z7468,(R u1 Z176 1)⟩,⟨Z1169,(R (R (R Z5124 u32 32) u96 96) u124 124),Z1169,Z1169⟩,⟨Z2047,(R Z5700 u102 102),Z2047,Z2047⟩,⟨Z2898,(R Z6686 u64 64),Z2898,Z2898⟩⟩,⟨⟨(R Z436 u77 77),Z4183,(R Z7651 u64 64),(R Z436 u77 77)⟩,⟨Z1336,(R (R (R Z5340 u32 32) u96 96) u102 102),Z1336,Z1336⟩,⟨Z2222,Z5974,Z2222,Z2222⟩,⟨(R u57 Z3013 57),(R Z6917 u77 77),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u15 Z713 15),(R (R Z4429 u32 32) u96 96),(R Z7836 u64 64),(R u15 Z713 15)⟩,⟨Z1564,(R (R Z5498 u91 91) u114 114),Z1564,Z1564⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6230 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3352,Z7122,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3672,(R Z7309 u77 77),(R u65 Z33 65)⟩,⟨Z1087,(R (R Z4649 u112 112) u114 114),Z1087,Z1087⟩,⟨(R u117 Z1909 117),(R (R Z5627 u32 32) u96 96),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2758 53),Z6526,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u78 Z262 78),Z3837,(R Z7500 u64 64),(R u78 Z262 78)⟩,⟨(R Z1203 u32 32),(R Z5151 u114 114),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u57 Z2095 57),(R Z5750 u124 124),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2917 57),Z6762,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u15 Z512 15),Z4275,(R Z7696 u64 64),(R u15 Z512 15)⟩,⟨Z1396,Z5371,Z1396,Z1396⟩,⟨Z2245,Z6034,Z2245,Z2245⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6945 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z859,(R (R Z4450 u32 32) u96 96),Z859,Z859⟩,⟨(R (R Z1605 u79 79) u91 91),(R (R Z5519 u32 32) u96 96),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨Z2649,(R (R Z6290 u64 64) u77 77),Z2649,Z2649⟩,⟨Z3415,(R (R Z7171 u47 47) u64 64),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3719,(R (R Z7376 u64 64) u77 77),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1118,(R (R Z4682 u114 114) u124 124),Z1118,Z1118⟩,⟨(R Z1998 u47 47),(R (R Z5643 u32 32) u96 96),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2818 53),(R Z6565 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3876,(R Z7545 u64 64),(R u4 Z339 4)⟩,⟨(R Z1234 u96 96),(R (R Z5219 u91 91) u124 124),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2138,(R Z5780 u124 124),Z2138,Z2138⟩,⟨(R u121 Z2937 121),Z6824,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4334 u91 91),(R Z7740 u64 64),(R u4 Z563 4)⟩,⟨Z1469,(R Z5422 u91 91),Z1469,Z1469⟩,⟨(R Z2292 u124 124),Z6102,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨(R (R Z3232 u47 47) u64 64),Z7022,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z940,(R Z4471 u102 102),Z940,Z940⟩,⟨Z1736,Z5562,Z1736,Z1736⟩,⟨Z2678,Z6342,Z2678,Z2678⟩,⟨Z3495,(R Z7199 u47 47),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3759,(R Z7433 u64 64),(R u68 Z160 68)⟩,⟨Z1136,(R Z5081 u112 112),Z1136,Z1136⟩,⟨Z2024,(R (R Z5665 u102 102) u112 112),Z2024,Z2024⟩,⟨Z2869,(R Z6626 u64 64),Z2869,Z2869⟩⟩,⟨⟨(R u68 Z377 68),(R Z4142 u102 102),Z7599,(R u68 Z377 68)⟩,⟨Z1300,Z5263,Z1300,Z1300⟩,⟨Z2177,(R (R (R Z5840 u112 112) u114 114) u124 124),Z2177,Z2177⟩,⟨(R u57 Z2953 57),(R Z6883 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z624 u14 14),(R Z4376 u102 102),(R (R Z7795 u47 47) u64 64),(R Z624 u14 14)⟩,⟨(R (R Z1521 u14 14) u32 32),(R Z5454 u91 91),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2438,(R Z6166 u64 64),Z2438,Z2438⟩,⟨Z3292,(R Z7066 u77 77),Z3292,Z3292⟩⟩,⟨⟨(R u4 Z986 4),Z4538,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1808,(R (R (R (R Z5595 u32 32) u96 96) u102 102) u124 124),Z1808,Z1808⟩,⟨(R Z2717 u124 124),Z6406,(R Z2717 u124 124),(R Z2717 u124 124)⟩,⟨Z3574,(R Z7245 u47 47),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3633,(R Z7290 u47 47),(R u65 Z21 65)⟩,⟨(R u53 Z1043 53),Z4606,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u68 Z1857 68),(R (R Z5615 u32 32) u96 96),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2744 117),Z6493,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u1 Z186 1),Z3806,(R Z7473 u64 64),(R u1 Z186 1)⟩,⟨Z1176,(R Z5129 u102 102),Z1176,Z1176⟩,⟨Z2062,(R Z5707 u102 102),Z2062,Z2062⟩,⟨Z2902,(R Z6710 u64 64),Z2902,Z2902⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4204 u32 32) u96 96),(R Z7672 u64 64),(R Z461 u14 14)⟩,⟨Z1340,(R (R Z5344 u32 32) u96 96),Z1340,Z1340⟩,⟨Z2230,Z5989,Z2230,Z2230⟩,⟨(R u121 Z3037 121),(R Z6926 u77 77),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u15 Z722 15),(R (R Z4433 u32 32) u96 96),(R Z7848 u64 64),(R u15 Z722 15)⟩,⟨Z1568,(R (R Z5506 u91 91) u124 124),Z1568,Z1568⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6242 u77 77),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3359,Z7135,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3680,(R (R Z7342 u64 64) u77 77),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1098,(R Z4654 u112 112),Z1098,Z1098⟩,⟨(R u117 Z1917 117),(R (R Z5631 u32 32) u96 96),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2762 53),Z6533,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u15 Z290 15),Z3854,(R Z7509 u47 47),(R u15 Z290 15)⟩,⟨(R Z1208 u32 32),(R Z5162 u124 124),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u57 Z2102 57),(R Z5755 u114 114),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2921 57),Z6781,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4291 u114 114),(R Z7704 u64 64),(R Z541 u79 79)⟩,⟨Z1404,(R Z5383 u112 112),Z1404,Z1404⟩,⟨Z2255,Z6050,Z2255,Z2255⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6971,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z885,(R (R (R Z4458 u32 32) u96 96) u124 124),Z885,Z885⟩,⟨(R u65 Z1689 65),(R Z5528 u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2661,Z6302,Z2661,Z2661⟩,⟨Z3422,(R Z7177 u77 77),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3726,(R Z7386 u77 77),(R u4 Z143 4)⟩,⟨Z1123,Z4704,Z1123,Z1123⟩,⟨Z2005,(R (R (R Z5647 u32 32) u96 96) u124 124),Z2005,Z2005⟩,⟨(R u53 Z2822 53),Z6577,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3880,(R Z7560 u64 64),(R u4 Z346 4)⟩,⟨(R u57 Z1244 57),(R (R Z5237 u32 32) u96 96),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2159 u46 46),Z5794,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2941 121),Z6833,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4344 u91 91) u112 112),(R Z7756 u47 47),(R u68 Z577 68)⟩,⟨Z1473,(R (R (R Z5433 u32 32) u91 91) u96 96),Z1473,Z1473⟩,⟨(R (R Z2316 u46 46) u47 47),Z6118,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨(R Z3237 u47 47),(R Z7030 u64 64),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R Z964 u91 91),(R (R Z4492 u102 102) u114 114),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R (R Z1763 u102 102) u114 114),(R Z5568 u112 112),(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨Z2683,Z6354,Z2683,Z2683⟩,⟨Z3506,Z7216,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3775,Z7442,(R u68 Z164 68)⟩,⟨Z1154,(R (R (R Z5089 u32 32) u91 91) u96 96),Z1154,Z1154⟩,⟨Z2028,(R (R Z5681 u102 102) u114 114),Z2028,Z2028⟩,⟨(R Z2881 u64 64),Z6646,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z387,Z4154,Z7621,Z387⟩,⟨Z1311,Z5290,Z1311,Z1311⟩,⟨Z2182,(R Z5855 u114 114),Z2182,Z2182⟩,⟨(R u121 Z2978 121),Z6899,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u78 Z692 78),Z4386,Z7806,(R u78 Z692 78)⟩,⟨Z1531,(R (R Z5467 u91 91) u114 114),Z1531,Z1531⟩,⟨(R Z2448 u112 112),Z6182,(R Z2448 u112 112),(R Z2448 u112 112)⟩,⟨(R (R Z3314 u96 96) u112 112),Z7080,(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩,⟨⟨(R u68 Z999 68),Z4547,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1817,(R (R Z5599 u32 32) u96 96),Z1817,Z1817⟩,⟨(R u53 Z2724 53),Z6422,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3581,Z7255,Z3581,Z3581⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3591,(R Z7264 u64 64),(R u1 Z9 1)⟩,⟨(R u68 Z1010 68),(R Z4567 u114 114),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1828 4),(R (R Z5604 u32 32) u96 96),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2729 53),Z6450,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z169 68),Z3784,Z7456,(R u68 Z169 68)⟩,⟨Z1160,(R (R Z5117 u32 32) u96 96),Z1160,Z1160⟩,⟨Z2034,(R (R Z5691 u102 102) u112 112),Z2034,Z2034⟩,⟨Z2890,(R Z6669 u64 64),Z2890,Z2890⟩⟩,⟨⟨(R u1 Z398 1),(R Z4167 u114 114),Z7633,(R u1 Z398 1)⟩,⟨Z1319,(R (R (R Z5314 u32 32) u91 91) u96 96),Z1319,Z1319⟩,⟨Z2197,Z5914,Z2197,Z2197⟩,⟨(R u57 Z3000 57),Z6906,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u110 (R u78 Z698 78) 110),(R Z4398 u114 114),(R Z7822 u64 64),(R u110 (R u78 Z698 78) 110)⟩,⟨(R u78 Z1536 78),(R (R Z5478 u91 91) u124 124),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2472,Z6206,Z2472,Z2472⟩,⟨Z3321,Z7093,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3642,(R Z7296 u77 77),(R u65 Z26 65)⟩,⟨(R u117 Z1062 117),(R Z4626 u114 114),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1864 68),(R (R Z5620 u32 32) u96 96),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2751 117),Z6506,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z225 u77 77),Z3827,(R Z7480 u47 47),(R Z225 u77 77)⟩,⟨Z1181,(R (R Z5135 u102 102) u124 124),Z1181,Z1181⟩,⟨(R (R Z2080 u102 102) u112 112),Z5730,(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨Z2907,Z6725,Z2907,Z2907⟩⟩,⟨⟨(R u78 Z472 78),(R Z4254 u91 91),(R Z7685 u47 47),(R u78 Z472 78)⟩,⟨Z1349,(R (R (R Z5349 u32 32) u96 96) u124 124),Z1349,Z1349⟩,⟨Z2237,Z6006,Z2237,Z2237⟩,⟨Z3072,Z6934,Z3072,Z3072⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R Z4439 u32 32) u96 96),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u15 Z1573 15),(R (R Z5512 u32 32) u96 96),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2613,(R Z6262 u77 77),Z2613,Z2613⟩,⟨Z3380,(R Z7157 u64 64),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3692,(R (R Z7352 u64 64) u77 77),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1105,(R Z4660 u112 112),Z1105,Z1105⟩,⟨(R Z1945 u46 46),(R (R (R Z5636 u32 32) u96 96) u112 112),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R (R Z2805 u102 102) u114 114),Z6546,(R (R Z2805 u102 102) u114 114),(R (R Z2805 u102 102) u114 114)⟩⟩,⟨⟨(R Z328 u79 79),Z3862,Z7517,(R Z328 u79 79)⟩,⟨Z1221,(R Z5184 u124 124),Z1221,Z1221⟩,⟨(R u121 Z2121 121),(R Z5769 u112 112),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2929 57),(R Z6792 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z548 4),(R (R (R Z4318 u32 32) u91 91) u96 96),(R Z7722 u64 64),(R u4 Z548 4)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R Z5404 u114 114),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨Z2267,Z6070,Z2267,Z2267⟩,⟨(R Z3180 u64 64),(R Z7000 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z911,(R (R Z4463 u32 32) u96 96),Z911,Z911⟩,⟨Z1706,(R Z5539 u124 124),Z1706,Z1706⟩,⟨Z2668,Z6318,Z2668,Z2668⟩,⟨Z3470,(R (R Z7187 u64 64) u77 77),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3735,(R (R Z7397 u64 64) u77 77),(R u4 Z152 4)⟩,⟨Z1128,(R Z4724 u124 124),Z1128,Z1128⟩,⟨Z2013,(R (R Z5652 u32 32) u96 96),Z2013,Z2013⟩,⟨(R u117 Z2843 117),(R Z6592 u47 47),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z361 68),Z3885,(R Z7577 u64 64),(R u68 Z361 68)⟩,⟨(R u121 Z1271 121),(R (R Z5242 u32 32) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u110 Z2167 110),(R (R Z5817 u112 112) u114 114),(R u110 Z2167 110),(R u110 Z2167 110)⟩,⟨Z2946,(R Z6847 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u68 Z587 68),(R Z4362 u91 91),(R (R Z7767 u47 47) u64 64),(R u68 Z587 68)⟩,⟨(R Z1498 u77 77),(R (R (R Z5438 u32 32) u91 91) u96 96),(R Z1498 u77 77),(R Z1498 u77 77)⟩,⟨(R u110 Z2322 110),Z6138,(R u110 Z2322 110),(R u110 Z2322 110)⟩,⟨Z3247,Z7038,Z3247,Z3247⟩⟩,⟨⟨Z970,(R (R Z4502 u102 102) u124 124),Z970,Z970⟩,⟨Z1788,(R (R (R Z5588 u32 32) u96 96) u102 102),Z1788,Z1788⟩,⟨Z2692,Z6374,Z2692,Z2692⟩,⟨Z3547,Z7227,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3596,(R Z7277 u64 64),(R u1 Z13 1)⟩,⟨(R u68 Z1016 68),Z4590,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1836 4),(R (R Z5608 u32 32) u96 96),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2736 53),Z6466,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z173 68),Z3793,Z7462,(R u68 Z173 68)⟩,⟨Z1164,(R (R (R Z5121 u32 32) u96 96) u114 114),Z1164,Z1164⟩,⟨Z2044,(R (R (R Z5695 u102 102) u114 114) u124 124),Z2044,Z2044⟩,⟨Z2895,(R Z6678 u47 47),Z2895,Z2895⟩⟩,⟨⟨(R u65 Z422 65),Z4175,(R Z7642 u64 64),(R u65 Z422 65)⟩,⟨Z1329,(R (R Z5324 u91 91) u124 124),Z1329,Z1329⟩,⟨Z2213,Z5962,Z2213,Z2213⟩,⟨(R u57 Z3010 57),(R Z6914 u47 47),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u15 Z708 15),(R (R (R Z4423 u32 32) u96 96) u102 102),(R Z7832 u64 64),(R u15 Z708 15)⟩,⟨(R u78 Z1546 78),(R (R Z5494 u91 91) u114 114),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6222 u47 47),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3337,Z7107,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3649,(R (R Z7304 u47 47) u77 77),(R u65 Z30 65)⟩,⟨(R u117 Z1069 117),(R Z4640 u124 124),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u53 Z1879 53),(R (R Z5624 u32 32) u96 96),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2755 53),Z6514,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R Z250 u14 14),Z3831,(R (R Z7487 u47 47) u64 64),(R Z250 u14 14)⟩,⟨Z1192,(R Z5145 u124 124),Z1192,Z1192⟩,⟨(R u57 Z2086 57),(R (R Z5740 u114 114) u124 124),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2911,Z6746,Z2911,Z2911⟩⟩,⟨⟨Z490,(R Z4266 u102 102),Z7692,Z490⟩,⟨Z1365,(R (R Z5360 u102 102) u124 124),Z1365,Z1365⟩,⟨Z2241,Z6022,Z2241,Z2241⟩,⟨Z3076,Z6941,Z3076,Z3076⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4446 u32 32) u96 96) u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R Z5516 u32 32) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,⟨Z2639,(R (R Z6282 u47 47) u77 77),Z2639,Z2639⟩,⟨Z3410,(R Z7164 u47 47),Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3713,(R (R Z7367 u47 47) u77 77),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1115,(R Z4676 u114 114),Z1115,Z1115⟩,⟨(R Z1950 u46 46),(R (R (R (R Z5640 u32 32) u96 96) u114 114) u124 124),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2809 53),(R Z6558 u47 47),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R Z333 u79 79),Z3873,Z7526,(R Z333 u79 79)⟩,⟨Z1231,(R (R (R Z5209 u32 32) u91 91) u96 96),Z1231,Z1231⟩,⟨(R u121 Z2128 121),(R (R Z5776 u114 114) u124 124),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2934 121),(R Z6805 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4324 u91 91) u102 102),(R Z7730 u47 47),(R u4 Z557 4)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z5412 u124 124),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R (R Z2289 u112 112) u124 124),Z6094,(R (R Z2289 u112 112) u124 124),(R (R Z2289 u112 112) u124 124)⟩,⟨(R u110 Z3200 110),(R Z7008 u64 64),(R u110 Z3200 110),(R u110 Z3200 110)⟩⟩,⟨⟨Z917,(R (R Z4467 u32 32) u96 96),Z917,Z917⟩,⟨Z1729,(R Z5556 u124 124),Z1729,Z1729⟩,⟨Z2673,Z6330,Z2673,Z2673⟩,⟨Z3489,Z7195,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3741,(R Z7422 u64 64),(R u4 Z156 4)⟩,⟨Z1132,Z5077,Z1132,Z1132⟩,⟨Z2021,(R Z5661 u102 102),Z2021,Z2021⟩,⟨(R u117 Z2847 117),Z6610,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z371 68),Z4135,(R Z7587 u64 64),(R u68 Z371 68)⟩,⟨Z1288,(R (R Z5246 u32 32) u96 96),Z1288,Z1288⟩,⟨(R u110 Z2174 110),Z5830,(R u110 Z2174 110),(R u110 Z2174 110)⟩,⟨(R u57 Z2950 57),(R Z6873 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u15 Z612 15),(R (R Z4371 u32 32) u96 96),(R Z7788 u47 47),(R u15 Z612 15)⟩,⟨Z1507,(R (R (R Z5442 u32 32) u91 91) u96 96),Z1507,Z1507⟩,⟨(R u110 (R u78 Z2384 78) 110),(R Z6158 u47 47),(R u110 (R u78 Z2384 78) 110),(R u110 (R u78 Z2384 78) 110)⟩,⟨Z3260,(R Z7052 u64 64),Z3260,Z3260⟩⟩,⟨⟨(R u4 Z980 4),Z4518,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1799,(R (R (R (R Z5592 u32 32) u96 96) u102 102) u114 114),Z1799,Z1799⟩,⟨(R (R Z2714 u114 114) u124 124),Z6394,(R (R Z2714 u114 114) u124 124),(R (R Z2714 u114 114) u124 124)⟩,⟨Z3568,Z7239,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3613,(R Z7284 u47 47),(R u1 Z17 1)⟩,⟨(R u53 Z1036 53),(R Z4599 u114 114),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u68 Z1851 68),(R (R Z5612 u32 32) u96 96),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2740 117),Z6486,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u1 Z180 1),Z3800,Z7469,(R u1 Z180 1)⟩,⟨Z1172,(R (R Z5125 u32 32) u96 96),Z1172,Z1172⟩,⟨Z2050,(R (R Z5702 u102 102) u124 124),Z2050,Z2050⟩,⟨Z2899,(R Z6702 u47 47),Z2899,Z2899⟩⟩,⟨⟨Z440,Z4187,Z7655,Z440⟩,⟨Z1337,(R (R Z5341 u32 32) u96 96),Z1337,Z1337⟩,⟨Z2224,Z5978,Z2224,Z2224⟩,⟨(R u57 Z3014 57),(R Z6920 u77 77),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u15 Z716 15),(R (R Z4430 u32 32) u96 96),(R (R Z7841 u47 47) u64 64),(R u15 Z716 15)⟩,⟨(R u15 Z1565 15),(R (R Z5500 u91 91) u124 124),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6232 u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3353,Z7126,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3674,(R Z7330 u77 77),(R u65 Z34 65)⟩,⟨Z1088,(R (R Z4651 u112 112) u114 114),Z1088,Z1088⟩,⟨(R u117 Z1911 117),(R (R Z5628 u32 32) u96 96),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2759 53),Z6528,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u78 Z268 78),Z3839,Z7501,(R u78 Z268 78)⟩,⟨Z1205,Z5152,Z1205,Z1205⟩,⟨(R u57 Z2097 57),(R Z5751 u124 124),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z2918 57),(R Z6763 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z517,Z4282,Z7699,Z517⟩,⟨Z1397,(R Z5375 u112 112),Z1397,Z1397⟩,⟨Z2248,(R Z6038 u77 77),Z2248,Z2248⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6948,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z864,(R (R Z4452 u32 32) u96 96),Z864,Z864⟩,⟨Z1659,(R (R Z5520 u32 32) u96 96),Z1659,Z1659⟩,⟨Z2658,(R (R Z6292 u64 64) u77 77),Z2658,Z2658⟩,⟨Z3417,(R Z7172 u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3721,(R (R Z7382 u64 64) u77 77),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1119,(R (R Z4683 u114 114) u124 124),Z1119,Z1119⟩,⟨(R Z1999 u47 47),(R (R (R Z5644 u32 32) u96 96) u124 124),(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨(R u53 Z2819 53),(R Z6566 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3877,(R Z7551 u64 64),(R u4 Z340 4)⟩,⟨Z1235,(R (R Z5222 u32 32) u96 96),Z1235,Z1235⟩,⟨Z2140,(R Z5783 u124 124),Z2140,Z2140⟩,⟨(R u121 Z2938 121),(R Z6826 u47 47),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4338 u91 91),(R Z7745 u47 47),(R u4 Z564 4)⟩,⟨Z1470,(R Z5423 u91 91),Z1470,Z1470⟩,⟨(R (R Z2293 u112 112) u124 124),(R Z6106 u77 77),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨(R Z3233 u64 64),(R Z7024 u47 47),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z941,(R Z4480 u102 102),Z941,Z941⟩,⟨Z1738,(R Z5563 u124 124),Z1738,Z1738⟩,⟨Z2679,(R Z6346 u64 64),Z2679,Z2679⟩,⟨Z3498,(R Z7201 u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3760,Z7435,(R u68 Z161 68)⟩,⟨Z1137,(R Z5082 u114 114),Z1137,Z1137⟩,⟨Z2025,(R Z5676 u102 102),Z2025,Z2025⟩,⟨Z2872,Z6630,Z2872,Z2872⟩⟩,⟨⟨(R u68 Z378 68),(R Z4143 u102 102),(R Z7602 u47 47),(R u68 Z378 68)⟩,⟨Z1302,Z5264,Z1302,Z1302⟩,⟨Z2178,(R (R Z5841 u112 112) u114 114),Z2178,Z2178⟩,⟨(R u57 Z2954 57),Z6884,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u78 Z689 78),Z4378,(R Z7796 u64 64),(R u78 Z689 78)⟩,⟨(R (R Z1523 u14 14) u32 32),(R Z5455 u91 91),(R (R Z1523 u14 14) u32 32),(R (R Z1523 u14 14) u32 32)⟩,⟨Z2439,(R Z6170 u77 77),Z2439,Z2439⟩,⟨(R (R Z3311 u112 112) u124 124),(R (R Z7067 u64 64) u77 77),(R (R Z3311 u112 112) u124 124),(R (R Z3311 u112 112) u124 124)⟩⟩,⟨⟨(R u4 Z987 4),Z4540,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1813,(R (R (R Z5596 u32 32) u96 96) u102 102),Z1813,Z1813⟩,⟨(R (R Z2718 u114 114) u124 124),Z6409,(R (R Z2718 u114 114) u124 124),(R (R Z2718 u114 114) u124 124)⟩,⟨Z3575,Z7246,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3635,(R (R Z7291 u47 47) u64 64),(R u65 Z22 65)⟩,⟨(R u117 Z1053 117),(R Z4612 u124 124),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1859 68),(R (R Z5616 u32 32) u96 96),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2745 117),Z6494,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z202 65),Z3808,Z7474,(R u65 Z202 65)⟩,⟨Z1177,(R Z5130 u102 102),Z1177,Z1177⟩,⟨Z2066,Z5709,Z2066,Z2066⟩,⟨Z2903,(R Z6712 u64 64),Z2903,Z2903⟩⟩,⟨⟨(R Z462 u14 14),(R Z4206 u102 102),(R Z7675 u47 47),(R Z462 u14 14)⟩,⟨Z1342,(R (R (R Z5345 u32 32) u96 96) u112 112),Z1342,Z1342⟩,⟨Z2233,Z5990,Z2233,Z2233⟩,⟨(R u121 Z3039 121),(R Z6927 u77 77),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R (R u15 Z730 15) u47 47),(R (R Z4434 u32 32) u96 96),(R (R Z7852 u47 47) u64 64),(R (R u15 Z730 15) u47 47)⟩,⟨(R u15 Z1569 15),(R Z5508 u91 91),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2576,(R Z6246 u77 77),Z2576,Z2576⟩,⟨Z3373,(R Z7136 u64 64),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3682,(R Z7344 u77 77),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1100,(R Z4655 u112 112),Z1100,Z1100⟩,⟨(R Z1919 u102 102),(R (R (R (R Z5632 u32 32) u96 96) u112 112) u114 114),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u53 Z2763 53),Z6537,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u15 Z301 15),Z3858,Z7510,(R u15 Z301 15)⟩,⟨Z1209,Z5163,Z1209,Z1209⟩,⟨(R u121 Z2112 121),Z5756,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2922 57),Z6782,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z543 u91 91),Z4295,(R Z7709 u47 47),(R Z543 u91 91)⟩,⟨Z1409,(R Z5390 u112 112),Z1409,Z1409⟩,⟨Z2259,Z6054,Z2259,Z2259⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z6981 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z887,(R (R (R Z4459 u32 32) u96 96) u124 124),Z887,Z887⟩,⟨(R u65 Z1692 65),(R Z5530 u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2663,Z6306,Z2663,Z2663⟩,⟨Z3427,(R Z7179 u77 77),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3727,(R (R Z7387 u64 64) u77 77),(R u4 Z144 4)⟩,⟨Z1124,Z4714,Z1124,Z1124⟩,⟨Z2007,(R (R Z5648 u32 32) u96 96),Z2007,Z2007⟩,⟨(R u117 Z2833 117),Z6578,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z347 4),Z3881,(R (R Z7565 u47 47) u64 64),(R u4 Z347 4)⟩,⟨(R u57 Z1245 57),(R (R Z5238 u32 32) u96 96),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2161 u46 46),(R (R Z5796 u112 112) u114 114),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2942 121),(R Z6836 u47 47),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4346 u91 91) u114 114),Z7757,(R u68 Z580 68)⟩,⟨Z1474,(R (R (R Z5434 u32 32) u91 91) u96 96),Z1474,Z1474⟩,⟨(R (R Z2318 u46 46) u47 47),Z6122,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3242,(R Z7034 u47 47),Z3242,Z3242⟩⟩,⟨⟨Z966,(R Z4496 u102 102),Z966,Z966⟩,⟨(R (R Z1764 u102 102) u114 114),(R Z5570 u112 112),(R (R Z1764 u102 102) u114 114),(R (R Z1764 u102 102) u114 114)⟩,⟨Z2684,Z6358,Z2684,Z2684⟩,⟨Z3530,Z7220,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3776,(R Z7443 u64 64),(R u68 Z165 68)⟩,⟨Z1155,(R (R Z5102 u32 32) u96 96),Z1155,Z1155⟩,⟨Z2029,(R Z5682 u102 102),Z2029,Z2029⟩,⟨Z2882,(R Z6650 u64 64),Z2882,Z2882⟩⟩,⟨⟨(R u1 Z389 1),Z4158,(R Z7622 u64 64),(R u1 Z389 1)⟩,⟨Z1313,(R Z5296 u112 112),Z1313,Z1313⟩,⟨Z2186,(R (R Z5860 u114 114) u124 124),Z2186,Z2186⟩,⟨(R u121 Z2979 121),(R Z6900 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u110 (R u78 Z693 78) 110),Z4390,(R Z7807 u64 64),(R u110 (R u78 Z693 78) 110)⟩,⟨(R u78 Z1532 78),(R Z5468 u91 91),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R (R Z2449 u79 79) u112 112),Z6186,(R (R Z2449 u79 79) u112 112),(R (R Z2449 u79 79) u112 112)⟩,⟨(R (R (R Z3315 u96 96) u112 112) u124 124),(R Z7081 u64 64),(R (R (R Z3315 u96 96) u112 112) u124 124),(R (R (R Z3315 u96 96) u112 112) u124 124)⟩⟩,⟨⟨(R u68 Z1002 68),Z4556,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1818,(R (R Z5600 u32 32) u96 96),Z1818,Z1818⟩,⟨(R u53 Z2725 53),Z6426,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3583,(R Z7256 u64 64),Z3583,Z3583⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37516 ok37516)
