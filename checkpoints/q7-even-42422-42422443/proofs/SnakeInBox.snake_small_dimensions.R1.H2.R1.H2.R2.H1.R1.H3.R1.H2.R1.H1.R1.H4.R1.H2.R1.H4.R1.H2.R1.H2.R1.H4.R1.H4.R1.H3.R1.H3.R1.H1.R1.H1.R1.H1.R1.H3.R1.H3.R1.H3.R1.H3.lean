import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s14514 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 8117423154432903200782) (lf 548869) (lf 548869)) (lf 26941055082509) (lf 6107619359) (lf 1089590)) (node (node (lf 1171471) (lf 7010591492808599076886) (lf 1171471) (lf 1171471)) (lf 136351858458792) (lf 2023603) (lf 138546921832476)) (node (node (lf 12416458905) (lf 1153012775078117412) (lf 12416458905) (lf 12416458905)) (lf 109964519030918) (lf 3383707) (lf 12483035194)) (node (lf 855771900802154638) (lf 48934106587159) (lf 3244369) (lf 990876586591076364))) (node (node (node (lf 1597603) (lf 855771894291628052) (lf 1597603) (lf 1597603)) (lf 11142112669538808283150) (lf 1876069) (lf 15301910628)) (node (node (lf 3288604689) (lf 1153009475872096282) (lf 3288604689) (lf 3288604689)) (lf 103366643826842) (lf 2007269) (lf 963857188119035934)) (node (node (lf 981886983952621706) (lf 7674701309857208188966) (lf 981886983952621706) (lf 981886983952621706)) (lf 14564270279) (lf 3227925) (lf 14362329174)) (node (lf 12013854883) (lf 1777753) (lf 3285391) (lf 846773490995822604))) (node (node (node (lf 598033) (lf 846777889042399252) (lf 598033) (lf 598033)) (lf 1482805) (lf 15638241449) (lf 94561624227868)) (node (node (lf 12013756563) (lf 7010501426313609642016) (lf 12013756563) (lf 12013756563)) (lf 139100905971885) (lf 136905775456473) (lf 119852807667758)) (node (node (lf 51131384602653) (lf 1153049059767681072) (lf 51131384602653) (lf 51131384602653)) (lf 13960323268) (lf 3260709) (lf 117656200593486)) (node (lf 88858040197222780681601030) (lf 121510733439131) (lf 3408255) (lf 140750239547404))) (node (node (node (lf 1384601) (lf 990910671452045332) (lf 1384601) (lf 1384601)) (lf 34638441930791) (lf 1712305) (lf 16643981340)) (node (node (lf 963853893275631750) (lf 7674692299359418548256) (lf 963853893275631750) (lf 963853893275631750)) (lf 1597507) (lf 2072701) (lf 119855223881774)) (node (node (lf 2080563215) (lf 1153029269363392572) (lf 2080563215) (lf 2080563215)) (lf 1728707) (lf 3227961) (lf 84664140333068)) (node (lf 7046897705) (lf 14832853197) (lf 837764097616855084) (lf 6789122473134578204686)))) (node (node (node (node (lf 548875) (lf 846759197344448532) (lf 548875) (lf 548875)) (lf 90673421238057828838834188) (lf 8523538511) (lf 125353251864630)) (node (node (lf 711647915559436422) (lf 7305757412386998288406) (lf 711647915559436422) (lf 711647915559436422)) (lf 1116994424494424216) (lf 8121131109) (lf 86867861487646)) (node (node (lf 1269787) (lf 1153018272636338212) (lf 1269787) (lf 1269787)) (lf 4899528773) (lf 3293449) (lf 117661435084876)) (node (lf 87046200935750735069642768) (lf 119311441748167) (lf 3227993) (lf 846764694902669324))) (node (node (node (lf 303109) (lf 1044923081459761172) (lf 303109) (lf 303109)) (lf 11879686313) (lf 134155989721284) (lf 16912523388)) (node (node (lf 11879456911) (lf 7010591495007622332442) (lf 11879456911) (lf 11879456911)) (lf 33539064504349) (lf 8121147495) (lf 86869875097630)) (node (node (lf 33537319477275) (lf 1153022671488221232) (lf 33537319477275) (lf 33537319477275)) (lf 15638012101) (lf 3211543) (lf 15301640288)) (node (lf 55528894341157) (lf 103972048137830297584074776) (lf 3424633) (lf 846777889042399244))) (node (node (node (lf 79791760605869320014184452) (lf 140749836845076) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (lf 93091568025198314593337364) (lf 811051) (lf 12080021532)) (node (node (lf 10182728842672787832836) (lf 7010510433512864399392) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 138551150149804) (lf 136905641107641) (lf 14630469678)) (node (node (lf 51131384569869) (lf 7969849224932702535736) (lf 51131384569869) (lf 51131384569869)) (lf 44535523106831) (lf 3309863) (lf 8456503374)) (node (lf 92370185240710) (lf 120960977617050) (lf 94566925828124) (lf 140752253059084))) (node (node (node (lf 1138699) (lf 7010456384819777716246) (lf 1138699) (lf 1138699)) (lf 93696104730989123407855654) (lf 17248690353) (lf 112158642372636)) (node (node (lf 2214797335) (lf 1153024869437767712) (lf 2214797335) (lf 2214797335)) (lf 115462010077379) (lf 14020088513050138345532) (lf 12080234548)) (node (node (lf 88521357615247) (lf 1153035866433257532) (lf 88521357615247) (lf 88521357615247)) (lf 14698569875) (lf 3440955) (lf 101158828015628)) (node (lf 15637749927) (lf 6510305367) (lf 8925921326) (lf 6936723447322287325198)))) (node (node (node (node (lf 1204357) (lf 828746997589819412) (lf 1204357) (lf 1204357)) (lf 12617908397) (lf 6510321753) (lf 102263641866298)) (node (node (lf 1187857) (lf 7969849206241004863510) (lf 1187857) (lf 1187857)) (lf 94905178115550791936065562) (lf 7852564533) (lf 837756398552432670)) (node (node (lf 85232590831888008332066826) (lf 8117360117232259432486) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 5436416069) (lf 3260685) (lf 14630469710)) (node (lf 88521290481808) (lf 135804250415255) (lf 3277151) (lf 1044923081459761164))) (node (node (node (lf 122887) (lf 140748494503956) (lf 122887) (lf 122887)) (lf 3959857203) (lf 13208400238713586335782) (lf 117656804573262)) (node (node (lf 14027202705) (lf 1153024869035114522) (lf 14027202705) (lf 14027202705)) (lf 68723570860061) (lf 8523800631) (lf 117659287601196)) (node (node (lf 51129237069845) (lf 7969849220534656024624) (lf 51129237069845) (lf 51129237069845)) (lf 5302231115) (lf 3326231) (lf 138553766936676)) (node (lf 99517145063587) (lf 14564384921) (lf 3375485) (lf 855787287454646284))) (node (node (node (lf 1384583) (lf 990895278289027092) (lf 1384583) (lf 1384583)) (lf 103916265447589) (lf 7315693613) (lf 8456159260)) (node (node (lf 84022336846697872777953286) (lf 1153018272367902752) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 69823216705591) (lf 136904835801273) (lf 16643981358)) (node (node (lf 2214846487) (lf 7969930289725995352120) (lf 2214846487) (lf 2214846487)) (lf 101553310987325458780586000) (lf 3457327) (lf 117656200675414)) (node (lf 2751782949) (lf 53332555816989) (lf 102263507337244) (lf 140747017977870))) (node (node (node (lf 10403045515) (lf 6936696430122569564182) (lf 10403045515) (lf 10403045515)) (lf 31339772813353) (lf 974947) (lf 981902372551442460)) (node (node (lf 3825410069) (lf 7969849211738563002400) (lf 3825410069) (lf 3825410069)) (lf 11953940561512800755716) (lf 140754468896988) (lf 12080627764)) (node (node (lf 105014166282383) (lf 7969930293024530235454) (lf 105014166282383) (lf 105014166282383)) (lf 16443482329) (lf 3547567) (lf 120952453234700)) (node (lf 12416589993) (lf 6510272591) (lf 117656804573230) (lf 8117360104038119899150)))) (node (node (node (node (lf 1335435) (lf 140747823333396) (lf 1335435) (lf 1335435)) (lf 34637904994319) (lf 6510288929) (lf 14630838362)) (node (node (lf 5435957263) (lf 6789122479731647971354) (lf 5435957263) (lf 5435957263)) (lf 103916399648923) (lf 16712114357) (lf 981871586225799198)) (node (node (lf 120407194820747) (lf 1153022670817132582) (lf 120407194820747) (lf 120407194820747)) (lf 7047094345) (lf 3260687) (lf 1032270)) (node (lf 10805772432) (lf 972895731106496662) (lf 3457383) (lf 846766893925957644))) (node (node (node (lf 1171591) (lf 140748628738068) (lf 1171591) (lf 1171591)) (lf 12148170899) (lf 66527500754985) (lf 136348502523982)) (node (node (lf 1812127763) (lf 8117540254620284813338) (lf 1812127763) (lf 1812127763)) (lf 68723570745373) (lf 13872496543863466164280) (lf 11543756844)) (node (node (lf 33537319477269) (lf 1153030368069730352) (lf 33537319477269) (lf 33537319477269)) (lf 44535388872717) (lf 3178785) (lf 16912466044)) (node (lf 8412490009117514285188) (lf 1117012018962432152) (lf 3473789) (lf 1044938474622779404))) (node (node (node (lf 1646725) (lf 990896377800671252) (lf 1646725) (lf 1646725)) (lf 1098981675520925874) (lf 2105577) (lf 14630469660)) (node (node (lf 118208171548823) (lf 7969822190140798730272) (lf 118208171548823) (lf 118208171548823)) (lf 69823216672799) (lf 9187586568371679461560) (lf 6443089966)) (node (node (lf 2080595991) (lf 7674701321951836094524) (lf 2080595991) (lf 2080595991)) (lf 114912656949392) (lf 3424565) (lf 138546921832544)) (node (lf 3288670245) (lf 68725987057741) (lf 86870478929950) (lf 7010438366023221690382))) (node (node (node (lf 80999653353768227677749252) (lf 7305658333195195957270) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 11511308765289616048152) (lf 2023669) (lf 119853210615836)) (node (node (lf 5973155865) (lf 1153035864554209312) (lf 5973155865) (lf 5973155865)) (lf 1630279) (lf 17249050873) (lf 14630469686)) (node (node (lf 105014031999119) (lf 1153040265822011472) (lf 105014031999119) (lf 105014031999119)) (lf 134154915823812) (lf 3211591) (lf 990874387567788044)) (node (lf 3959791659) (lf 6510207007) (lf 918833288956182580) (lf 7010609502809062080526))))) (node (node (node (node (node (lf 155655) (lf 1153025967741452302) (lf 155655) (lf 155655)) (lf 33538393350157) (lf 8523571279) (lf 9060335670)) (node (node (lf 81604190059559036492267526) (lf 8117396137233185439766) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (lf 136351858458776) (lf 1728691) (lf 810734799580200990)) (node (node (lf 14563942553) (lf 6789194542823244169252) (lf 14563942553) (lf 14563942553)) (lf 963880284776317062) (lf 3178761) (lf 138550948364346)) (node (lf 855771350710796430) (lf 5973401671) (lf 3260753) (lf 140747823333388))) (node (node (node (lf 7158066364012550996100) (lf 936836688792256532) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 1450033) (lf 57731139018789) (lf 835589)) (node (node (lf 5436088337) (lf 8117315074638915878938) (lf 5436088337) (lf 5436088337)) (lf 104466155454618) (lf 16443547829) (lf 963857190132301854)) (node (node (lf 981886983751221386) (lf 7969849215037097885734) (lf 981886983751221386) (lf 981886983751221386)) (lf 15638012103) (lf 3277077) (lf 14630518874)) (node (lf 97867676287139) (lf 66526963769431) (lf 3482023) (lf 936845484885409804))) (node (node (node (lf 335897) (lf 855785088431357972) (lf 335897) (lf 335897)) (lf 33538930286613) (lf 16712016073) (lf 11543085084)) (node (node (lf 14161240211) (lf 1153011675298037792) (lf 14161240211) (lf 14161240211)) (lf 103916332548268) (lf 136905775325369) (lf 8456159278)) (node (node (lf 33537050976269) (lf 8560136028093227171896) (lf 33537050976269) (lf 33537050976269)) (lf 14765654221) (lf 3309861) (lf 119853210615886)) (node (lf 88859811084653856798556166) (lf 14765744338) (lf 3441023) (lf 990906273405468684))) (node (node (node (lf 1646745) (lf 140751984590868) (lf 1646745) (lf 1646745)) (lf 34638441930775) (lf 17248886993) (lf 16912449564)) (node (node (lf 963857191877664902) (lf 7969840204539308245024) (lf 963857191877664902) (lf 963857191877664902)) (lf 4765294659) (lf 14020088513050675347548) (lf 8456503342)) (node (node (lf 4228112407) (lf 7969885255928744820796) (lf 4228112407) (lf 4228112407)) (lf 1728659) (lf 3309881) (lf 87963077869580)) (node (lf 11342766245) (lf 16980353243) (lf 11543814188) (lf 6936696425724523053070)))) (node (node (node (node (lf 286739) (lf 972859988789870612) (lf 286739) (lf 286739)) (lf 103915728511141) (lf 8523538463) (lf 136348368306230)) (node (node (lf 79174434898054) (lf 7969840199041750106134) (lf 79174434898054) (lf 79174434898054)) (lf 1531963) (lf 8121131061) (lf 86869874753566)) (node (node (lf 32437673631771) (lf 8560136017098110894116) (lf 32437673631771) (lf 32437673631771)) (lf 5436416071) (lf 3326217) (lf 13690994764)) (node (lf 10625756950164884619280) (lf 119311441748119) (lf 3277145) (lf 855771894291628044))) (node (node (node (lf 565253) (lf 140748226035732) (lf 565253) (lf 565253)) (lf 11879686289) (lf 134155989721252) (lf 1089662)) (node (node (lf 14026940559) (lf 8117396139432208695322) (lf 14026940559) (lf 14026940559)) (lf 68723570860085) (lf 8121147447) (lf 11543101484)) (node (node (lf 51129505521691) (lf 7010609521500759752752) (lf 51129505521691) (lf 51129505521691)) (lf 14564335817) (lf 3227927) (lf 16643981408)) (node (lf 88253503491431971867082756) (lf 12691900407449987383320) (lf 3449251) (lf 855785088431357964))) (node (node (node (lf 1106053) (lf 855787287454646292) (lf 1106053) (lf 1106053)) (lf 103916265447603) (lf 13355992207900459745322) (lf 1135006070465789980)) (node (node (lf 10182836929063844724740) (lf 6936768493214165762080) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 1564735) (lf 141303956185305) (lf 786478)) (node (node (lf 1302559) (lf 8117423177522647384120) (lf 1302559) (lf 1302559)) (lf 5436465167) (lf 3326247) (lf 981902372954128470)) (node (lf 11275657350) (lf 14698561690) (lf 8925855772) (lf 720654007852498958))) (node (node (node (lf 1006739467) (lf 8117261029244364079126) (lf 1006739467) (lf 1006739467)) (lf 93696104730989123407855638) (lf 140753059315888) (lf 119852807864348)) (node (node (lf 3825410071) (lf 7231979448788838760480) (lf 3825410071) (lf 3825410071)) (lf 55530505183301) (lf 114852565098911132447113276) (lf 119858847760436)) (node (node (lf 105014166282395) (lf 1153040264479834172) (lf 105014166282395) (lf 105014166282395)) (lf 14564352197) (lf 3473723) (lf 103358119706636)) (node (lf 11879653541) (lf 6510305359) (lf 9060139054) (lf 8117315068041846112270)))) (node (node (node (node (lf 1335429) (lf 846761396367736852) (lf 1335429) (lf 1335429)) (lf 12617883812) (lf 6510321745) (lf 1026922978548154426)) (node (node (lf 1140973581) (lf 8117423158830949711894) (lf 1140973581) (lf 1140973581)) (lf 94905178124557991190806554) (lf 16980582645) (lf 10603839518)) (node (node (lf 102815008776339) (lf 1153018272770555942) (lf 102815008776339) (lf 102815008776339)) (lf 5973286981) (lf 3162383) (lf 786510)) (node (lf 10805821592) (lf 118211661586583) (lf 3318163) (lf 140748226035724))) (node (node (node (lf 188423) (lf 846767993437601812) (lf 188423) (lf 188423)) (lf 3959873587) (lf 13208400238163494748198) (lf 119855693643854)) (node (node (lf 1204243) (lf 8117423161029972967450) (lf 1204243) (lf 1204243)) (lf 33538661785629) (lf 7986798647) (lf 119858310889516)) (node (node (lf 33537051025421) (lf 8117423173124600873008) (lf 33537051025421) (lf 33537051025421)) (lf 6107553867) (lf 3162395) (lf 15301853284)) (node (lf 99517413499043) (lf 136903762043033) (lf 3391869) (lf 936852081955274764))) (node (node (node (lf 1187973) (lf 1044938474622779412) (lf 1187973) (lf 1187973)) (lf 134702591025317) (lf 8389501005) (lf 12482723868)) (node (node (lf 84023517438318590189256710) (lf 6936804522011184791584) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 69823216705583) (lf 9445854497302812360920) (lf 16912449582)) (node (node (lf 2214846479) (lf 1153035866164822072) (lf 2214846479) (lf 2214846479)) (lf 12396644407632502259728) (lf 3522863) (lf 1135026961187078234)) (node (lf 3288670247) (lf 68725718605901) (lf 1089564) (lf 5682272792713718054926))) (node (node (node (lf 10335928459) (lf 7010483406417541988374) (lf 10335928459) (lf 10335928459)) (lf 66524279136309) (lf 974899) (lf 117654187327516)) (node (node (lf 5972893717) (lf 8117423164328507850784) (lf 5972893717) (lf 5972893717)) (lf 13758931139) (lf 140754468896956) (lf 12482723894)) (node (node (lf 87421577519247) (lf 1153035866567475262) (lf 87421577519247) (lf 87421577519247)) (lf 16443449541) (lf 3195205) (lf 127550328307724)) (node (lf 15637815465) (lf 8523620439) (lf 125353251864622) (lf 1153018271159943182)))) (node (node (node (node (lf 1597579) (lf 792721498568917012) (lf 1597579) (lf 1597579)) (lf 34637770711055) (lf 6510223393) (lf 1089632)) (node (node (lf 2214731789) (lf 6936696432321592819738) (lf 2214731789) (lf 2214731789)) (lf 104466222637234) (lf 16980549861) (lf 86867861684254)) (node (node (lf 120409073901723) (lf 7010609516003201613862) (lf 120409073901723) (lf 120409073901723)) (lf 7047159881) (lf 3326223) (lf 119861129461846)) (node (lf 2617548835) (lf 1108004270019068054) (lf 3309929) (lf 140748494503948))) (node (node (node (lf 1237127) (lf 846773490995822612) (lf 1237127) (lf 1237127)) (lf 12550824099) (lf 13282196222757367775272) (lf 119855693693018)) (node (node (lf 10403111059) (lf 1153040262198132762) (lf 10403111059) (lf 10403111059)) (lf 103916399665325) (lf 13872496543863466033208) (lf 12080021550)) (node (node (lf 51129505521685) (lf 1153035865627951152) (lf 51129505521685) (lf 51129505521685)) (lf 51132727140365) (lf 3211553) (lf 9298140910026889052236)) (node (lf 8412526037914533249156) (lf 1794139) (lf 3539325) (lf 140750105313292))) (node (node (node (lf 1253521) (lf 140750239547412) (lf 1253521) (lf 1253521)) (lf 1098979476296319140) (lf 1908913) (lf 786460)) (node (node (lf 118208171532435) (lf 1153022670414479392) (lf 118208171532435) (lf 118208171532435)) (lf 1564858) (lf 1024123) (lf 6845743150)) (node (node (lf 2080595983) (lf 7969849227131725791292) (lf 2080595983) (lf 2080595983)) (lf 1728595) (lf 3424567) (lf 720654007852449804)) (node (lf 3825541157) (lf 53332555702301) (lf 94566925844524) (lf 1153003977508569102))) (node (node (node (lf 81000833945388945089052676) (lf 8117315072439892623382) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 136901614280873) (lf 2007251) (lf 119855223881756)) (node (node (lf 10805780631) (lf 1153040262600785952) (lf 10805780631) (lf 10805780631)) (lf 98530627489893313900199942) (lf 17249042680) (lf 786486)) (node (node (lf 720663361889681550) (lf 1153042464845299792) (lf 720663361889681550) (lf 720663361889681550)) (lf 134155184259268) (lf 3260743) (lf 720660604922314764)) (node (lf 3959808043) (lf 8523620383) (lf 98964972617780) (lf 1153024868229808142))))) (node (node (node (node (node (lf 155659) (lf 720658405899026452) (lf 155659) (lf 155659)) (lf 33538124849165) (lf 6107553823) (lf 117656670355510)) (node (node (lf 81605370651179753903570950) (lf 1153022669743390742) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 1116994424494424216) (lf 135256306499762) (lf 10603642910)) (node (node (lf 14564139161) (lf 6936768495413189017636) (lf 14564139161) (lf 14564139161)) (lf 117661167575174) (lf 3227913) (lf 12483280954)) (node (lf 1318945) (lf 5973401623) (lf 3178841) (lf 792721498568917004))) (node (node (node (lf 106501) (lf 972865486348091412) (lf 106501) (lf 106501)) (lf 11215841098488869093392) (lf 107598678076771388835266596) (lf 1089638)) (node (node (lf 5436219409) (lf 8117360110635189665818) (lf 5436219409) (lf 5436219409)) (lf 1548349) (lf 2007221) (lf 981871586628550686)) (node (node (lf 18143888236565) (lf 8117423167627042734118) (lf 18143888236565) (lf 18143888236565)) (lf 14027399365) (lf 3293461) (lf 136354072559706)) (node (lf 1351717) (lf 12691792317210438467608) (lf 3424627) (lf 990888681219162124))) (node (node (node (lf 598041) (lf 972878680487821332) (lf 598041) (lf 598041)) (lf 31339638464533) (lf 1117020815994978472) (lf 1135001672419213340)) (node (node (lf 945853788618670227) (lf 6789149504627947126816) (lf 945853788618670227) (lf 945853788618670227)) (lf 138551150198964) (lf 141303956283577) (lf 12482723886)) (node (node (lf 51129237020685) (lf 1153024871048380472) (lf 51129237020685) (lf 51129237020685)) (lf 14765629636) (lf 3227943) (lf 119855223881806)) (node (lf 92370185240710) (lf 120960977617050) (lf 3473791) (lf 990910671452045324))) (node (node (node (lf 1646761) (lf 140752253059092) (lf 1646761) (lf 1646761)) (lf 31339772698647) (lf 17248886961) (lf 1032220)) (node (node (lf 963857191810515078) (lf 8117414157129253093408) (lf 963857191810515078) (lf 963857191810515078)) (lf 13356277955) (lf 14020088513050675347516) (lf 98962892046388)) (node (node (lf 4228112399) (lf 1153030368875036732) (lf 4228112399) (lf 4228112399)) (lf 14698602707) (lf 3359035) (lf 90162369560588)) (node (lf 11879653543) (lf 16980353229) (lf 1026915281966759980) (lf 7010483402019495477262)))) (node (node (node (node (lf 548883) (lf 990874387567788052) (lf 548883) (lf 548883)) (lf 103365905588388) (lf 8523472927) (lf 12483338298)) (node (node (lf 86871083442310) (lf 1153024868766679062) (lf 86871083442310) (lf 86871083442310)) (lf 94905178124558541550665770) (lf 8389566565) (lf 102265185058846)) (node (node (lf 50031738724379) (lf 1153024869706203172) (lf 50031738724379) (lf 50031738724379)) (lf 5973286983) (lf 3195149) (lf 13691240524)) (node (lf 10625756950164750401552) (lf 135804250415303) (lf 3342681) (lf 936836688792256524))) (node (node (node (lf 1351813) (lf 792723697592205332) (lf 1351813) (lf 1351813)) (lf 97318323159184) (lf 134155788124324) (lf 1106046)) (node (node (lf 11879587985) (lf 1153022670011826202) (lf 11879587985) (lf 11879587985)) (lf 33539064438813) (lf 8523800679) (lf 98967589650476)) (node (node (lf 15944730714125) (lf 1153024870511509552) (lf 15944730714125) (lf 15944730714125)) (lf 15638077641) (lf 3277079) (lf 16912449632)) (node (lf 88255274378863047984037892) (lf 14564384969) (lf 3187075) (lf 990893079265738764))) (node (node (node (lf 1187975) (lf 936852081955274772) (lf 1187975) (lf 1187975)) (lf 101716973740197) (lf 8389501029) (lf 442396)) (node (node (lf 10182836931263069331460) (lf 7010555469509138186272) (lf 10182836931263069331460) (lf 10182836931263069331460)) (lf 34638576148527) (lf 141303956185273) (lf 15301640238)) (node (node (lf 2214846491) (lf 1153025970560024632) (lf 2214846491) (lf 2214846491)) (lf 5302181903) (lf 3375405) (lf 9298140915524447191126)) (node (lf 11208507526) (lf 1810525) (lf 98964972404764) (lf 855761998686879758))) (node (node (node (lf 1812045835) (lf 6125039690877872898070) (lf 1812045835) (lf 1812045835)) (lf 93696104730988573316399126) (lf 974965) (lf 6443089948)) (node (node (lf 5972893719) (lf 7305766425083811184672) (lf 5972893719) (lf 5972893719)) (lf 11953832472922519257092) (lf 141304224719037) (lf 12080382004)) (node (node (lf 88521357582479) (lf 1153042463503122492) (lf 88521357582479) (lf 88521357582479)) (lf 14832787653) (lf 3522875) (lf 104457765552140)) (node (lf 12416524453) (lf 8523620443) (lf 102263507337262) (lf 1153012773601722382)))) (node (node (node (node (lf 1204359) (lf 855768595756695572) (lf 1204359) (lf 1204359)) (lf 34637904994343) (lf 6510321697) (lf 13691297868)) (node (node (lf 2214731791) (lf 1153025968278323222) (lf 2214731791) (lf 2214731791)) (lf 105016045559987) (lf 16712114405) (lf 10603986974)) (node (node (lf 120407194820755) (lf 7010591501604692099110) (lf 120407194820755) (lf 120407194820755)) (lf 7047028805) (lf 3211535) (lf 16643981390)) (node (lf 10805821584) (lf 135804116066455) (lf 3457381) (lf 792723697592205324))) (node (node (node (lf 319495) (lf 855775192826560532) (lf 319495) (lf 319495)) (lf 12550840499) (lf 1908841) (lf 8926265422)) (node (node (lf 1543675923) (lf 1153025968546758682) (lf 1543675923) (lf 1543675923)) (lf 68723570810925) (lf 16712130775) (lf 11543511084)) (node (node (lf 51129237069837) (lf 1153025970023153712) (lf 51129237069837) (lf 51129237069837)) (lf 1679437) (lf 3244315) (lf 16912449638)) (node (lf 125906229502117) (lf 16711885001) (lf 3416479) (lf 972880879511109644))) (node (node (node (lf 1253509) (lf 140750105313300) (lf 1253509) (lf 1253509)) (lf 846777897163571364) (lf 8389500973) (lf 639004)) (node (node (lf 84023517546404981246148614) (lf 7010591498306157215776) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 69823216705567) (lf 9445854497302812360888) (lf 1032238)) (node (node (lf 4228128799) (lf 1153040264211398712) (lf 4228128799) (lf 4228128799)) (lf 14027432137) (lf 3244337) (lf 119855223930970)) (node (lf 3825541159) (lf 51133398229021) (lf 6442680327) (lf 5903633721598635327502))) (node (node (node (lf 42333143965709) (lf 7969714098252183502870) (lf 42333143965709) (lf 42333143965709)) (lf 66524279119913) (lf 811059) (lf 1135024762163740700)) (node (node (lf 3825475609) (lf 8560145022098342395936) (lf 3825475609) (lf 3825475609)) (lf 15369609413) (lf 139104597278908) (lf 102261024309302)) (node (node (lf 105014032031895) (lf 1153040264614051902) (lf 105014032031895) (lf 105014032031895)) (lf 120960776290500) (lf 3342661) (lf 17180033036)) (node (lf 15637881001) (lf 6510272543) (lf 98964972421172) (lf 7010591488410552565774)))) (node (node (node (node (lf 1335443) (lf 828750296124751892) (lf 1335443) (lf 1335443)) (lf 11142112670088899674150) (lf 827491) (lf 786439)) (node (node (lf 3288473613) (lf 7010483408616565243930) (lf 3288473613) (lf 3288473613)) (lf 855787295844221082) (lf 2072821) (lf 86869874950174)) (node (node (lf 837756402512576650) (lf 1153024869840420902) (lf 837756402512576650) (lf 837756402512576650)) (lf 13490512069) (lf 3178773) (lf 14362083414)) (node (lf 11208532131) (lf 1108004270018969750) (lf 3359083) (lf 846767993437601804))) (node (node (node (lf 1368199) (lf 990888681219162132) (lf 1368199) (lf 1368199)) (lf 12550824083) (lf 16712016101) (lf 125353251881060)) (node (node (lf 12013723795) (lf 1153042461221421082) (lf 12013723795) (lf 12013723795)) (lf 139100906021045) (lf 13872496543862660726840) (lf 442414)) (node (node (lf 33537319477261) (lf 1153040263674527792) (lf 33537319477261) (lf 33537319477261)) (lf 100344827939109294114947084) (lf 3244321) (lf 1135019264605683788)) (node (lf 8412526040113757855876) (lf 6241869851) (lf 3359103) (lf 936853181466918924))) (node (node (node (lf 1384593) (lf 140750642249748) (lf 1384593) (lf 1384593)) (lf 1098981675319574692) (lf 2105553) (lf 15301640220)) (node (node (lf 711652314142883974) (lf 7010609512704666730528) (lf 711652314142883974) (lf 711652314142883974)) (lf 12819316894) (lf 1040507) (lf 8456355886)) (node (node (lf 4228112411) (lf 8560145037491505184828) (lf 4228112411) (lf 4228112411)) (lf 1761491) (lf 3473719) (lf 855761998686830604)) (node (lf 3825606697) (lf 68725987057693) (lf 810742499852582956) (lf 5903651735997144842254))) (node (node (node (lf 81000834017446539126980612) (lf 1153012774138593302) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 136901614280857) (lf 2007219) (lf 8456503324)) (node (node (lf 12416393367) (lf 1153042461624074272) (lf 12416393367) (lf 12416393367)) (lf 98531217821735768226848774) (lf 3416479) (lf 1032246)) (node (node (lf 855771900802187414) (lf 1153042465382170712) (lf 855771900802187414) (lf 855771900802187414)) (lf 134155184308420) (lf 3342663) (lf 828746997589819404)) (node (lf 1417261) (lf 6107619407) (lf 1026919680013271092) (lf 7674701296663068655630))))) (node (node (node (node (node (lf 286731) (lf 828744798566531092) (lf 286731) (lf 286731)) (lf 90673421238059478307651620) (lf 8523571231) (lf 9060483126)) (node (node (lf 81605370723245044590043142) (lf 7010609507207108591638) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (lf 136351858360472) (lf 8389599349) (lf 86866653528094)) (node (node (lf 972878685320454294) (lf 7231916400593078714404) (lf 972878685320454294) (lf 972878685320454294)) (lf 1646665) (lf 3260681) (lf 102263037886522)) (node (lf 10625473221738958618640) (lf 5839052823) (lf 3211609) (lf 828750296124751884))) (node (node (node (lf 172037) (lf 990879885126008852) (lf 172037) (lf 172037)) (lf 1369121227708629008) (lf 128108474179749) (lf 16644087928)) (node (node (lf 10805715087) (lf 1153018271965249562) (lf 10805715087) (lf 10805715087)) (lf 33539064504365) (lf 8523817079) (lf 981871588641816606)) (node (node (lf 18143888236557) (lf 1153025969352065062) (lf 18143888236557) (lf 18143888236557)) (lf 14564270277) (lf 3162391) (lf 14630764634)) (node (lf 55528894308389) (lf 12691900403601495359512) (lf 3252619) (lf 140749299908620))) (node (node (node (lf 598057) (lf 990893079265738772) (lf 598057) (lf 598057)) (lf 93091568025198314593337380) (lf 892971) (lf 376860)) (node (node (lf 83417800140907063963435012) (lf 6936723457217891975200) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 138551150198956) (lf 136905641238745) (lf 14362001454)) (node (node (lf 51131384569877) (lf 7674701319752812838968) (lf 51131384569877) (lf 51131384569877)) (lf 5436465223) (lf 3260711) (lf 138546787385422)) (node (lf 92370185240710) (lf 14765744282) (lf 3539327) (lf 140751984590860))) (node (node (node (lf 7379454317793767374980) (lf 5903651740395191353366) (lf 7379454317793767374980) (lf 7379454317793767374980)) (lf 34638307581975) (lf 15638077617) (lf 112156629106716)) (node (node (lf 1677910037) (lf 8560136014899087638560) (lf 1677910037) (lf 1677910037)) (lf 14161600707) (lf 14020088513050675216444) (lf 102266661453876)) (node (node (lf 88521357615255) (lf 7969930291925018607676) (lf 88521357615255) (lf 88521357615255)) (lf 14698569923) (lf 3391803) (lf 96760244633612)) (node (lf 12416524455) (lf 138553297944780) (lf 98964972404782) (lf 1153009475066789902)))) (node (node (node (node (lf 548899) (lf 720660604922314772) (lf 548899) (lf 548899)) (lf 11812577444) (lf 12913153246644708950046) (lf 102263641718842)) (node (node (lf 86871016292486) (lf 7674701301061115166742) (lf 86871016292486) (lf 86871016292486)) (lf 94905178124558541550665754) (lf 8389566517) (lf 837756397344473118)) (node (node (lf 85231410240267290920763402) (lf 6936768496512700645414) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 7047028807) (lf 3244301) (lf 14362001486)) (node (lf 88521290481808) (lf 119311441649815) (lf 3162463) (lf 990879885126008844))) (node (node (node (lf 1613957) (lf 846766893925957652) (lf 1613957) (lf 1613957)) (lf 3691421747) (lf 57731273252903) (lf 112159112347724)) (node (node (lf 14027071633) (lf 7010609509406131847194) (lf 14027071633) (lf 14027071633)) (lf 68723570860077) (lf 8523800663) (lf 102266124582956)) (node (node (lf 33537051025429) (lf 7674701315354766327856) (lf 33537051025429) (lf 33537051025429)) (lf 15638143177) (lf 3293463) (lf 1032288)) (node (lf 88255274414891845003001860) (lf 16711885015) (lf 3219847) (lf 140749836845068))) (node (node (node (lf 1253511) (lf 972880879511109652) (lf 1253511) (lf 1253511)) (lf 103915996995749) (lf 7315693645) (lf 138546787041308)) (node (node (lf 1237015) (lf 7674638256163890004000) (lf 1237015) (lf 1237015)) (lf 34638576148511) (lf 141303956054201) (lf 835630)) (node (node (lf 34636831121431) (lf 1153030368606601272) (lf 34636831121431) (lf 34636831121431)) (lf 53331750412365) (lf 3457325) (lf 981902374967394390)) (node (lf 1384489) (lf 68725987057755) (lf 98965106622492) (lf 990869989521260558))) (node (node (node (lf 1812062219) (lf 6789122477532624715798) (lf 1812062219) (lf 1812062219)) (lf 1515577) (lf 958515) (lf 8456355868)) (node (node (lf 2214797333) (lf 7674701306558673305632) (lf 2214797333) (lf 2214797333)) (lf 11953940559313576148996) (lf 141304224522429) (lf 138550545711156)) (node (node (lf 105014166282391) (lf 1153049060572987452) (lf 105014166282391) (lf 105014166282391)) (lf 14832836805) (lf 3350935) (lf 114354578161676)) (node (lf 15637749925) (lf 6510305311) (lf 1089582) (lf 6936768483318561112078)))) (node (node (node (node (lf 1204363) (lf 990876586591076372) (lf 1204363) (lf 1204363)) (lf 26941189316623) (lf 6510288977) (lf 1089614)) (node (node (lf 3288473615) (lf 1153042460952985622) (lf 3288473615) (lf 3288473615)) (lf 105016045559963) (lf 2040053) (lf 10604232734)) (node (node (lf 102815008776331) (lf 8117396146029278461990) (lf 102815008776331) (lf 102815008776331)) (lf 5973352521) (lf 3244303) (lf 16912449614)) (node (lf 88521290481808) (lf 1108004270019068102) (lf 3408231) (lf 828752495148040204))) (node (node (node (lf 581639) (lf 990883183660941332) (lf 581639) (lf 581639)) (lf 12148170915) (lf 66527500755045) (lf 9060483150)) (node (node (lf 1812111379) (lf 8117504225823265783834) (lf 1812111379) (lf 1812111379)) (lf 68723570810909) (lf 2039929) (lf 138550008840236)) (node (node (lf 18143888187405) (lf 1153029268558086192) (lf 18143888187405) (lf 18143888187405)) (lf 42336231399437) (lf 3277083) (lf 16644030584)) (node (lf 6641602578041397330052) (lf 16711884953) (lf 3441021) (lf 990895278289027084))) (node (node (node (lf 1384581) (lf 936853181466918932) (lf 1384581) (lf 1384581)) (lf 9002857885867424759972) (lf 7315497005) (lf 14362001436)) (node (node (lf 84023517546408279848181766) (lf 7674674284960909033504) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (lf 69823216672815) (lf 9445854497302812229816) (lf 119852807864366)) (node (node (lf 17044242358287) (lf 7305766440476973973564) (lf 17044242358287) (lf 17044242358287)) (lf 14027432081) (lf 3260721) (lf 1135026961321525338)) (node (lf 7046766631) (lf 68725718605853) (lf 10604306462) (lf 6789077437138304417806))) (node (node (node (lf 42334217805837) (lf 1153009475603660822) (lf 42334217805837) (lf 42334217805837)) (lf 11511025036863824265240) (lf 111830139851395718072385586) (lf 117656200593436)) (node (node (lf 5972959257) (lf 1153025968949411872) (lf 5972959257) (lf 5972959257)) (lf 8412634141899923931268) (lf 1720444884832141374) (lf 639030)) (node (node (lf 105014032031887) (lf 1153042463637340222) (lf 105014032031887) (lf 105014032031887)) (lf 134155184308434) (lf 3162439) (lf 846759197344448524)) (node (lf 3154485291) (lf 8523620431) (lf 12080685108) (lf 1153022669206519822)))) (node (node (node (node (lf 1597587) (lf 846764694902669332) (lf 1597587) (lf 1597587)) (lf 11142112670088899641358) (lf 843875) (lf 1106016)) (node (node (lf 5435957261) (lf 8117288053041151606810) (lf 5435957261) (lf 5435957261)) (lf 104466222637210) (lf 16980549813) (lf 8043744273325080887326)) (node (node (lf 981886983952621714) (lf 7231979452087373643814) (lf 981886983952621714) (lf 981886983952621714)) (lf 14027399367) (lf 3195157) (lf 138552827412566)) (node (lf 12013838499) (lf 1108003719927611542) (lf 3457387) (lf 990883183660941324))) (node (node (node (lf 1630343) (lf 140749299908628) (lf 1630343) (lf 1630343)) (lf 837768498751226002) (lf 15638241481) (lf 10603446300)) (node (node (lf 14161207443) (lf 6936714450018637217824) (lf 14161207443) (lf 14161207443)) (lf 139100906021037) (lf 141303956299961) (lf 117653515976750)) (node (node (lf 51129505521677) (lf 1153042462697816112) (lf 51129505521677) (lf 51129505521677)) (lf 121510062301381) (lf 3277089) (lf 981902372551442510)) (node (lf 56628540203047) (lf 50033349713947) (lf 3383707) (lf 990896377800671244))) (node (node (node (lf 1646737) (lf 990906273405468692) (lf 1646737) (lf 1646737)) (lf 1098981675520925860) (lf 2105521) (lf 835612)) (node (node (lf 7895918115861830975622) (lf 7231970441589584003104) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1564830) (lf 1007675) (lf 119853210615854)) (node (node (lf 34636696838159) (lf 1153025970828460092) (lf 34636696838159) (lf 34636696838159)) (lf 1794259) (lf 3522871) (lf 990869989521211404)) (node (lf 7046832169) (lf 68725718491165) (lf 94566925910060) (lf 8117261024846317568014))) (node (node (node (lf 81000834017453136398098436) (lf 1153018271696814102) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (lf 101716906541208) (lf 2023635) (lf 125352782102556)) (node (node (lf 14563877015) (lf 7010510435711887654948) (lf 14563877015) (lf 14563877015)) (lf 963880284776317062) (lf 3547567) (lf 8456503350)) (node (lf 855771900802187406) (lf 1761367) (lf 3457357) (lf 846761396367736844)) (node (lf 33538393350181) (lf 8523571287) (lf 102263507337270) (lf 7969849201842958352398))))))
set_option maxRecDepth 524288 in
private def p14514 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x261e24d84f0923f02ec48ac0fd01b9240624484370971023e038808e811301c404448ff817604723bfc3e10b5f0d7c1e145ad88a6136a046c0ab011916ae1f284f08b5302bc0c845a7817603722d1c3650785168617282fe8b370b444c644e5827613922c9c1390efd163e01989d08b0707c44e44293859a0a4a063c027018d06b601481ac835f00a40d741ab805206aa176c02b05d90bbe01582ee80fb009403e4079804a01e203dc02500f501fe012807e81ab00cc06a40d38066034a06bc03301ad034601980d08197009c06540838062020a042c0310109021e0188086838700d40e141c1806a0702066c02701990bc601582f08193009c064429189be0a4217dc03705f50bf601b82fc8a8f16842a345418b421502288c5a10a21155e2d085568a33168428c457b8b42160a2b8c5a10af515162d385448a57169c29545218b4e14822afc5710abd112e2d1844a8aeb16ac2d445598b5615622b7c56f0ae916362b7858c8afb15bc2be45738b26166a2a4c5930a91150e2c985428a1716bc2b945098b5a163a024c50b0091140e284804889c7140c024428d89be0a32147c4df051d136e26d84e289d7136c27544e989b613a241ac03b13590df601f837c84bf00fc12f478180762702312c1e3134507260f481c8839b00f40e64301807e0c0217fc03f05fd0c1601f8304839700f40e541b9805a06e2045c0390115023e01c808e81bf00ec06f40e180760382072c03b01c9038e01d80e2811b00e404640898072022206ec03b01b906de01681b6837b00b40de41bb805a06ea17bc02f05ed186e26d89868c2f080c0ff879a86070c0c1738484840f11440d482068abb15742dbc03f073116d64018217124d166645381270f4d165e25a839b08f6135a2b3c4b5092e0ebc26b455d896a0e641cd82e7060115463df8859026e23ca2a7c1030331139609281370f0112ce24b849986be1212218c78b10420514479441f883e12cc2184473891a07ec219c2d3084510c60df84308847136c239422f891a113410fc4db09c907162d1854e8097243442a82451289004e314802f0852012c009802d00ae087c315822f0c4217bc30685f7083a07ec16981c50c020b6c25882330c4a06fc48f88ff084610c42cb85990b6a168c2b3855d09ee09a4152826f04a908be31584db005e10a431085ef0bee1074226848d045e180415282bb09620b5c2f185d30c4a07dc30d81bf09d616e42d185510b320884219834d0c2d08be01684991315087e314802f085218ac117821f0ab701540298198845f0154120805704fe012c00981c5005a0b6c2f7860d0c02189416981bf045d087e02a824100ae09fc0258013038a00b431085ef0c02189416b81bf043e08be48a8835048a23fa10fc6010bde18940df822f089a012c02b8013038a123c01682df043e178c0d48900844714cc087421f85ae12c426d802d041e084c11182a5052e174c30d84eb0b7216dc2d185ab0aa2156c10f826d0102033c0bd461b87ba186a273c4db09cd26d64158793025a2282239c4e5136a11ca44dc77f0f1204b444d477f824a04dc3bf49e1868a18524efc4df03f60b341464429892a10f4214468d875e0e5a2cac5a30b29162634682d90de514162d3850500910eae2d385890755277607e806693b71614293c5ad0a4d272608089c88e8f1d1c29549d98b0e147e2d7851e93af14f40c649d1816a034a1fec3fd07d21d061f583ed0e810ff64e8874907fa1d424eac74f07e21d1239fc3f307ee1cfa4e9c72313a30ffc38e49ad81fe0372286c9ad0a1916962d5855a88ef16ac2d28476939f169c2c445138b5a144a3a3c5a70a791c7e38f83f308121d1a4e6c5af0a19272e08189c9815a019a4e3c0af00cd27160578198936f0cfc1f345078092141c2c545818b12169c2c0497f8156019a090c3af0735047e0908017023d0df61b282e705fd0dd61ba847b06f916f61af897e8adb15c42b645658b46166227bc4df05a226da239c5bd0aca115e26e84f708e60a3219ec3db08ae01dc19e49c38652019a1e4c35f07c20f22299c5ad0a6516ce29f859f8a0e01222b0c5a70ac1158e2c985628897167c22544fd89fa16ca4e0c0bb01c926fe1b0836300450e7608d828287330e7423f8398937b137425882d709ed167626e84ad09ed1406280859d089516fe22585b10b7e16722bfc5a30afd26ee26e84f6937323dc42d81370f81154e4da85bc89ff13fc2a9421d83f608724dbc23305190a4e0fd8233052526d62df85b08a0f1684283425f85ca0c020e3c03d038d095612a847d04bd26ce0568198936300f40f281c4935f147c4d6c5af0a7526ae1b283c49353026c0c349a7846a0a6a4d2c48109060e5a0e4c3230391268e0ce81b89343129412c499f91da0c3c47a41c9807a07224cec03d03ce019a4cdc1dd04ed07260e480210605266601f832300cd26560f18994932f04040cb4995807a06740e445778b5a15da4c9c32d00cd264608a81190045263e2df8564931b137411984b10526261427b433d869e0cc419e4195832a0f2a248c1b5041d109620e849108a210924c5c23504b9262629585a70a2d261e2478455056a13924c2c5c1130716d42b3442583521092141c36507950a06141806105010a461198290930316fc2de4369893a13d20cac36706d2008a0c9c19300b606524bfc3e30785) (q (ReplayFast.packedGroup 6 0x162416882d50d09287638082d10df5285e0738a15816a0342508c02d0425069603181a493eb097414049f38a5a034a4f7c05d00b60a224ebc0fb02de063a4e1c0d313b60e924cfc0930b3d143628681888b9f09cc37d457381d2034a281c5730a0517362e685cf00cd0a3e2e08983051d26660fa827e921f01740cc48f5894627ba283c5070749168607f85a087270e4c1ca8484836f06740db45ab893a16aa479c21b121d23b625f84c5090923ae0578340919b0d5c1a148c18236155c08d82a28aaf120c1e54555815a153a2a5c5190a6d150615e89f28a4b0d744fa40e381fa038a28dc05b01b90e5e1b283968a2314144eb44f587ca0da2263c3e306d113062b685c7137506f60f781bc893f0ca417b447583f20a3217ac2f50851119e1ae83b888c711fc26c438d82360f2205fc0bd017e131c260848486e703841b5c0bf017a12121b1c2fb060715f428d42f1816a032a127c42f03860bf42be854a834f04dc0644047939a142c03e82f103fa10840de4043816e0494064400d8a16147c02380430192033400681a705dd002e068800b038108960808198835f040c0cf81a580be06620cfc103077101fe05d883480f3127c27a404586d60dcc242404180f2233402080b111de0c4423a88ea808301e4466804111d60c5418888f508ce23ba020c079119a2844017804111de0c2c18c88ed11ea07cc4cc404180f22334233899f033e0cd403c88cd060e00bc508803f00ce07ac46081f111aa1e2c03f8045008220842188245019a148c288807b00d201ac04587e4833f01e44668307005e284401f806703d623040f288c9033607c446a82e500fe0bdc2108821086206ba03fca1706de23c203cc78b00fe23040168a11060e01e400e8015016606940f78067033e1f9405588ef062223ac21388f303fa06e20cfc3070166007c50b88f1033e23b418488eb06de109c50a82f6833f0d8c4108a1711e20c1c112838d033e10c40968371143903060608484844b007c17f41a580f2208450b88f111ea267c18c831511de23ac1b78431034a005c0ddc0ab011501e6183807911ea267c18a825f11d506ae05a80c8834b1f94501819f942e23c4022837f071e21cc05a8161019227f42c7407980fe230450b88f1060e07bc03c84c70942111203cc07f118207bc4108a1711e201140208047060e01e4476830911d60dbc1b5842708620694242819f037606e412081fd019a148c2ab8226834b13042224079942e23c4508830700f213041c683b880f301fc46081ef142200b44cc8a1711e20c1c0d2824100f223ac18888ef01561f940d5824f090a089410b81c71191093e01f848307120c0a112c241104201fc4608045049e23740a18225019a14842aa4079807e07bc410802d142e23c4022804106de0dac21382e508621214066819f0a4606e4011851103fa01a403c41a580fe23040f78a1711e20694475836b084e1214175c19f03750a161c78304835701fc4608a1711e20c1c010819f090a0e2417f407f9042285c478807f086206ac1b788ea8357288c0d2c31108c623ba03fca23034a080450881ab050a01fc476830911d6270c01d803910e61f9405a806b14410a160228041000e002c50f407f834a288c508803f040206ac4e188eb142e23c4022807f0a460a1203fc041008e14442a0807f05d606b20d5c045008e07a40fa88c911aa066c12280cd0a4a06aa511c201142e23c40228041008e0c1c47a899f062a23ac172836f104210c4511850f00f201fc0028007066a032417b8523084215040d64a23942e23c418a88eb06de10c44108a11008a148406480b3016a21cc2d0c38f01c1069610081a511ea267c18c831511de23ac05587e500d6285c47883071442208405a8873071e16820d2ca2311d60c2447681a5142e23c41838a25144f12842164a2580ba11141d7830494470804511800500d61f9405588ef11e7285c478804500820dbc410843111e6032419d85230a2201fa511c05d0402285c4788a11008a01041b78821086201e42878521050b0334120824511aa13441424a21942e23c4022804106de20842188a1f80f227ec0644a1d890a030444e4a1b816e04b406441af848a06ba508ca1111e2285e18b88ef0636285a0d7c045008e06bc06685258a86149250cc06b010a01ec4e68514942b20840228041066a1e2c218806b019227ec03d4a11876228444778a1511d60c5450bc46311e928561d88a1111de0c1c2d08463133d284e02d835894230c1c185831111da1684475446388c623da112c041008e080c1124a0f81720444069852b0a6911d6183830b04be23b222bc4df08e2112c2b585c508ad11c62388475141b26ec4c2c9850519199e1e983d70ccd282e0568996938700bc4e1496792ce106c4714a09894a26fc1bc4a0780de0212502c05d00b60a1a501c31d0b41280615b864289d30ae422a84e893ff03ec07149fd8a3e14a24fdc5110a4527e62cf858b074d27de22984e881bf02ec06f49f5894a12124f9c49f09e5158614c848484f315542b0827893e308d415049ef836a10aa2d9c5b3030d27b6172837893d708cc14749e981fe038a4f3c1e70395279602e80610321278e1ae837693a3040414349c982160a3a4e0c23504b126b607d80dc934706d4216498d846a121226dc44d091a136a2b7c553043d0bb6176856f0091) (ReplayFast.packedGroup 6 0xcce38c829387d61c9a0cdc10b0cca137c15282a909ea131c378870d0e4e066c0868733083a113c36a81fb052615ac199871886d304dc530435b94ee02a40c042c384e61bc2153c32b06b10a360f78254850f015c0168055050e0952135c23313bd092638883ed0e25042e168810b095626ea0cdc49d09e606d447a84650419042e085819b0cb604340d6c59b0d95066e1f6810b8216066c1b483e30e460fdc388419b83360b0c2a182b10c86066c16182ab0562121c2e18575021612ac32481ad0cba107422682490cb20efc323424985860ac426f82330956170c0858575055619240d6865d0b8213f426d83cd090e107423b835b078506b624388f514ba06b20cdc71f06ba066c25285c11306198c14686b70b8615d42d2810b05a212ac25b8233054e122439881b511ea06b421a826f097a09ac4fa83a1019e0922153c19b0b82260c331828d0d6e170c2e2856502160a9c13781ad0e621cd420f86d2854f15d425584b9086a23d439884a90e69066e2e08983054e170c2ba85a505a212ac11986ef0cc609cc2458a5504d609a40eb819a85ef0b9417b424989020e6a123c0ed1385066e2e18575097617044c18559055211d41478247089209240cd83810a5e163a1dfc23309be29fc2cd85c50b8611dc1df844a8a870abc161444b89be07ec22541ad836a0952085c54307ee0a94161810b0e2d066e0cd81ac8a87042c15282c30e5911c612f8378858712ac2438a8282171524152810b058212ac1688643137617044c189eb021204340e186b28217042c24584ab0d75070e1f18a2e82170a941688233095611c42ba85a50ab20a3c25b828b08920d6c24e8543048209cc52a8249048e042c14084bb04d609a40eb80b501ce066c1d183a106ee0f3434d82c305ba07f40a581c301a5150e2a48a810d62150c16083ed0d651ac61528549150212ac16883e30d760b041f986b1137626ac2e046bb854a08cc14786ba9503152437682c10d6915261528a7c8a870fb437541c38a5e06b62a48543038612a40d6410b854a12ac1688233089211c42ba85a50ab209cc52a8249097609ac05a80e706360e041d289d90b0a149c08580d29357260c54089aa950708cc16884468c9704cc3c942a785a20a34153864a950304244f54447888e15ba072c0bd01c929fe16b89ba851b0ab41464a7d83f21302506c01d02390a3e16981fb1419042e08582d5051e26ea53dc1530ff10cce199844a8e8f1d1c06b4433855e07e422a84328d430ffc3504a79823626aa3a4c98901091d0e016825c8817102c3a5469b929a13bc4a5444989ba112423b84718b8626ea224c44908e1101634d8405081a101c3a144058eaa10143a44a77830205f4038808a94eb1fec0a988e88d371aa435284030d3529ce47e8865026e1f22538c7fb02c22232537c1430ef529b6502822494d7040c0cb442d805e00b421640c38636030a14fc2a3053e08d4164446388f6118a534c3190a09299e096878e8a8f11f424084d8838307042a3852c8a1b01b404d81270a1929961b2848494c705ac0c74437846e10da00dc01b003e0472472c15311a92146030805b04591ede42887b7026e2392530c143028a2392455c8ab10de05843f048ab82a2054c3eb48a5846a0aec15048478576269a41ec55705411e9641e88a5025a1e923b9c139027a1dca2a8c139027a1da2218c551086204ec09f876c8f5b211c455812d0f59297e2ab82a294bb10d413784b894b7046c15040e381c6096252bc367078510de0d981a2883f10dc20f49c980ee0acc3cc456f8ade26ea23ac23105522722153c231054e11d252ac273095612e24d7c0ef135d000601b8000849f0c3c12744c189621302520c31b14ad0a36119828c945703c452a49c78076271a063c0f1018d28a604c8a2880fb026403e41a781de069a50cc0931431280607682f08ccf0f3c3334901856a2802254c4a91201268e0f78a408c4b0c8c1804329865228aa2c7c0e70b1d0a4e26f82928947128c4d1425f863a097a27bc02d0c49130616884c109ed0a360fc82d10519294611c8a50908304dc4204447888e2832520c329148129660b98088892b00cc0768504885712542154a5783c203e42824a55848a03321cfc4b5073d294e057854e932707cc4c94a51846e008a527c0ab06b1271e07d89c6949b144c2938085000a0342518c0a70111166e0fd859a942b02d450a43a986220b8c1a38a308357039c0d540c38b3e162c1d440c181860302487c061121d292e20983bd081d292601583110b3d1436286807a948f0c840334a2980de28a2522c59f0a7e0622504c34d140d005612082768023005c00a8011003a2822521c241019529062138444820b04141434a3f80da01ea51ec1f500cd28ee0818a1f814e065a50ac0e7143e285251cc09306720d2c50c40df82ce037a51bc06b0126021251ac53b031928ce05d80e094630e1c17d4a2f86be0f12129c253049a1212516c4b505fd15ce0a88572808703bc0214a2b884e0bda0f1c21b010506de0f181b694530d240424a2582ae281a511c177011101f6035833900f901e61608078818f02dc12280c693b303cc06489d9074928861ae83af092e0de250fc9fd019100062b8859f00020bea4d7c189135e03224c9c0b113251a1601583130b3d164e2c9876102521daa2c4c5890e0a1bf416786968b13))) (q (ReplayFast.packedGroup 6 0x129412e40e3894a038a127c1d7049d0d96009832f03e6272a1a2c16101ce02d41c3827713e506a620b81a8867b0cf447b81650fcd0cf60aa815310050b0616082b9056e1ab219bc3810b590a3e1ae83af051d0cc6085860e863b00fc01d8365073d0bbe05d851b01110bb616382c90532096e252825a832f27bc0cb42d38afe10141f586a68527004c14942c19202192213bc5190ae2021400482fa848b03c41228276857f0b8c18482ee857b054c0c442b5804a024c27142a586ba12d4346428f892e0dda144c09b0b010a1e10c8217124908f63f887eb042a2002104c2090eb20f6c340420987b20f7c33e4207896a125c245420590aa04dc3dd42038d521a24168869083ff05d448f41f781da034a0e2c43d085506a6079838502c20e944ed858e80ef004c01d89dc80af04b4063405584c6285a029c02b06720c44176402f925a1e9c10289088027004c315402d825a229a009c0130c5200bc0e28055005a015c02982a503fe080c03b80590eca17dc14482430f2d014e18e8621038a07dc27c82070bee06a4104802d0f3220bc02a80530ba6066409b88be841313bc2768374840f07dc27c84a500ee13bc1ba41f7838a07dc11e85f683ef0c7431081c50352174c2ad8498805f071401782a504120c7403b805903ee07f402a802d00ae12f431082890352240c121882c83ef00bc152820900ee17da017c0130c520a1c2f781c503ee137418e81fd005a00bc25e85f70c4211440d48207120a24243ca890709de0cdc4f04287838a082411ec077057a183453e8600838b071450885e280b3124c02c41c5802607143144209802618a20e2c1c50bc6082415f82a50c1a17dc2f78231051e129c31342098bc60afc30681c5054a17bc0fd82d3047a0c741f2820908ae12bc14782310bf20cc42fd42098bde0824118828f095a1724227862e841317e422785fc838b0a942f782c1057a17840fd84c10bbd01de252828700b313e427940138c660cf4009834500b2179c2ed85f30352176c2f384e1005a172c16489c880b3004c19e80590bca1774233822f0b6226044de85de80b30cf402c86350c3616c44c089bd0c11016602a805300ae016415a81f7068a137402a805300ae016411784490b7216540e28077066e10942e641c5845e16c44c089bd0b7207141a281f708a608240d485f4867b004c319842d08660cf42ed443380260d14319842d08a610cc2f284650c2510ce0098633085a178c246843308e60ae42e84473891a10cc11785b1130226f42ff442d894a00b44c582a50c4217bc11785b1130226f43004013805a10b425280130576262a009c42d0026183401784a3068a114c31084730bdd004e25284e1005a00bc152874304aa0a1c2418013099e0de2216c42d054a2842216c5e9085a0d14229856f095f129c25784b10c0a182c0178a208bd312342478634885b17bc16b8600868b18541a2842c867b17cc2f685e9091a0cf2211c2af08450d1601783448c6b18cc2fe45c9805e10a431e433d89620cf2233c2b70b910dd602a802f00b20dd4233837a8c6700b40178a268a9b05643ea4501904e299c44f449b8ed6207c0938812883b03d44224207883a14042a68206885b10b431d83f70c6508f627c823c885b0fb42018634863b126c21642f7863a0bda34dc0250062267a333c54f06f1197617182fa8383070406845eb8136010c4fd85808b8b0c3c2cf45c3819a147c51a45bf9312285a2d2c0a9144516060938a3e86a30c5c1a885810749166e05c82468aff0fdc202419181f602bc0c8404f809e06622bac3d10a9115ae39f89d281bf03ec06f419182ce06422b4c54b0221159613385ea87ab199c2b283d107aa1cf22b2c6670cc515661ed83dd0e7515263a5867107ba1d322a2c16d143d150e0b581928a0704045314495892a145a27ac0ad13ad13c616886c489d70a5c16244e78a72061a26fc06300ca09fa26cc101136504360868736883f1c1420f873889a71c1416686fc897b015c029822c89770fa4393434587c20d1225cc09b01de04dc0c344a9895220ac09f8774895304ec25444ab865625fa254c1450f25126601688310f3604dc46142b5856a0ae42e6448b875e134a244ca5713220f1a142c321050911de252849888eb105c477433b86760d2c50c446f81da283a236c03f148d119615781f905a6108a226c455057213aa225c1370f61112620e844d0b7e08ba1c0c3810b61108e211844908de2612224c9bb08da108a12cc4a504ba09640f689d088770ff44ea4435883625c220fc2b10cc90f0e0b48a30821b043437e43bf87f21d121d1c2d305ae1bca1c0c98113790cf61578a82866712c4541422384461472196c50308750b0e03888fe854712d426c4293865a28f2090c35d0241048e00c801d0245002e295854500150a460358082847b124c27841c3847a0a8a0cdc2df134d043603c87050e321cbc1f887210e321cbc08687190e5e0fe434b410d873a0a4a03cc10b0e5e042c33280790e720ac424383dd09ce16c44c7838080f3042c33280790d721cbc086856b0afe066c386833d0e31066e397871907d61dfc393410d821601e435c81f90cca0ab41488109021a070c393407982161cbc03c83e3066501e60cd85690aea042c397849d095601e416186f1091612ec1d083a306ee0d74390419b8336042c1c0c26b0da9) (q (ReplayFast.packedGroup 6 0xfdc1f9870e8c0316bc1fe45ff83be167a2fec8fd083225f22fdc72d0d6a0ae432d44118822105447d42a781560a9a03cc6fb00f21c020d8c237036117e642c88b3025a1efa2fbc7d1042e20e21a1c45d0685178e3ed821710f908ae37b82730dd108a6114822b00cd177613d80668ba3006450645838b0621222dac5ed0db113862da821504321fb2016c02d107d134e0fa81048017002c26984e08b0704dc3d744f18ba220fa0adc41b031103a6074815b02a2160a25cc4010897149c29c84b8883b1a1c1fb868a880b178c2ee42d385a61014225869c857b025415e423b822608ea1a2c0ef083903a6084834481af03a406b42b580620ad2122c1db04890bc607382f081ab039c06a42ef81de13c204fc17305dd014e04f8052877f101422583be8beb1cbc38984030e4517ce20a865a8bdf24d443f8263125112b61c88180849312b412445ed8bda0fdc1f686d68bdb1b841f586dc8bd70c3c2d9448d891a17ac33783ed0cd517ae1f583f70cf5124e332865507ee196a124c2490e31123633e866d080619e2003c06f000d0fd6131826110f50a1e143867d092619da143c3f509261232095c287025617ac3bd8145101d17ae09a81310ec517a63e7875f025a1f7a044c0ab0111179e1f385e586be0f2a2f1c15302a21f6a0a3c59911a105060a381411055051e09d81468bc3026405287f28bbf026c03d44a9895229ca2eec87702c21f9a2dcc09d013e24ea102c20511d112664da84990b7220622edc177011d0f6e09e81390ee9049e1ed8127024a1da22e9c8bd10ca04b43e442ad855a0ac435b4141828221520a3c14711d1174609b87a68477045c11d80228b8b171447744e5824a04e4458413f81ce03c4442412b89ca0a1c095813f0ec1173626e83428b9704b409787ba8b7304dc3c1450184ce09944a644a3912a21f4130888487a70da41e942878946140211ec287047a16e4499429f853e0b1a2e4c85f0f8604b445b45c58f7a04dc42b456f8b8a15bc3b3813d1075171646587850286206a002c0eb000915be09b81390f4106864ca81a104b50f561ea856e837306e44d0448b8916084a0dcc1b904a9170e14b82c68b73086c488400584ca0012251c4e5102e049c3b8449b9046050c3c641338946126c0998a6f101d0f6e3be813710210f563b987b9026e214a15bc139027a1dba143c28704790aa615482b70e050f4e1ea865886d30f6c1ee83d28293170c2dc83690ec6052441345c38b8604f409c81410ee1170e3db813b027e1daa1b4c14706d21e3a2dcc78906d2207a2b7c8e71052050c3c8454d8a9a15ba2d6ca330301084e10980228b3703fc51940a18142166a2b7c56f100a03ac40e4559806a00cc43640a1814215622cdc559014a02743c6459584c6099c48b459384c6099c462458382a61f4a2b8c0330ae11606130886c8a9b03bc2a6418781d21d1c0c3457f885e1b922b8c037006a21e201ec03d03ca019a20ec473083915be07880ef01ce21ba054c039015115ae01e80668ab707ac0f882548ab3156404d80a30f4515663c2809f119d06c60d8825a8a9b03d407488068a3710bc36d450f81de170a27cc1eb03e2096a1e9c70b07a61c8a1bdc0ef09f10bfe0d0899504b9067601e819c81ab02d406a42e794060bfc173837a833b1124011819d04b913e607980e710e9139e042851309cd13c607480f7101513be01b85c489db098435e44e180161b5226ec36f068113061dc837f097b163c4fe81aa895f0c841c783ef81fe0ee21dfc3ef077d12b61f583f70e4d0c0e1a48a2906060e7a1a7c09f09c61414289850f146e0d3c03d44ab83c229a2251c49b027a164a099c12f02661d8a24dc89b0935001610b80048933049c0928774868b05340adc34502b615321a2c7dd02c2219a100c30b068e0d12017c02f0c2e0802016c02d0f4d124e1f48658891b0fb4338448b85e6008a211c6530c9a0b443324293820202bc14941f983f2108a009c0390025122618b859a88e703cc07b80f91039109e19a85ea881706744d84401816a15ca0d0c1a1038d0fd633983ff0cf102a6054806687470fd41d186a90ea210043aa41bd884e06f2203ca2105ee0a921d1c3a308161a921d1c4070d41074e0e9878b11ba050c41041d3874604e40e942cf85ae191a101c20305aa0b3a090c4b502410b3e16786fe87eb11cc1fd83f507de1d3a239c4730d4e0fa4351447387e60fb434f42cf859e1c1a236c41b083225e221dca1d0e0e1bfc16686e287fb0ff421d444b8afe0fb41fd8698887715ac21d87548667123c15583328747112c42541b9846e06e213fc05b04fd074e410813d0ed907060a1878682af07bc0fa825a829f0ebc395400b874613c435e40078172055c088400583a6002c28b8083000a001c0e040d7829e098c06b425783d6095a233c31f149d109606b8989146d084e21282e8836b0aec0da821287b70f541ed875288cb03b4079880c8027004c2554457802611b2229c013091111460098990889f004c4e3444980262942219c013132510b600989ca8857004c2c14425802626fa0cac013032909e6009899c8047004c01140678026019a113c0eb04f2089a100c7bb040224321f2c0d903010f7e07580d083530c5c0d441978202065a1edc3d10ab10e7e184865c8523024c1484381894a27021bac4a51319095e252825684bb) (ReplayFast.packedGroup 6 0x47218fc14b039e24a402e806500c209e4489803503da2424014890f11a21e9c04d85b311a203bc41f430781ee0c6c20c8a4485c720fc183832b064a0c7c49e8937127203cc171834d07060bec2bc851f0192032c2dfc241036d0cee2a287f301f6064c0cc883f02ce229c0a58091015e1e9c016893b06960cec51c8a07127e24dc28b836f0a4224f40798a1a8a8b03ec2a24569823a2342277c56901090eae29e8275075511be0f084ee877f02dc4ec434f8176059c4d641f383e62502121c3bd026a01b423741858a76147c0d5413b8556194a08ec11d0be624fa08ec185027501c6038815110fd01c60a58153029a05543f988a7126a13c405d891500e220fc494811d052e0e0449682430c910cbe2f0867283e707cc0fa892901ea07bc4848185079a04ec41f8a2b0a3e14ec3d3809b082a0632169c3bf05a5099e20d841912a1078e0db8648806301ac018809b004a0d3c522415f82be099c2df81e2851b0cbc03381f50519189e1b5883488c7118c2c745b7807616da307c4b514c917b60b588a488ab12d424b835d0909087e22a821e8b5702641a48276894723dc0a8889488ff128c23f458380e206ea2b3c62f0c4d102632a84090cad158625a84a509ae092c53244e589ca074a2a5c4b50c510b3e167864c8a03058c43742b185621b22272c1630cdd050e0a181d2892b0c6c24a419d833a10da23fc47f0c1e054443441e983d206820a1c15502ca050c3f144a382aa183a072c3c10ac1038e07280e288ff05342a5434f80620d3a23bc23508ed07e622a81f888f30fcc1fb863082871f2c0a1875a87bf1f1c1ef886288c727f417842458946098c12244458f8a18d445c440391aa0994464439d924e140444a4273888a11aa09ec13d09c9085623c847e840f085432c41b785ae118c0db82730242081c06c899884e70a040dbc46305ae159c23182d7073a100c0b48167036e0dfc0a585ab0b7a18ec1398849110a1fdc3d789530b1e0d2c03580990e91100e23181b70b7a18f21cec1b708c60b5c2b385bd04e60e72015c02700562172122c267123104f609e864b114104f6094813d0f0506de16b84630ace06dc16b8463048a03644d9822b0739091616b84630ace0b5c0db84030aaa06941cc82450601100e231839d0bda0b1424c811b04e50e762c188da836f0b5c0db84630acd06de23181b7058a18ac1ce816b02d2046c1398929129a100c3fb439d836e0b1416b839d08c618f613986428c5706dc16285b5023609222dac463093106de16b846306fe052c2f685b502ce05ac0b48211055e06dc4af45b58b6a118c31e45ed88c60f6a2e7c84d0f6604dc47043db840a0e6e1ed8793028620aa122c35d073627b41cc41b7928a1fec44687bb10aa024c03582630b1e14bc29685630a3209140f1890d036e24722d1c975082e25ca2a8c551127504ee41f88d1027624fa2cac8910ffe252449180051261138627089351226086c3f9455192721fcc49b8303114d100e10c8402845704342a883f70455118e23182d70b4609221fac59507ea220a2dac211055d100e2da85ed0dbe100c37145598736278a231c24907c6118c16b45518e56173c376447b86720d420e0c62b0aa20704469446384be13ea10ac2150ab1085e48d892b042e1fe21bdc46312cd0bbe3ce8833026e231a14dc2ef06f508ee11d829a873711e423d839a8ce70d2c503460d801617e22fac7ad0bea04d409887688beb1df40a2881088e724cc400894b11260014492427384e608ac201810c86f70dec30680ed10090d161a284730be919c60138029105d19be33788708beb236407880f5104911f623e88e2849309242fa45818b02207c07988e28b0303dc077884e8937160443742b7856e126a0e0c1c1103919be40481370eed156610c87e889e7079c0e34483801613ca23ec84f026e1ed2115c22b0e2911c64d2847d090611c2231c419082e238212fca2104be0a92191c3990aba0e6c191846280a7237c47087890ab2014a32ec2f113fa285a1bbc35f06ed196647987ee8c872124456812d0f5d18f631e88b084ff017413f463d8b96215231dc6091389013e026804e8c6b04b4430463390a226ca1efc12d11750b5e1ef82c085630b5c37c42a985521b9c15886ee8c5f0e0c1c3888a87a30f741e887568c571ea442088d284e71bac37c82730e49155e08d855714b518a6252862888ff11fc1bc46298566135a07ec0fd06e5189e4b183851111186e4b583851119049e093861a8c430b1416382370366096a30dc81d0f0e04b444c461785b629da30ac2db0301177608d83fc828305042ee896c89cb23a4272885482ff16b40bf4613899e1344529855508d5137626e88cc89ab0f4c49f4005812e0012240c4a51342120426a44f3915e212c09687b0893b1274279443b8876257a307c54b113a058c433460d85de0dec4124605804e00943b545fd83ba077c4a1446d8c0a11b42fe460588da23ea21fc441087e019a2fec41711f1152e0ac815d10e5001e003854b14490f7e302872107e21c6216cc26307bd080e10187070d220b6437a45dd828223f409c886489cf025427344bb87e612ea208c4110bf90b0638e872f08121c4a159c27d0bb90abe16086630d6e0acc37742ad855e0ab435782b90e050abe3298643055e198a305c27d04f60d561ab835500cd18260318a128c0b)))) (q (q (ReplayFast.packedGroup 6 0xa400780db0b51003e014832b089e0d3c458806d071e0dfc07d80dd02da05bc3fd895f03d621543fd806f029602bc1958965002a001c10c80970106003c28b830f0a4225bc0a7803903de25140db80c7121900564b281f101d2156c01e8081128a25bc48e804b04c215fa007c0270ff601bc0e78037010a005428b800f0a0a03c44a281f503e2079c4b78207049e2472014c34f116201b41c7896506fe25a418583470052052c0b687fb060616ac4b0859114960dbc4b6402980da0e3c4b28969068e0c2c1a7803707220dfc41a8029017a129442a8027016613d400380a5008a25841cf857d03ca065c4a281bd0091079601380bf099217f44a2804981e20122059c96512d20d1c458895f053a0574101841d0d3a0b44347406d81f603844f480df11621eec03688550b9602cc0a5816d0ff6024c0f241eb869a0a144b241e58cb6195c1f883e909dd062e088818b0cb5076e1a788b0837b25140ed81bc831b23a401380f70a22251447480f7031a0eac28741bd921a25140ea81dd123a102c49641ad861a0c4c4b282e512c106ae32881f90c8102060f58080816302545044077864a02c403b415b8146056a0d4c1e5010104e60748211037900561a68014825f05843fa4129825e04a409c8814818b03140114195919a06620c5c3e90cad04be44e812f1041061e380872f035a1bea0c2c26711b2105c46b41778572087a01cc0390519057e01c854a829f00e41494147807208ea09dc0390c15047601c82b2821700e41aa40f9807208a207ac039042503ae01c848a81d300e41b240d78072114a069c03908a102ee01c8448812300e42194081807210b203dc039085501c601c8194804700e4011404f809e164c201404f893621ca01fc419086900ee25983e68073013c31680390c3e0fb430c403980e218b401c807b063a00ec1fb85d90c72180c08d8330807700fc01d83990d2a053c303811b0216184203dc479058101c631683fb081a18da033c1510fc900e601c803b00ce03a42eb4067807600e40bd4057894e111a028c6bf07d21b02026c2a90cc60aa409d82a90c9100d646d814d115900b61d785608053189c1c889e8800f00a44688007032500a62788071000e18fa00ac363140d001e00384928027130c0824007806a0cec43f8015029600a449e8103000e1fcc01c80a70026115c033893b12720c9c1c38937075215f42988056800f01444538029127a040c19d887f002a01341bf83871272115c04882c107d20fc40168006809b02040288029127a052c026832b064e0c842a8404d867621fc02888a7005224f40818015029601340338a53012224ec1a58a070a2e14ac02bc58f107d0136028833b10fe229c05c814b007e013449c834d00f614b402b8225125101ee28c8a370f4d014641f81690fe6014449d834b0bc205ac49a8029127a040c19d887f002a052c07380b5040224e422b87a7146e145c290852b05b224a4521827e80a305ac49a81690fe600a449e8103067621fc00a80af065615ac033891304361592014c33b10fe052c1c28051114e05a40b587f30052040441f858f035214a449d89cd0f4e20fc49a887f002a01ac049815f1226182419a807b034206da014c0510052229a028c33b10fe0e140a5833b10fe02e40fb85290a3e042401681ab107d00c61c28417091100a60b5893502d21fcc19d887f070a0e8400a883f016a06a449d80af05c6019c2b585b71226086c2f8401580ba01840cc8031114e0144468811d005220fc013893d01f200540e7814b0832187405d81730fe602540c5853d0a7e14145208685062e250449b893b05ca0cfc220849e8177014449e88d1083202ec014826f0bde1bea05dc83f0052014449e80f90062229c0a5816b02ea05dc468887f0fe60e1420c80950802149c29c84f103110146030805d03320142032c37f036e0904231405191a2014443f8029107e03d40a587a709e206144d440518062229c00a80bb0b4100c60188335021200a40a587a7121e23440a380f50512273429d89a880630054014805d00ca052c02887f3121e0d6446880f50212073c49d80d311a21e9c0a3803081a70c4418b8937127a280c17b838906de261c1e284d480a3018402e805103322342028c01508ce24ec014806100ba01440a5841b0212166407a84670f4e16e4012893b0a1a06242ea83390a7a12ac49b8941087e0bda00ac015121e234202bc33b10fe03ac0a5838701a500560e780291272005445387a70b32061c04d8025006e07cc4a081ef1212035c04d802501ea167c2918057107d07ce01480f5006e073c0a585ea830f24fc3d3809b004a00542cc802901ea24e401b81cf029616cc18781f2802b24e4014826f056a21fc07580150ad221fc0a5816902d61e9c3f985ef069a0e1c2124015856a24e43d3801511a209e406bc30d061224f41b78936802b1e9c04d887f02960e1c00a81770fe60d3451b85170a56100441f4015805221fc075826f039e052c49a85ef01ae061c29781b70ac6005215ac9390052052c19d817311a21fcc07a834d0f4e01ac27884e684f300a419d887f01d609bc0e7814b02d205ac3f985ef01260ad41a68a4c8053243c014803589e22342014c929121e23443d3809b03da2424014805d00ca018413c8913006a07d44a081cf02960c1c49e831f062a24dc48788d106de) (q (ReplayFast.packedGroup 6 0x360958545001e029c096854f088a1de40068015832604aa007c12b014e205c007818f02da21ac006854f0889003e40b812b01f6040c4358445032600360a581b704820e14231400984fe063a000c001001200544744009800200243fd80930f750026004801e800300244b5800d0002105c4b44001804e1fec006800912d600044468855016a039c30d8a71083207dc474852d0a6202bc2c684bd08c61eec00783a704821a6c13a81b7132e2512013c00912d6003420c88e9003f000430d8855000222341e188b10b96056425e400d8012000430d800d001225ac000888d10aa02d4007801f048e0814000888d14e205640b180a71162140c4af401f801e00244b58001111a215407380270066141c4a2800912d60004446885501ce0e942c285870a4e147c06a82711401003e004800f12d50036006800912d600044468855016a2764007c31b061a06b44b7862512c9003600480010c350026000888d10aa02d4073802b116200242e580c8801300344b48001111a00ac4588159005e1a5420d88e90012040c42a851d0a46149c2c7837f070e0fc44b283210772007c0078682805f0004446802b11620564006896910aa02d4073802f11d2040c00481b7019212f450a851d0a460dfc1c385130a4e259419083b9003e251416c826512be24740b881a9065e1fea004c1030002223401588b102b200344b4885504820bc4231851d0a460dfc1c3852712ca285c19083b9003e25142408265001100ae006896910aa0004446802b029600bc474810302d205ac3fd895f013208044b28321007206dc12082f108c61474291837f0a4e0ee402a803680732154000888d001a25a4015802f11d205a43fd809904022594190816b12be040c0a580b501ce032450a84c10a46098c01bc01f128900be0a580b50146106c4d78065058100ae00689690002223401588e902a2106c34a402b947600344b48001111a215405a80e70ff629c404c834b0d2a106c20988e912da29ac3dd89e5015a01ac51b85170a2a0dbc29089cd12c2032c03e831106720904023802e803f0004446885501ce009c019807b09a2001c4b780a5063217fa007c2410002223442a80e7004e00cc4a2804b0102001c05281dd0b3e292418c8961027225ba006c00f003e02bc006837f10aa00044468a6b029612f200fc00d06fe2154000888d097a23a4000815111190036007849d0019003e52983da801b294c006865b0f7600044468855016a039c474800f003e05444b283e907e2032428e8513146e1fec23383e10cd5007e4748001111a054425c8854801f23a4000888d02a2215405a8387089615ca006c001111a25b40068965070e196c33a83cf07b215243bf8708801b25b400685f311d10036195819f092e0b9a004c1c91239000e0ac82428003003c1ed865b001e23a420a896d083225ac20d89690656000407f885501de0dbc01583ef092e00542cd80e106e622c400f80bf0986010c516896f128a148c23789648003003c474800d12d6106407b837f0002258418983a50b0a144c01c87bb013611ec4b48003015619b452c813c800700e400787fb14ea28da000c00f11d200344b5841906fe00e40008335000625a419f81410cb5000e07b80a306a100060008965072a003c474800d12d603dc20c837f05ee12841b5800912d20c5c1d28587139e147c29e8317001e23a405180f708321eec42a83db034e056c001814b122a0632004c00112ca0b9400788e9001a25ac07b841908ce1fec004853907b60af2004c00f11d200344b5841914ea1a543fd80950072144c50388b102ea051c21d4001801e23a4006896b01ee10641bf803905f20c341d285850b0e15dc4e6839f05f62584004803712d200f400082a50e5500f64748335067e1eec0a085de800300dc4b4837f001a25ac1868039001e23a407b8419074a16142bb82fb05c20e7c4b082fd0b1600f400a8000807b073c21c81bd00ee25bc003832903b2243201bc37f007200344b5830d001e23a407b8419074a162c2bd80a306a5003600788e9001a25a420d8028801b003c4748037002a003201bc00f11d203bc42a400d80920e3c4b2803707160e441bf8039001e23a401e841512da0dbc1b8885507b625840158485073e15e42bb851f0a16138c06682bf039e0034120842105d6243201ec38f12ca0dfc007804507b6052c07f8039001e23a401e818912da14e41b78577073e2582024c38f12ca003c474830912c20dbc1ed85f312d9011600788e90d2a053403f88b0807b052c01c800f11d2062429c853f0a26142420783bd116205d40b9895f0ff609dc043830f043225bc048892c807300e4160803d0072003c02283f907b618fa022c00f11d21a540a68781116100e600788e9007201144b584190d2a29d40aa814d12be176c458404580720e3c4b28347069a25a404687fa807300e401ec855001e23a420d841912d225ac0f587bb0ff605cc1538427116100e6007802987b6196a00ac09b0f75003e00788550b96076a007c00f00520dfc4b5801512d20c5c20b8855069e0efc4584015832222c4007896b10aa03cc05b85cb0192196c2908191116203ec2d4814b02da1eec00a87fa805327fc06f88b1001e05b43fd88550b96215405b896b01e601bc0a580c90a3a14cc0c5401580de145c29a8a3707d60442007c0fb00da) (ReplayFast.packedGroup 6 0xa041158193016600d202cc05900ae02fc04e80a10aae1232050c04700ae02fc140822b0cb6064c455807f030a084423480a2813b015c140822b036e064c09380bf0381016614b80a080af02cc15d805700860164505838080b30aec10840578576004a026c09907821212014c02903260274026802900b2015c06a8047016a007c272409d80520b72049c1530f9a04dc3ae4067806605540b287d480b3016402b804d0265015e329864900520274155848f00ce08c402386650cc20b5402b4059832600a60db809d0ca6078c33283330c9900960128647036e08d402c85b1130200a4165809308aa1b1a02cc6cb014a191c1ee81b700b2136c35581b50d99024e36a83ff11821b22012c6d50126009416588c107da0ac2049c0930c8e029436886ab090e05dc2a980288127191c0db80b3012500ce0b18032808b052c02240b9896a0c8a05ac0b511ba05943f140b582aa29ea051c8db006a054c2d287f681431694108409b8836236a00ac0150d860fcc35f408589a2134a03dc61314d901d603d84a280e302c41ba809480db018c02d83b302bd019e323809d00da07f425b86530c9a01c415580b50962019c4de407184d615b42dd85c7045e26f433f82f50cd202e44fb406d8846194c04b806d035609ac2b685c7137a1992036c09b014629f405040678b8e01c40df865e80030254065800080b30f7427440438bda211a01dc0430ba500ce0b08066803b0a3c44b801d004b052c024401d81b225f42088417138a25ea00bc017097e02142d78017003a009413d827d097e133c23b82db001600cc02c803f021611a401d824d0419016600582db0cb604a4084818680670b6c00588dd12b6106432d800b05b623744258125030d0076012801704f6090425f84c5099e133425b835f06ee0dd41298059012e0f84338858106f2071417b840701fa0bfc2b385710cae1c241ea847d0cde0bbc18d8033074e27e42c380750a3e0bc43b54019803200740ce40258326133425f8017010a155c13d845f0296133c1af88ed04a60f2c11b816902ce05ac0e3820d012e01b400588870ff21ec44ad895d004a24aa042c35f00b100ee042803a81bb02142f340d5810a0aa2068c08507a1033604286208197021415740c9810a0a7a063c08507a5030e04285c2818302141b440bf810a13aa05ec08505d902e60428208816b021420f40b3810a13ea058c085058d029604286d28147021432240a1810a193a04ec0850cc5026e0428680802f12fc04d8017013a0a54259409d8136005c25f84c5099e297c0728376813702141628016809b0214162403383ae0744485401788be021400b827f08ba133c26684b70422013408d891f044a0a6c050809b055e0f54337856f08fa0dec30281df00660e14061409b810a196c157837a809b20f400bc4bf009a131400b404d810a013426f845d097e131426784cd096e0b6c005895912ba256c18b845f125602940ef809b047e23b453280fd110e00cc07684f306fa246c4ab842f0c460cb204dc95d12b2137c13f80210032022c4f383010ff2246c03689570692146a04cc08507cd025e04282ac812b02141644043808620640a287828127211c45282bb02d6004a048c0850aea15241e7867480ab021402a4089846a115416b408788aa0ff2042c5bd0491020e05b8223019101ae0be806a8103117c108407d92ea106447b4071859a08cc0fd84ff0abe088410e826904da025c0ee8226802f007400b80c100e10156156805480f7058c0aa887680f322040a888d480db081c10b406b88fe011a032c25113ce068a02cc4a504961212012c1df004a027424a829080531b542ce86ce8027004c1088059005208d402c801308d6055c4d0810500b2004c2358443046a0a844d3806b05be05d42ae806480d7016411a846b09a22682014c541000211b42fd4013802601642368028802701ac11a89a100da12941ae8013090901ae1ed803880b301e40a5807b00d6016411a8259009200041cd810d07e6195a03cc04700f601e403582350542038c044840480f701ac03d82c10aae01da03dc06b00b213ec26383a280f3016411a825880d701e411a82a108ba1504035819b0236156429289b7042901e611a82a1134e07fc1c0405980b209f41c0405980b209ec1c0407789761d0438d4059846a11540cd8557021601641f3860080d7066c195823514a627c408d89a100d628141ab805907ce0524246406d83e2095a035c9a104ba07b408e810480cb11b41604055858e0002025c2cf0cc90126023872b009201e4025872307c629e4160404b87760922024c0470e561cb403c86cb0e5e121c37d80490e46046c1c6870b066e0f341e340498e5e121c37d89bd0b8213f432d81b707ae113426d86b5036a1ca2023c6930d2e0fdc34a400982020022022c4630b7e12f2021c13502621dd2004c1b7001100fe01f847511e100f60978880804f009c451403988121992006c3c3001900de1b382e880630d5c26e402f801a17a2001c385000500ae0a680b0803f05cc1614015848a0e72007c3f5124a0fd4449826512950036007812b014e1514006801f002a05c42fc8263044a17d2013c79f025a20da00fc80d025a1de2006c12b032604ac2a280a70ba6003c006854f088a119440680b9029603442978563036e090411280310bea17244cd84690f49))) (q (ReplayFast.packedGroup 6 0x2641d883ad0376001a00ac00d000600240028023016600040098181002a0e2c2568070802b001411a84a5004600240068003016600040c08393019e0f940098113022e052c00b80eb00ca06c40858014802f0014001811b0132030400e4015801202cc007c46d0091002e0058004801b001411a8455000a008c005c5dd000500260018543000a00240568193121e06dc021822c8013002c00780150016000c1a78005001201ec0c98235023600344e881a50aba0ff200ac0af044a1184005800f800a000c1e18193121e06dc0d0804a801700140018193036e046c11a8087016500160028023002a006401484a50006002c16d800f0276160c31d817f0862074c25a824b0099003e00280190052129400780170036183c016847105b6002c002807b03a5006e0028019002e0b6c0058023002a000c51982c10b4601ec042835b08d5003e00c825f07f90016007800500360b04001801514660b6c00f80210156002c01f401f8046003c002801b05b6000c00a85ac8037006401484a5096a0a8c22c84d6800b003c0118015003200a42528003069e150c1e1890f1366066405780050582006c2cb400582960064014801f1342151c0f48004803f03340e3800580160012007c0230032000c00f83af004a294c2e6800e804b008c00c801f075e0b040018015146603340a580290482009401380d30782002c16d836f07c205fc17484670b8a073420d804f10e61974410402780320ebc1fe40258046006400f83af0582033406b80768047064c008401f8052268411b80150006052c00f8149069e150c1e18555121e035c0ca800b03420304239401f8006005400c83af1466052c16080291342008c04c823701a600942a682e106de08e408c80f5076a007c12a81c1004e119c30a4027802a006401a841b07b6132c1ea81e1004e025c27b8052804f03e410840258006005400c83af14660ed401485430786294c2aa890f034200ba011c019075e0f841fe401f80320dbc2144015803200a4030827d002a02c40dc89a1087a0edc2a34015802a116c00a8019005209f400f854704b6082c4d0401f876e006200ac019076e00540088003003e0b040118175001600e422e803e80470064014827d020d008630b8010803f0064014827d094a01b400dc4590545005600c802904fa0184001834f0a86040c1e18193034202e400c802904fa052c00582c1000a117400a4019803200a400d810314a6069448780b3136600ac02a401b8166000c00c834f032605ac005885b12ea00f444a4019816600da008c01105ba000c0238019011e009a00cc0030022006c2e8811f008e01fc00f85a7123e1e041a2806300c20dfc00c8589038e024c46488f111aa01043c587e50602075434d83970b1612d41d280b300f9006616e801185be00440598003008e006401387810042050a00cc08f0005004616f8003008e0cf404f8074800f000c42382350026003408280a9017a11ac4d18340800716d40c981b7094a009400182f306c223ac3334003800e16d40c981b700860b6c00385b5032606dc021800b002216d40c980030b6a064c0db8007121e00cc0e58437008a0db401d802301b60ff2008c0070b6a064c0db80430062004400c81b3019a136410740318b6a064c001c07302da000a008c0250b6a064c0db8023002200c42a740458792009201dc0bb018900ce01d8343004b03741e380c1000e16d40c981b700860b6c30640078066015c00381b7011202c2003c057016202540648051006602cc536890f02de05c40d08633004a001c2fb85e3007a0f7c0d7837f0089015e02c89f100ad01660db803280af0b6c04b848280a302cc24c404b89c2009200ac4e1002900f61c280448073002c16d807c806f002c16d89b8806b0adc2e7400f82d601ec007854e80430a6422a401980420062015c49104e5000600080550186004a006c4f902ae11aa000c0010051000e00180dd0efe0ff41418248800701ac01580470306029c00680b3116a22544bb854f12ea000c3e0400d82420034517803505810036035802b008e060c0068038806b0a1c04883f301a100ae0a58032800300ac00040338bca0b4a013c06700661f640a98872801f009c02d8a33001e02bc05380ad00ba017c0c9814b0582045408c80cd0046071c0174005800a105c2ca402f8016001420b859506de0c1401b4005911e24843fe892f000a251a013c00f0326033406b400f814e02b402e8099018e009c08f816702460b040e3800f047a0142013c039015a01743d285f90bea00bc10c80cd09da071c013402b80ae08ac140802b006a06dc02580b3129900d60158057050208ac023803d032600d201ec05704560a04015803d008e151402c815d02aa027c44c405980ae08ac140802b007a1514023884311aa1eac0a681371152023403f82670cb500f6023803d00b201a447287f480d305940aa87e080b30d3c0e189ac807b00f40b281630fad00d603c81550a0100ae04e8059006a00ac0bc817100de015c140854d029608ac145809b0156022c22e80690106212204dc057050208ac32d80b30136254a037c057050208ac05988ac805700d404e805900ae0a04115814b0516196c05988ad10921fdc05b806f021e14dc28c802b02de04fc041402b8fee22b40bd88db083200ac4aa84af129d00d6023805900ae) (q (ReplayFast.packedGroup 1 0xaec04080128003008c005800500060024011800d0166045c0a58015000206ec0074001802a000c01180050012003405980010236045c2548009000a) (ReplayFast.packedGroup 0 0x926002400081b70021000600280090002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14514 : (runProg 6 (evenMask 217) (s14514,get4 s14514 0) p14514).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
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
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  intro h32 h47 h64 h70 h74 h78 h91 h96 h106 h111 h112 h119 h120
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u118 := (R u119 (R u117 Z2737 117) 119)
  have u113 := (R u119 (R u117 Z2742 117) 119)
  have u125 := (R u119 (R u117 Z2743 117) 119)
  have u101 := (R u119 (R u117 Z2744 117) 119)
  have u85 := (R u119 (R u117 Z2745 117) 119)
  have u55 := (R u119 Z2806 119)
  have u115 := (R u120 (R u119 (R u117 Z2833 117) 119) 120)
  have u127 := (R u120 (R u119 (R u117 Z2834 117) 119) 120)
  have u103 := (R u120 (R u119 (R u117 Z2835 117) 119) 120)
  have u87 := (R u120 (R u119 (R u117 Z2836 117) 119) 120)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s14514 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z7005,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1088,(R u47 Z2414 47),(R (R (R Z4318 u32 32) u91 91) u96 96)⟩,⟨⟨Z281,Z7239,Z281,Z281⟩,(R (R Z1442 u91 91) u96 96),(R u121 Z2938 121),(R (R Z4903 u78 78) u127 127)⟩,⟨⟨(R u68 Z589 68),(R Z7500 u64 64),(R u68 Z589 68),(R u68 Z589 68)⟩,(R (R Z1814 u103 103) u115 115),Z3341,(R (R (R Z5514 u32 32) u96 96) u112 112)⟩,⟨(R Z756 u111 111),Z2193,Z3691,(R Z6775 u70 70)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z7073 u74 74),(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1155 u55 55),Z2560,(R (R Z4446 u32 32) u96 96)⟩,⟨⟨(R u4 Z351 4),(R Z7306 u64 64),(R u4 Z351 4),(R u4 Z351 4)⟩,(R (R Z1498 u85 85) u125 125),(R u121 (R u106 Z2980 106) 121),(R Z5022 u112 112)⟩,⟨⟨(R Z649 u78 78),Z7599,(R Z649 u78 78),(R Z649 u78 78)⟩,(R u68 Z1853 68),Z3415,(R (R (R Z5624 u32 32) u96 96) u127 127)⟩,⟨(R u65 Z851 65),Z2242,Z3823,(R Z6819 u70 70)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z7118 u74 74),(R u4 Z154 4),(R u4 Z154 4)⟩,Z1288,(R u120 Z2705 120),(R (R Z4753 u78 78) u91 91)⟩,⟨⟨(R u65 Z430 65),Z7402,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1544,Z3086,(R (R Z5214 u87 87) u91 91)⟩,⟨⟨Z668,(R Z7687 u64 64),Z668,Z668⟩,(R (R (R Z1973 u70 70) u101 101) u118 118),Z3493,(R (R Z5724 u103 103) u127 127)⟩,⟨Z938,Z2328,Z3882,(R (R Z6855 u64 64) u70 70)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z7163 u74 74),(R u68 Z171 68),(R u68 Z171 68)⟩,Z1346,(R u120 (R u119 Z2895 119) 120),(R (R (R Z4835 u32 32) u78 78) u96 96)⟩,⟨⟨(R Z543 u91 91),Z7447,(R Z543 u91 91),(R Z543 u91 91)⟩,Z1659,Z3158,(R (R Z5291 u87 87) u127 127)⟩,⟨⟨(R u47 Z723 47),(R Z7747 u64 64),(R u47 Z723 47),(R u47 Z723 47)⟩,(R u121 (R u106 Z2117 106) 121),Z3583,(R (R Z6732 u70 70) u74 74)⟩,⟨(R u4 Z990 4),(R u106 Z2379 106),Z4134,Z6935⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z7043 u74 74),(R u1 Z14 1),(R u1 Z14 1)⟩,Z1101,(R u47 Z2418 47),(R Z4346 u91 91)⟩,⟨⟨(R Z329 u103 103),Z7250,(R Z329 u103 103),(R Z329 u103 103)⟩,(R Z1446 u96 96),(R u57 Z2948 57),(R (R Z4959 u91 91) u112 112)⟩,⟨⟨Z599,(R Z7511 u64 64),Z599,Z599⟩,(R u4 Z1822 4),Z3357,(R (R Z5589 u32 32) u96 96)⟩,⟨Z780,Z2217,Z3727,(R Z6783 u70 70)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z7080 u74 74),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,(R u120 Z1221 120),(R (R Z2607 u113 113) u118 118),(R (R Z4462 u32 32) u96 96)⟩,⟨⟨(R u68 Z366 68),Z7344,(R u68 Z366 68),(R u68 Z366 68)⟩,Z1506,(R u57 Z3001 57),(R (R Z5041 u112 112) u127 127)⟩,⟨⟨Z655,(R Z7642 u64 64),Z655,Z655⟩,(R u68 Z1860 68),Z3424,(R (R (R Z5632 u32 32) u96 96) u112 112)⟩,⟨Z882,Z2267,Z3860,(R Z6829 u70 70)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z7127 u64 64) u74 74),(R u4 Z158 4),(R u4 Z158 4)⟩,Z1311,(R u53 Z2732 53),(R (R (R Z4786 u32 32) u78 78) u96 96)⟩,⟨⟨(R Z462 u42 42),Z7414,(R Z462 u42 42),(R Z462 u42 42)⟩,(R (R Z1552 u78 78) u96 96),Z3094,(R (R (R Z5239 u32 32) u87 87) u96 96)⟩,⟨⟨Z672,Z7700,Z672,Z672⟩,Z1984,Z3505,(R (R (R Z5737 u103 103) u112 112) u127 127)⟩,⟨(R (R Z967 u91 91) u115 115),(R (R Z2346 u101 101) u125 125),(R Z3978 u78 78),(R (R Z6880 u64 64) u70 70)⟩⟩,⟨⟨⟨Z175,Z7179,Z175,Z175⟩,Z1363,(R u120 Z2905 120),(R (R Z4848 u78 78) u127 127)⟩,⟨⟨(R u4 Z551 4),(R Z7452 u64 64),(R u4 Z551 4),(R u4 Z551 4)⟩,(R (R Z1706 u101 101) u113 113),(R Z3182 u64 64),(R (R (R Z5341 u32 32) u96 96) u103 103)⟩,⟨⟨Z733,(R Z7758 u64 64),Z733,Z733⟩,(R u121 Z2128 121),Z3593,(R (R Z6737 u70 70) u74 74)⟩,⟨(R u68 Z1006 68),(R u47 Z2402 47),(R (R Z4194 u87 87) u91 91),Z6961⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z7057 u74 74),(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R (R Z1126 u70 70) u85 85) u118 118),(R u47 Z2455 47),(R Z4396 u112 112)⟩,⟨⟨Z334,Z7260,Z334,Z334⟩,Z1472,(R u57 Z2955 57),(R Z4972 u112 112)⟩,⟨⟨Z621,Z7574,Z621,Z621⟩,(R u4 Z1831 4),Z3376,(R (R (R Z5600 u32 32) u96 96) u103 103)⟩,⟨(R (R Z806 u78 78) u112 112),Z2225,Z3754,(R Z6791 u70 70)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z7094 u64 64) u74 74),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,(R u57 Z1242 57),(R Z2635 u55 55),(R Z4520 u103 103)⟩,⟨⟨(R u68 Z379 68),(R Z7361 u64 64),(R u68 Z379 68),(R u68 Z379 68)⟩,Z1510,(R u57 Z3012 57),(R (R Z5118 u32 32) u96 96)⟩,⟨⟨Z659,Z7655,Z659,Z659⟩,(R u53 Z1874 53),Z3430,(R (R Z5641 u32 32) u96 96)⟩,⟨Z892,(R u106 Z2272 106),Z3873,(R Z6839 u70 70)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z7133 u74 74),(R u68 Z162 68),(R u68 Z162 68)⟩,Z1325,(R u53 Z2760 53),(R (R (R Z4812 u78 78) u91 91) u127 127)⟩,⟨⟨Z514,(R Z7433 u64 64),Z514,Z514⟩,Z1566,Z3098,(R (R (R Z5244 u32 32) u87 87) u96 96)⟩,⟨⟨(R u47 Z712 47),Z7718,(R u47 Z712 47),(R u47 Z712 47)⟩,Z2052,Z3540,(R (R Z5801 u112 112) u127 127)⟩,⟨(R u4 Z973 4),Z2352,(R Z3994 u78 78),(R (R Z6900 u64 64) u74 74)⟩⟩,⟨⟨⟨(R u65 Z212 65),Z7192,(R u65 Z212 65),(R u65 Z212 65)⟩,Z1396,(R u57 Z2920 57),(R Z4868 u78 78)⟩,⟨⟨(R u4 Z560 4),Z7456,(R u4 Z560 4),(R u4 Z560 4)⟩,(R Z1738 u42 42),(R (R Z3205 u118 118) u125 125),(R (R (R Z5351 u32 32) u96 96) u127 127)⟩,⟨⟨Z739,Z7782,Z739,Z739⟩,(R u106 Z2174 106),Z3620,(R (R Z6744 u70 70) u74 74)⟩,⟨(R u68 Z1013 68),(R u47 Z2406 47),(R Z4220 u87 87),Z6978⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z7067 u64 64) u74 74),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1137,(R u47 Z2461 47),(R (R Z4440 u32 32) u96 96)⟩,⟨⟨(R u4 Z341 4),Z7296,(R u4 Z341 4),(R u4 Z341 4)⟩,Z1479,(R u121 Z2976 121),(R Z5004 u103 103)⟩,⟨⟨Z640,(R Z7587 u64 64),Z640,Z640⟩,(R u4 Z1837 4),Z3386,(R (R (R (R Z5607 u32 32) u96 96) u103 103) u127 127)⟩,⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R Z2237 u111 111),Z3789,(R Z6796 u70 70)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z7106 u64 64) u74 74),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,(R u121 Z1271 121),Z2675,(R Z4544 u103 103)⟩,⟨⟨(R u1 Z398 1),Z7388,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1520,(R Z3074 u64 64),(R (R (R Z5126 u32 32) u96 96) u127 127)⟩,⟨⟨Z664,(R Z7672 u64 64),Z664,Z664⟩,Z1937,Z3469,(R (R (R Z5652 u32 32) u96 96) u127 127)⟩,⟨Z913,(R Z2293 u112 112),Z3877,(R Z6846 u70 70)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z7141 u74 74),(R u68 Z167 68),(R u68 Z167 68)⟩,(R Z1337 u74 74),(R u120 (R u119 Z2890 119) 120),(R (R (R Z4830 u32 32) u78 78) u96 96)⟩,⟨⟨Z526,Z7439,Z526,Z526⟩,Z1572,Z3102,(R (R (R Z5261 u87 87) u103 103) u112 112)⟩,⟨⟨(R u47 Z718 47),Z7735,(R u47 Z718 47),(R u47 Z718 47)⟩,(R (R Z2078 u103 103) u112 112),Z3566,(R (R Z5852 u112 112) u127 127)⟩,⟨(R u4 Z982 4),Z2362,(R Z4080 u103 103),Z6908⟩⟩,⟨⟨⟨Z249,Z7220,Z249,Z249⟩,(R Z1420 u32 32),(R u121 Z2930 121),(R (R Z4876 u78 78) u112 112)⟩,⟨⟨(R u4 Z566 4),(R Z7478 u64 64),(R u4 Z566 4),(R u4 Z566 4)⟩,Z1765,(R u120 Z3301 120),(R (R (R Z5435 u32 32) u91 91) u96 96)⟩,⟨⟨Z748,(R Z7836 u64 64),Z748,Z748⟩,(R u106 (R Z2186 u74 74) 106),Z3644,(R Z6760 u70 70)⟩,⟨(R u53 Z1032 53),(R u47 Z2410 47),Z4266,Z6992⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z7008 u64 64),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1090,(R u47 Z2415 47),(R (R Z4328 u91 91) u103 103)⟩,⟨⟨Z302,Z7244,Z302,Z302⟩,(R (R Z1443 u91 91) u96 96),(R u121 Z2944 121),(R Z4941 u103 103)⟩,⟨⟨(R u68 Z590 68),Z7501,(R u68 Z590 68),(R u68 Z590 68)⟩,(R Z1815 u115 115),Z3351,(R (R Z5519 u32 32) u96 96)⟩,⟨(R Z757 u111 111),(R u47 Z2194 47),Z3692,(R (R Z6778 u64 64) u70 70)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z7076 u74 74),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1182,Z2576,(R (R (R Z4449 u32 32) u96 96) u115 115)⟩,⟨⟨(R u4 Z352 4),Z7328,(R u4 Z352 4),(R u4 Z352 4)⟩,(R (R Z1499 u85 85) u125 125),(R u121 Z2981 121),(R Z5028 u127 127)⟩,⟨⟨(R Z650 u78 78),Z7600,(R Z650 u78 78),(R Z650 u78 78)⟩,(R u68 Z1854 68),Z3417,(R (R (R Z5625 u32 32) u96 96) u112 112)⟩,⟨(R (R Z859 u85 85) u113 113),Z2248,Z3830,(R Z6823 u70 70)⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z7119 u74 74),(R u4 Z155 4),(R u4 Z155 4)⟩,Z1300,(R u120 Z2709 120),(R (R (R Z4755 u32 32) u78 78) u96 96)⟩,⟨⟨(R u65 Z431 65),(R Z7410 u64 64),(R u65 Z431 65),(R u65 Z431 65)⟩,(R (R Z1547 u78 78) u96 96),Z3088,(R (R (R Z5221 u87 87) u91 91) u127 127)⟩,⟨⟨Z669,Z7695,Z669,Z669⟩,(R (R (R Z1974 u70 70) u101 101) u118 118),Z3495,(R (R Z5725 u103 103) u112 112)⟩,⟨Z940,(R (R (R Z2342 u101 101) u111 111) u125 125),Z3883,(R Z6870 u70 70)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z7166 u64 64) u74 74),(R u68 Z172 68),(R u68 Z172 68)⟩,Z1347,(R u120 Z2902 120),(R (R (R Z4836 u32 32) u78 78) u96 96)⟩,⟨⟨(R Z544 u91 91),Z7448,(R Z544 u91 91),(R Z544 u91 91)⟩,(R u1 Z1663 1),(R Z3179 u64 64),(R (R (R Z5297 u87 87) u112 112) u127 127)⟩,⟨⟨(R u47 Z724 47),Z7749,(R u47 Z724 47),(R u47 Z724 47)⟩,(R u121 (R u106 Z2119 106) 121),Z3586,(R (R Z6733 u70 70) u74 74)⟩,⟨(R u68 Z999 68),(R u106 Z2380 106),(R (R Z4138 u32 32) u96 96),Z6936⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z7048 u74 74),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1113,(R u47 Z2420 47),(R Z4358 u91 91)⟩,⟨⟨(R (R Z330 u87 87) u103 103),Z7252,(R (R Z330 u87 87) u103 103),(R (R Z330 u87 87) u103 103)⟩,Z1447,(R u57 Z2950 57),(R (R Z4965 u91 91) u127 127)⟩,⟨⟨Z602,Z7529,Z602,Z602⟩,(R u4 Z1825 4),Z3359,(R (R (R Z5591 u32 32) u96 96) u112 112)⟩,⟨(R Z783 u32 32),Z2219,Z3729,(R Z6784 u70 70)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z7081 u64 64) u74 74),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,(R u120 Z1224 120),(R (R Z2608 u113 113) u118 118),(R (R (R Z4466 u32 32) u96 96) u127 127)⟩,⟨⟨(R u68 Z367 68),Z7349,(R u68 Z367 68),(R u68 Z367 68)⟩,Z1507,(R u57 Z3003 57),(R (R (R Z5060 u32 32) u87 87) u96 96)⟩,⟨⟨Z656,Z7643,Z656,Z656⟩,(R u68 Z1862 68),Z3425,(R (R (R Z5635 u32 32) u96 96) u112 112)⟩,⟨Z885,(R Z2268 u42 42),Z3861,(R Z6830 u70 70)⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z7128 u74 74),(R u68 Z159 68),(R u68 Z159 68)⟩,Z1315,(R (R u53 Z2736 53) u55 55),(R Z4797 u78 78)⟩,⟨⟨(R Z464 u42 42),Z7424,(R Z464 u42 42),(R Z464 u42 42)⟩,Z1553,Z3095,(R (R (R (R Z5240 u32 32) u87 87) u96 96) u112 112)⟩,⟨⟨Z705,Z7701,Z705,Z705⟩,(R u47 Z1986 47),Z3506,(R Z5789 u112 112)⟩,⟨(R (R (R Z968 u87 87) u91 91) u115 115),(R (R (R Z2347 u101 101) u111 111) u125 125),(R (R Z3982 u78 78) u87 87),(R Z6886 u74 74)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z7184,(R u1 Z176 1),(R u1 Z176 1)⟩,Z1364,(R u120 (R Z2911 u118 118) 120),(R (R Z4851 u78 78) u103 103)⟩,⟨⟨(R u4 Z554 4),Z7453,(R u4 Z554 4),(R u4 Z554 4)⟩,Z1724,Z3183,(R (R Z5344 u32 32) u96 96)⟩,⟨⟨Z734,(R Z7762 u64 64),Z734,Z734⟩,(R u106 Z2164 106),Z3594,(R (R Z6738 u70 70) u74 74)⟩,⟨(R u68 Z1008 68),(R u47 Z2403 47),(R (R Z4196 u87 87) u91 91),Z6967⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z7058 u74 74),(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R (R Z1127 u70 70) u85 85) u118 118),(R u47 Z2456 47),Z4398⟩,⟨⟨(R u4 Z335 4),Z7261,(R u4 Z335 4),(R u4 Z335 4)⟩,Z1473,(R u121 Z2973 121),(R (R (R Z4980 u32 32) u96 96) u103 103)⟩,⟨⟨Z637,(R Z7577 u64 64),Z637,Z637⟩,(R u4 Z1833 4),Z3382,(R (R (R (R Z5601 u32 32) u96 96) u103 103) u112 112)⟩,⟨(R (R (R Z807 u78 78) u96 96) u112 112),Z2230,Z3756,(R (R Z6792 u64 64) u70 70)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z7097 u74 74),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,(R u57 Z1248 57),(R Z2639 u55 55),(R Z4522 u103 103)⟩,⟨⟨Z387,Z7366,Z387,Z387⟩,Z1517,(R u57 Z3014 57),(R (R Z5119 u32 32) u96 96)⟩,⟨⟨Z660,Z7656,Z660,Z660⟩,(R u53 Z1885 53),Z3441,(R (R (R Z5642 u32 32) u96 96) u127 127)⟩,⟨Z895,Z2278,Z3874,(R Z6842 u70 70)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z7135 u74 74),(R u68 Z164 68),(R u68 Z164 68)⟩,Z1329,(R u53 Z2761 53),(R (R (R Z4813 u32 32) u78 78) u96 96)⟩,⟨⟨Z515,Z7434,Z515,Z515⟩,Z1568,Z3099,(R (R (R Z5245 u32 32) u87 87) u96 96)⟩,⟨⟨(R u47 Z714 47),(R Z7722 u64 64),(R u47 Z714 47),(R u47 Z714 47)⟩,(R Z2055 u56 56),Z3543,(R Z5821 u112 112)⟩,⟨(R u4 Z976 4),Z2356,(R (R (R Z3998 u32 32) u78 78) u96 96),Z6901⟩⟩,⟨⟨⟨(R (R (R Z225 u70 70) u85 85) u101 101),Z7193,(R (R (R Z225 u70 70) u85 85) u101 101),(R (R (R Z225 u70 70) u85 85) u101 101)⟩,Z1398,(R u57 Z2922 57),(R (R Z4869 u78 78) u112 112)⟩,⟨⟨(R u4 Z561 4),Z7457,(R u4 Z561 4),(R u4 Z561 4)⟩,(R u106 Z1743 106),(R (R Z3206 u118 118) u125 125),(R (R (R Z5418 u32 32) u91 91) u96 96)⟩,⟨⟨Z742,(R Z7786 u64 64),Z742,Z742⟩,(R u106 Z2176 106),Z3633,(R (R Z6746 u70 70) u74 74)⟩,⟨(R u68 Z1015 68),(R u47 Z2407 47),(R Z4230 u87 87),(R Z6981 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z7070 u74 74),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1146,(R u47 Z2463 47),(R (R (R Z4442 u32 32) u96 96) u112 112)⟩,⟨⟨(R u4 Z345 4),Z7297,(R u4 Z345 4),(R u4 Z345 4)⟩,(R (R Z1495 u85 85) u125 125),(R u121 Z2977 121),(R (R Z5005 u103 103) u112 112)⟩,⟨⟨Z641,Z7588,Z641,Z641⟩,(R u4 Z1838 4),Z3390,(R (R Z5617 u32 32) u96 96)⟩,⟨(R u1 Z814 1),(R Z2238 u111 111),Z3799,(R (R Z6805 u64 64) u70 70)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z7108 u74 74),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,(R u121 Z1279 121),(R Z2691 u56 56),(R Z4622 u112 112)⟩,⟨⟨(R u65 Z424 65),(R Z7391 u64 64),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1531,(R Z3075 u64 64),(R (R (R Z5195 u32 32) u87 87) u96 96)⟩,⟨⟨Z665,(R Z7677 u64 64),Z665,Z665⟩,Z1939,Z3470,Z5685⟩,⟨Z914,Z2295,Z3879,(R (R Z6847 u64 64) u70 70)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z7144 u64 64) u74 74),(R u68 Z168 68),(R u68 Z168 68)⟩,(R Z1338 u74 74),(R u120 (R u119 Z2892 119) 120),(R (R (R (R Z4831 u32 32) u78 78) u96 96) u112 112)⟩,⟨⟨Z532,(R Z7443 u64 64),Z532,Z532⟩,(R (R (R (R Z1601 u87 87) u91 91) u96 96) u127 127),(R u57 (R u53 Z3110 53) 57),(R (R (R Z5263 u87 87) u103 103) u115 115)⟩,⟨⟨(R u47 Z720 47),Z7736,(R u47 Z720 47),(R u47 Z720 47)⟩,Z2083,Z3575,(R Z6716 u70 70)⟩,⟨(R u4 Z984 4),Z2363,(R Z4122 u87 87),(R Z6916 u64 64)⟩⟩,⟨⟨⟨Z250,Z7223,Z250,Z250⟩,Z1435,(R u121 Z2933 121),(R (R Z4882 u78 78) u127 127)⟩,⟨⟨(R u68 Z577 68),(R Z7482 u64 64),(R u68 Z577 68),(R u68 Z577 68)⟩,Z1787,(R (R (R Z3313 u96 96) u112 112) u127 127),(R (R (R (R Z5436 u32 32) u91 91) u96 96) u112 112)⟩,⟨⟨(R Z753 u111 111),(R Z7839 u64 64),(R Z753 u111 111),(R Z753 u111 111)⟩,(R u106 (R Z2187 u74 74) 106),Z3647,(R Z6764 u70 70)⟩,⟨(R u53 Z1038 53),(R u47 Z2411 47),(R Z4270 u103 103),(R Z7000 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z7038 u74 74),(R u1 Z12 1),(R u1 Z12 1)⟩,Z1093,(R u47 Z2416 47),(R Z4334 u91 91)⟩,⟨⟨Z303,(R Z7247 u64 64),Z303,Z303⟩,(R Z1444 u91 91),(R (R u121 (R Z2945 u113 113) 121) u125 125),(R (R (R Z4953 u32 32) u91 91) u96 96)⟩,⟨⟨(R u68 Z592 68),Z7502,(R u68 Z592 68),(R u68 Z592 68)⟩,(R (R Z1816 u103 103) u115 115),Z3353,(R (R (R Z5520 u32 32) u96 96) u127 127)⟩,⟨Z758,(R u47 Z2196 47),Z3725,(R Z6781 u70 70)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z7077 u74 74),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,(R Z1203 u32 32),Z2585,(R (R (R Z4450 u32 32) u96 96) u115 115)⟩,⟨⟨(R u4 Z353 4),Z7339,(R u4 Z353 4),(R u4 Z353 4)⟩,Z1500,(R u121 (R u106 Z2982 106) 121),(R Z5029 u112 112)⟩,⟨⟨Z653,Z7601,Z653,Z653⟩,(R u68 Z1857 68),Z3418,(R (R Z5629 u32 32) u96 96)⟩,⟨Z864,(R Z2264 u42 42),Z3837,(R Z6825 u70 70)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z7123 u74 74),(R u4 Z156 4),(R u4 Z156 4)⟩,Z1302,(R Z2716 u115 115),(R Z4766 u78 78)⟩,⟨⟨(R Z436 u74 74),Z7412,(R Z436 u74 74),(R Z436 u74 74)⟩,(R (R Z1549 u78 78) u96 96),Z3091,(R (R (R Z5222 u32 32) u87 87) u96 96)⟩,⟨⟨Z670,(R Z7696 u64 64),Z670,Z670⟩,(R (R (R Z1975 u70 70) u101 101) u118 118),Z3501,(R (R Z5731 u103 103) u127 127)⟩,⟨(R (R Z964 u87 87) u91 91),(R (R Z2344 u111 111) u125 125),Z3884,(R Z6874 u70 70)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z7169 u64 64) u74 74),(R u68 Z173 68),(R u68 Z173 68)⟩,Z1349,(R u120 Z2903 120),(R (R (R (R Z4837 u32 32) u78 78) u96 96) u127 127)⟩,⟨⟨(R Z545 u91 91),Z7449,(R Z545 u91 91),(R Z545 u91 91)⟩,(R u65 Z1689 65),(R Z3180 u64 64),(R (R Z5322 u91 91) u115 115)⟩,⟨⟨(R u47 Z725 47),(R Z7753 u64 64),(R u47 Z725 47),(R u47 Z725 47)⟩,(R u121 Z2121 121),Z3589,(R (R Z6734 u70 70) u74 74)⟩,⟨(R u68 Z1002 68),(R u106 Z2391 106),Z4166,Z6937⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z7049 u74 74),(R u1 Z16 1),(R u1 Z16 1)⟩,(R (R Z1123 u70 70) u85 85),(R u47 Z2421 47),(R (R Z4370 u32 32) u96 96)⟩,⟨⟨(R (R Z332 u87 87) u103 103),(R Z7256 u64 64),(R (R Z332 u87 87) u103 103),(R (R Z332 u87 87) u103 103)⟩,Z1469,(R u57 Z2951 57),(R (R Z4966 u32 32) u96 96)⟩,⟨⟨Z609,(R Z7530 u64 64),Z609,Z609⟩,(R u4 Z1827 4),Z3373,(R (R (R Z5597 u32 32) u96 96) u127 127)⟩,⟨(R Z784 u32 32),Z2223,Z3732,(R Z6787 u70 70)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z7083 u74 74),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,(R (R Z1229 u87 87) u96 96),(R (R Z2611 u113 113) u118 118),(R (R (R Z4468 u32 32) u96 96) u127 127)⟩,⟨⟨(R u68 Z377 68),(R Z7352 u64 64),(R u68 Z377 68),(R u68 Z377 68)⟩,Z1508,(R u57 Z3010 57),(R (R Z5075 u32 32) u96 96)⟩,⟨⟨Z657,(R Z7651 u64 64),Z657,Z657⟩,(R u68 Z1863 68),Z3427,(R (R (R Z5636 u32 32) u96 96) u112 112)⟩,⟨Z887,(R u106 Z2270 106),Z3866,(R Z6835 u70 70)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z7131 u74 74),(R u68 Z160 68),(R u68 Z160 68)⟩,Z1316,(R u53 Z2758 53),(R (R (R (R Z4800 u32 32) u78 78) u91 91) u96 96)⟩,⟨⟨(R Z466 u42 42),Z7425,(R Z466 u42 42),(R Z466 u42 42)⟩,Z1564,Z3096,(R (R (R Z5241 u32 32) u87 87) u96 96)⟩,⟨⟨(R u47 Z709 47),(R Z7704 u64 64),(R u47 Z709 47),(R u47 Z709 47)⟩,(R u47 Z1995 47),Z3527,Z5794⟩,⟨(R (R (R Z969 u87 87) u91 91) u115 115),Z2348,(R Z3986 u78 78),(R Z6892 u74 74)⟩⟩,⟨⟨⟨(R u1 Z180 1),Z7189,(R u1 Z180 1),(R u1 Z180 1)⟩,Z1367,(R u57 Z2914 57),(R (R (R Z4852 u78 78) u103 103) u112 112)⟩,⟨⟨(R u4 Z555 4),Z7454,(R u4 Z555 4),(R u4 Z555 4)⟩,(R Z1734 u42 42),Z3197,(R (R (R Z5345 u32 32) u96 96) u112 112)⟩,⟨⟨Z736,(R Z7765 u64 64),Z736,Z736⟩,(R u106 Z2167 106),Z3596,(R (R Z6739 u70 70) u74 74)⟩,⟨(R u68 Z1010 68),(R u47 Z2404 47),(R Z4198 u87 87),(R Z6970 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z7059 u74 74),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1134,(R u47 Z2458 47),(R (R Z4422 u32 32) u96 96)⟩,⟨⟨(R u4 Z339 4),(R Z7264 u64 64),(R u4 Z339 4),(R u4 Z339 4)⟩,Z1474,(R u121 Z2974 121),(R (R (R Z4984 u32 32) u96 96) u112 112)⟩,⟨⟨Z638,Z7579,Z638,Z638⟩,(R u4 Z1834 4),Z3384,(R (R (R Z5605 u32 32) u96 96) u103 103)⟩,⟨(R (R (R Z808 u78 78) u96 96) u112 112),Z2235,Z3780,(R Z6794 u70 70)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z7098 u74 74),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,(R u121 Z1268 121),Z2666,(R (R Z4526 u103 103) u112 112)⟩,⟨⟨(R u1 Z389 1),(R Z7369 u64 64),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1518,(R u121 Z3028 121),(R (R (R Z5120 u32 32) u96 96) u112 112)⟩,⟨⟨Z661,(R Z7659 u64 64),Z661,Z661⟩,Z1924,Z3445,(R (R (R Z5645 u32 32) u96 96) u115 115)⟩,⟨Z908,(R u106 Z2282 106),Z3875,(R Z6843 u70 70)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z7136 u64 64) u74 74),(R u68 Z165 68),(R u68 Z165 68)⟩,(R Z1335 u74 74),(R u53 Z2762 53),(R (R (R (R Z4827 u32 32) u78 78) u96 96) u103 103)⟩,⟨⟨Z517,Z7435,Z517,Z517⟩,Z1569,Z3100,(R (R (R (R Z5246 u32 32) u87 87) u96 96) u127 127)⟩,⟨⟨(R u47 Z715 47),(R Z7726 u64 64),(R u47 Z715 47),(R u47 Z715 47)⟩,(R u120 Z2068 120),Z3547,(R (R Z5822 u112 112) u127 127)⟩,⟨(R u4 Z978 4),Z2357,(R (R Z4023 u78 78) u112 112),Z6902⟩⟩,⟨⟨⟨Z243,Z7197,Z243,Z243⟩,Z1409,(R u57 Z2927 57),(R Z4874 u78 78)⟩,⟨⟨(R u4 Z563 4),Z7459,(R u4 Z563 4),(R u4 Z563 4)⟩,(R u106 Z1755 106),(R (R Z3209 u118 118) u125 125),(R (R Z5424 u91 91) u112 112)⟩,⟨⟨Z743,(R Z7790 u64 64),Z743,Z743⟩,(R u106 (R Z2184 u74 74) 106),Z3641,(R (R (R Z6747 u64 64) u70 70) u74 74)⟩,⟨(R u68 Z1016 68),(R u47 Z2408 47),(R Z4254 u91 91),Z6983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z7071 u74 74),(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1151 u55 55),(R u57 (R u53 Z2512 53) 57),(R (R (R Z4443 u32 32) u96 96) u112 112)⟩,⟨⟨(R u4 Z346 4),Z7298,(R u4 Z346 4),(R u4 Z346 4)⟩,(R Z1496 u125 125),(R u121 (R u106 Z2978 106) 121),(R (R Z5011 u103 103) u127 127)⟩,⟨⟨(R Z646 u78 78),(R Z7596 u64 64),(R Z646 u78 78),(R Z646 u78 78)⟩,(R u68 Z1848 68),Z3412,(R (R (R Z5618 u32 32) u96 96) u112 112)⟩,⟨(R u65 Z840 65),(R Z2240 u111 111),Z3801,(R Z6808 u70 70)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z7114 u74 74),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,(R u121 Z1280 121),(R u120 Z2703 120),(R Z4674 u115 115)⟩,⟨⟨(R u65 Z427 65),(R Z7394 u64 64),(R u65 Z427 65),(R u65 Z427 65)⟩,Z1533,(R Z3077 u64 64),(R (R (R (R Z5209 u32 32) u87 87) u91 91) u96 96)⟩,⟨⟨Z666,(R Z7681 u64 64),Z666,Z666⟩,Z1948,Z3471,(R Z5691 u112 112)⟩,⟨Z916,(R u47 Z2299 47),Z3880,(R Z6850 u70 70)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z7151 u64 64) u74 74),(R u68 Z169 68),(R u68 Z169 68)⟩,(R Z1339 u74 74),(R u120 (R u119 Z2893 119) 120),(R (R (R Z4832 u32 32) u78 78) u96 96)⟩,⟨⟨(R Z540 u91 91),Z7444,(R Z540 u91 91),(R Z540 u91 91)⟩,(R (R (R Z1602 u91 91) u96 96) u127 127),(R u57 (R u53 Z3116 53) 57),(R (R (R Z5267 u87 87) u103 103) u127 127)⟩,⟨⟨(R u47 Z721 47),Z7739,(R u47 Z721 47),(R u47 Z721 47)⟩,(R u121 (R u106 Z2112 106) 121),Z3577,(R Z6722 u70 70)⟩,⟨(R u4 Z987 4),Z2364,Z4126,Z6917⟩⟩,⟨⟨⟨Z251,(R Z7226 u64 64),Z251,Z251⟩,Z1436,(R u121 Z2934 121),(R (R (R Z4888 u78 78) u112 112) u127 127)⟩,⟨⟨(R u68 Z580 68),(R Z7485 u64 64),(R u68 Z580 68),(R u68 Z580 68)⟩,Z1790,Z3331,(R (R (R (R Z5442 u32 32) u91 91) u96 96) u127 127)⟩,⟨⟨(R Z754 u111 111),(R Z7845 u64 64),(R Z754 u111 111),(R Z754 u111 111)⟩,(R u106 (R Z2188 u74 74) 106),Z3651,(R Z6768 u70 70)⟩,⟨Z1076,(R u47 Z2412 47),Z4290,Z7003⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z7042 u74 74),(R u1 Z13 1),(R u1 Z13 1)⟩,Z1098,(R u47 Z2417 47),(R (R Z4344 u91 91) u112 112)⟩,⟨⟨Z306,Z7248,Z306,Z306⟩,(R (R Z1445 u91 91) u96 96),(R u57 Z2947 57),(R (R Z4955 u91 91) u103 103)⟩,⟨⟨(R Z595 u74 74),Z7504,(R Z595 u74 74),(R Z595 u74 74)⟩,Z1818,Z3355,(R (R Z5571 u112 112) u127 127)⟩,⟨(R Z779 u32 32),(R u47 Z2207 47),Z3726,(R Z6782 u70 70)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z7078 u74 74),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,(R (R Z1208 u32 32) u56 56),Z2602,(R (R Z4458 u32 32) u96 96)⟩,⟨⟨(R u68 Z365 68),(R Z7342 u64 64),(R u68 Z365 68),(R u68 Z365 68)⟩,Z1505,(R u57 Z3000 57),(R Z5035 u127 127)⟩,⟨⟨Z654,(R Z7604 u64 64),Z654,Z654⟩,(R u68 Z1859 68),Z3422,(R (R (R Z5631 u32 32) u96 96) u127 127)⟩,⟨Z879,(R Z2266 u42 42),Z3854,(R (R Z6828 u64 64) u70 70)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z7124 u74 74),(R u4 Z157 4),(R u4 Z157 4)⟩,Z1310,(R u53 Z2725 53),(R (R (R (R Z4771 u32 32) u78 78) u87 87) u96 96)⟩,⟨⟨Z461,Z7413,Z461,Z461⟩,(R (R Z1550 u78 78) u96 96),Z3092,(R (R (R Z5238 u32 32) u87 87) u96 96)⟩,⟨⟨Z671,Z7699,Z671,Z671⟩,(R u47 Z1982 47),Z3503,(R (R Z5736 u103 103) u112 112)⟩,⟨(R (R Z966 u87 87) u115 115),(R (R (R Z2345 u101 101) u111 111) u125 125),Z3886,(R (R Z6877 u64 64) u70 70)⟩⟩,⟨⟨⟨(R u68 Z174 68),Z7173,(R u68 Z174 68),(R u68 Z174 68)⟩,Z1358,(R u120 Z2904 120),(R (R Z4842 u78 78) u112 112)⟩,⟨⟨(R u4 Z548 4),Z7451,(R u4 Z548 4),(R u4 Z548 4)⟩,(R u65 Z1700 65),(R Z3181 u64 64),(R (R Z5327 u32 32) u96 96)⟩,⟨⟨Z732,Z7754,Z732,Z732⟩,(R u121 Z2126 121),Z3591,(R (R Z6736 u70 70) u74 74)⟩,⟨(R u68 Z1004 68),(R (R Z2398 u78 78) u112 112),(R Z4190 u87 87),(R Z6945 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z7053 u74 74),(R u1 Z17 1),(R u1 Z17 1)⟩,(R (R (R Z1125 u70 70) u85 85) u118 118),(R u47 Z2423 47),(R Z4380 u103 103)⟩,⟨⟨(R (R Z333 u87 87) u103 103),Z7259,(R (R Z333 u87 87) u103 103),(R (R Z333 u87 87) u103 103)⟩,Z1470,(R u57 Z2953 57),(R Z4968 u103 103)⟩,⟨⟨Z620,Z7568,Z620,Z620⟩,(R u4 Z1828 4),Z3375,(R (R (R Z5599 u32 32) u96 96) u103 103)⟩,⟨(R (R Z805 u78 78) u96 96),Z2224,Z3750,(R Z6789 u70 70)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z7085 u74 74),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,(R u57 Z1239 57),Z2623,(R Z4494 u115 115)⟩,⟨⟨(R u68 Z378 68),Z7353,(R u68 Z378 68),(R u68 Z378 68)⟩,Z1509,(R u57 Z3011 57),(R (R Z5102 u32 32) u96 96)⟩,⟨⟨Z658,Z7654,Z658,Z658⟩,(R u68 Z1864 68),Z3428,(R (R (R (R Z5637 u32 32) u96 96) u112 112) u127 127)⟩,⟨Z888,(R u106 Z2271 106),Z3868,(R (R Z6838 u64 64) u70 70)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z7132 u74 74),(R u68 Z161 68),(R u68 Z161 68)⟩,Z1319,(R u53 Z2759 53),(R (R Z4811 u78 78) u91 91)⟩,⟨⟨Z493,Z7428,Z493,Z493⟩,Z1565,Z3097,(R (R (R (R Z5242 u32 32) u87 87) u96 96) u115 115)⟩,⟨⟨Z711,(R Z7717 u64 64),Z711,Z711⟩,Z2032,Z3531,(R Z5795 u127 127)⟩,⟨Z970,Z2351,(R Z3988 u78 78),(R Z6897 u74 74)⟩⟩,⟨⟨⟨(R u1 Z186 1),Z7191,(R u1 Z186 1),(R u1 Z186 1)⟩,Z1394,(R u57 Z2918 57),(R (R (R Z4858 u78 78) u103 103) u127 127)⟩,⟨⟨(R u4 Z557 4),Z7455,(R u4 Z557 4),(R u4 Z557 4)⟩,(R Z1736 u42 42),Z3200,(R (R Z5350 u32 32) u96 96)⟩,⟨⟨Z737,(R Z7768 u64 64),Z737,Z737⟩,(R u106 Z2173 106),Z3613,(R (R Z6742 u70 70) u74 74)⟩,⟨(R u68 Z1012 68),(R u47 Z2405 47),(R (R (R Z4202 u32 32) u87 87) u96 96),Z6972⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z7064 u74 74),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1135,(R u47 Z2459 47),(R (R (R Z4426 u32 32) u96 96) u103 103)⟩,⟨⟨(R u4 Z340 4),(R Z7289 u64 64),(R u4 Z340 4),(R u4 Z340 4)⟩,Z1476,(R u121 (R u106 Z2975 106) 121),(R (R (R Z4990 u32 32) u96 96) u127 127)⟩,⟨⟨Z639,Z7584,Z639,Z639⟩,(R u4 Z1836 4),Z3385,(R (R (R Z5606 u32 32) u96 96) u103 103)⟩,⟨(R (R Z809 u96 96) u112 112),(R Z2236 u111 111),Z3786,(R Z6795 u70 70)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z7103 u74 74),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,(R u121 Z1270 121),Z2668,(R (R Z4528 u103 103) u112 112)⟩,⟨⟨(R u1 Z392 1),Z7384,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1519,Z3052,(R (R Z5125 u32 32) u96 96)⟩,⟨⟨Z663,(R Z7666 u64 64),Z663,Z663⟩,Z1931,Z3446,(R (R (R Z5651 u32 32) u96 96) u127 127)⟩,⟨Z911,(R u106 Z2284 106),Z3876,(R Z6844 u70 70)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z7139 u74 74),(R u68 Z166 68),(R u68 Z166 68)⟩,Z1336,(R u53 Z2763 53),(R (R (R Z4829 u32 32) u78 78) u96 96)⟩,⟨⟨Z518,Z7438,Z518,Z518⟩,Z1571,Z3101,(R (R Z5260 u87 87) u103 103)⟩,⟨⟨Z716,Z7734,Z716,Z716⟩,(R u120 Z2072 120),Z3548,(R Z5837 u127 127)⟩,⟨(R u4 Z980 4),Z2358,(R (R Z4072 u32 32) u96 96),Z6906⟩⟩,⟨⟨⟨Z248,(R Z7201 u64 64),Z248,Z248⟩,(R Z1415 u32 32),(R u57 Z2929 57),(R (R Z4875 u78 78) u127 127)⟩,⟨⟨(R u4 Z564 4),(R Z7460 u64 64),(R u4 Z564 4),(R u4 Z564 4)⟩,Z1761,(R (R Z3233 u55 55) u64 64),(R (R (R (R Z5432 u32 32) u91 91) u96 96) u103 103)⟩,⟨⟨Z745,(R Z7793 u64 64),Z745,Z745⟩,(R u106 (R Z2185 u74 74) 106),Z3642,(R Z6754 u70 70)⟩,⟨(R u53 Z1027 53),(R u47 Z2409 47),(R (R Z4262 u32 32) u96 96),(R Z6991 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z7072 u74 74),(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1154 u55 55),(R u57 (R u53 Z2518 53) 57),(R (R (R Z4444 u32 32) u96 96) u112 112)⟩,⟨⟨(R u4 Z347 4),Z7303,(R u4 Z347 4),(R u4 Z347 4)⟩,(R (R Z1497 u85 85) u125 125),(R u121 Z2979 121),Z5021⟩,⟨⟨(R Z648 u78 78),Z7597,(R Z648 u78 78),(R Z648 u78 78)⟩,(R u68 Z1851 68),Z3413,(R (R Z5623 u32 32) u96 96)⟩,⟨(R u65 Z845 65),(R Z2241 u111 111),Z3806,(R Z6814 u70 70)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z7117 u64 64) u74 74),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,(R Z1282 u91 91),(R u120 Z2704 120),(R (R (R Z4738 u32 32) u78 78) u96 96)⟩,⟨⟨(R u65 Z428 65),Z7401,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1535,Z3085,(R (R Z5213 u87 87) u91 91)⟩,⟨⟨Z667,(R Z7684 u64 64),Z667,Z667⟩,Z1961,Z3472,(R Z5717 u103 103)⟩,⟨Z935,Z2313,Z3881,(R Z6852 u70 70)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z7159 u74 74),(R u68 Z170 68),(R u68 Z170 68)⟩,(R Z1340 u74 74),(R u120 (R u119 Z2894 119) 120),(R (R (R (R Z4833 u32 32) u78 78) u96 96) u115 115)⟩,⟨⟨Z541,Z7445,Z541,Z541⟩,(R (R (R (R Z1604 u87 87) u91 91) u96 96) u127 127),(R u57 (R u53 Z3123 53) 57),(R (R Z5285 u87 87) u112 112)⟩,⟨⟨Z722,(R Z7740 u64 64),Z722,Z722⟩,(R u121 (R u106 Z2115 106) 121),Z3579,(R Z6727 u70 70)⟩,⟨(R u4 Z989 4),Z2368,(R Z4130 u91 91),Z6928⟩⟩,⟨⟨⟨Z254,(R Z7237 u64 64),Z254,Z254⟩,(R (R Z1441 u91 91) u96 96),(R u121 Z2937 121),(R (R Z4893 u78 78) u127 127)⟩,⟨⟨(R u68 Z581 68),Z7492,(R u68 Z581 68),(R u68 Z581 68)⟩,(R Z1813 u103 103),Z3339,(R (R (R Z5493 u91 91) u112 112) u127 127)⟩,⟨(R Z755 u111 111),Z2189,Z3675,(R Z6769 u70 70)⟩,⟨Z1087,(R u47 Z2413 47),(R Z4314 u91 91),Z7004⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14514 ok14514)
