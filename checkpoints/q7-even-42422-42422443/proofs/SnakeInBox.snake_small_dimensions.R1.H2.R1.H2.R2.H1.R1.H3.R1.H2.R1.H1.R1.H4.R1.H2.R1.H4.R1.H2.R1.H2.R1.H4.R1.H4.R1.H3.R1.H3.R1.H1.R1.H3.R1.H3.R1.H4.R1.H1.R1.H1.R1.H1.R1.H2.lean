import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s18576 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 139649520484396) (lf 90117) (lf 90117)) (node (lf 8707655931444491223180) (lf 124807857963078) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 51133398229021) (lf 999907975236288582) (lf 51133398229021) (lf 51133398229021)) (lf 3424565)) (node (node (lf 10403029131) (lf 9297969755648862617644) (lf 10403029131) (lf 10403029131)) (node (lf 103366442524850) (lf 8560081960708442816524) (lf 103366442524850) (lf 103366442524850)) (lf 893027) (lf 3441009)) (node (node (lf 10256777027746147745798) (lf 78071970005006) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1613893) (lf 990882084149297172) (lf 1613893) (lf 1613893)) (lf 132507192074417) (lf 16107233392)) (node (node (lf 127005338427555) (lf 103365099675684) (lf 127005338427555) (lf 127005338427555)) (node (lf 44535523106831) (lf 1153042461221421082) (lf 44535523106831) (lf 44535523106831)) (lf 1153061709118423230) (lf 131948912263173))) (node (node (node (lf 1335435) (lf 138550545711156) (lf 1335435) (lf 1335435)) (node (lf 97318524477583) (lf 1022439175968505948) (lf 97318524477583) (lf 97318524477583)) (lf 140202699579599) (lf 3547567)) (node (node (lf 112711552868493) (lf 9372080995515052818484) (lf 112711552868493) (lf 112711552868493)) (node (lf 1405154423310975000) (lf 747675606019375118) (lf 1405154423310975000) (lf 1405154423310975000)) (lf 1958059) (lf 3539325)) (node (node (lf 12416393367) (lf 15234367508) (lf 12416393367) (lf 12416393367)) (node (lf 8486466154191170060422) (lf 140750239547412) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 811091) (lf 1135001673023848492)) (node (node (lf 11879653543) (lf 1130524463889874982) (lf 11879653543) (lf 11879653543)) (node (lf 62127843434573) (lf 1153025968949411872) (lf 62127843434573) (lf 62127843434573)) (lf 3178761) (lf 11677319196))) (node (node (node (lf 319495) (lf 139651667968076) (lf 319495) (lf 319495)) (node (lf 7583703085) (lf 76971719688204) (lf 7583703085) (lf 7583703085)) (lf 1859779) (lf 3424599)) (node (node (lf 927837190347636870) (lf 9372081009808703979598) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 103916399665325) (lf 846773496498749454) (lf 103916399665325) (lf 103916399665325)) (lf 16980517101) (lf 98965106622492)) (node (node (lf 51129237069845) (lf 1022405086678351898) (lf 51129237069845) (lf 51129237069845)) (node (lf 5302231115) (lf 999902481436360726) (lf 5302231115) (lf 5302231115)) (lf 17248886969) (lf 918833288956182580)) (node (node (lf 11745468587) (lf 1022424879901212728) (lf 11745468587) (lf 11745468587)) (node (lf 14765670596) (lf 140749300170800) (lf 14765670596) (lf 14765670596)) (lf 3195157) (lf 1144013269854748700))) (node (node (node (lf 1253509) (lf 16107044954) (lf 1253509) (lf 1253509)) (node (lf 12550840499) (lf 6789122472035066576908) (lf 12550840499) (lf 12550840499)) (lf 1071984270166999238) (lf 3391845)) (node (node (lf 11879587985) (lf 1022418279878557708) (lf 11879587985) (lf 11879587985)) (node (lf 140200551866543) (lf 828746997589819412) (lf 140200551866543) (lf 140200551866543)) (lf 16175194343) (lf 13825515598)) (node (node (lf 1351717) (lf 124807187529760) (lf 1351717) (lf 1351717)) (node (lf 100344827939109294114947084) (lf 8117360110635189665818) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1711436586065690716) (lf 112159112331340)) (node (node (lf 11068532859376786292748) (lf 124809469460574) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 122060220809414) (lf 17181409368) (lf 122060220809414) (lf 122060220809414)) (lf 3309861) (lf 117653784674332)))) (node (node (node (node (lf 155659) (lf 117659421818926) (lf 155659) (lf 155659)) (node (lf 1433647) (lf 140752723689542) (lf 1433647) (lf 1433647)) (node (lf 2072797) (lf 127550328864848) (lf 2072797) (lf 2072797)) (lf 3326265)) (node (node (lf 11476787339) (lf 1144008871808630828) (lf 11476787339) (lf 11476787339)) (node (lf 12819308723) (lf 999902480765272076) (lf 12819308723) (lf 12819308723)) (lf 909355) (lf 3359091)) (node (node (lf 1253401) (lf 140754333843470) (lf 1253401) (lf 1253401)) (node (lf 13758931139) (lf 990888681219162132) (lf 13758931139) (lf 13758931139)) (lf 1085498367919587504) (lf 17046683653)) (node (node (lf 1384489) (lf 90166597910564) (lf 1384489) (lf 1384489)) (node (lf 100949364644900102929465414) (lf 846766900636844064) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 2105599) (lf 131948912345093))) (node (node (node (lf 1597603) (lf 117660227125306) (lf 1597603) (lf 1597603)) (node (lf 131403519221903) (lf 140752723886174) (lf 131403519221903) (lf 131403519221903)) (lf 17248805025) (lf 3342661)) (node (node (lf 918828891648401540) (lf 1135009369001066554) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12416622761) (lf 140747017977870) (lf 12416622761) (lf 12416622761)) (lf 1663147) (lf 3441023)) (node (node (lf 50029725442059) (lf 127558583386132) (lf 50029725442059) (lf 50029725442059)) (node (lf 5973286983) (lf 120952453791764) (lf 5973286983) (lf 5973286983)) (lf 2056403) (lf 837765197128482862)) (node (node (lf 12416524453) (lf 124807187660848) (lf 12416524453) (lf 12416524453)) (node (lf 12396716465226540187664) (lf 140750106165284) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 3293449) (lf 13825064988))) (node (node (node (lf 1368199) (lf 126457662455886) (lf 1368199) (lf 1368199)) (node (lf 97318524526737) (lf 8117243009348296425484) (lf 97318524526737) (lf 97318524526737)) (lf 107598678076773038304280644) (lf 3277145)) (node (node (lf 5435957263) (lf 1144031961552814166) (lf 5435957263) (lf 5435957263)) (node (lf 103916332548268) (lf 8117459183229922230286) (lf 103916332548268) (lf 103916332548268)) (lf 16980484269) (lf 126452763508764)) (node (node (lf 51129505521677) (lf 1022425977399590938) (lf 51129505521677) (lf 51129505521677)) (node (lf 13758980291) (lf 6493974574551758274586) (lf 13758980291) (lf 13758980291)) (lf 1900728) (lf 1035926879268028468)) (node (node (lf 11745452195) (lf 124806918504504) (lf 11745452195) (lf 11745452195)) (node (lf 1802436) (lf 1153042462697816112) (lf 1802436) (lf 1802436)) (lf 3162391) (lf 927853678659469340))) (node (node (node (lf 1384593) (lf 16107044964) (lf 1384593) (lf 1384593)) (node (lf 1466531) (lf 8117288045344570212364) (lf 1466531) (lf 1466531)) (lf 62129454243941) (lf 3359079)) (node (node (lf 1812127763) (lf 1022425976460066828) (lf 1812127763) (lf 1812127763)) (node (lf 4228325409) (lf 990876586591076372) (lf 4228325409) (lf 4228325409)) (lf 17114718439) (lf 14362402902)) (node (node (lf 88253503491431971867082756) (lf 1022425977802244128) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 121509793800333) (lf 103364428496922) (lf 121509793800333) (lf 121509793800333)) (lf 1153060609606910140) (lf 1135019265209892940)) (node (node (lf 103915728511147) (lf 17181925564) (lf 103915728511147) (lf 103915728511147)) (node (lf 999917328870719638) (lf 140753059151976) (lf 999917328870719638) (lf 999917328870719638)) (lf 3326247) (lf 131948912263196)))) (node (node (node (node (lf 77978150488493595035746308) (lf 131953073193006) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941189316623) (lf 124809468690512) (lf 26941189316623) (lf 26941189316623)) (node (lf 52232909938767) (lf 140752387293272) (lf 52232909938767) (lf 52232909938767)) (lf 3473723)) (node (node (lf 7453250302387237781643) (lf 8855401021365870575662) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12416508055) (lf 990868890010124300) (lf 12416508055) (lf 12416508055)) (lf 1958125) (lf 3187075)) (node (node (lf 5972893719) (lf 124805710135316) (lf 5972893719) (lf 5972893719)) (node (lf 56630687948871) (lf 990893079265738772) (lf 56630687948871) (lf 56630687948871)) (lf 974965) (lf 783720902088310828)) (node (node (lf 7046766631) (lf 1044959919126413348) (lf 7046766631) (lf 7046766631)) (node (lf 113813078204559) (lf 828750298272432160) (lf 113813078204559) (lf 113813078204559)) (lf 17249050865) (lf 139647037456484))) (node (node (node (lf 172037) (lf 131953878499386) (lf 172037) (lf 172037)) (node (lf 8781442908838841073806) (lf 1152999579327774732) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 140752388325536) (lf 3375437)) (node (node (lf 81605370723237347941498886) (lf 8855401038958056620110) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 11585104751532957843482) (lf 846761401870663694) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 7584194637) (lf 1105925)) (node (node (lf 12483518610) (lf 103364160151574) (lf 12483518610) (lf 12483518610)) (node (lf 7047028805) (lf 140752387293204) (lf 7047028805) (lf 7047028805)) (lf 1728691) (lf 95666437832750)) (node (node (lf 15637881001) (lf 1130524464560963632) (lf 15637881001) (lf 15637881001)) (node (lf 6107586627) (lf 140750106181670) (lf 6107586627) (lf 6107586627)) (lf 3260685) (lf 15435874332))) (node (node (node (lf 598057) (lf 14362034262) (lf 598057) (lf 598057)) (node (lf 132503030833297) (lf 6789095450437302304780) (lf 132503030833297) (lf 132503030833297)) (lf 57731273252903) (lf 3440987)) (node (node (lf 3288604689) (lf 1135033558256894052) (lf 3288604689) (lf 3288604689)) (node (lf 138551150149804) (lf 8191345238716696985614) (lf 138551150149804) (lf 138551150149804)) (lf 7584211023) (lf 11543814188)) (node (node (lf 1318945) (lf 1130524463084568602) (lf 1318945) (lf 1318945)) (node (lf 1679437) (lf 720660608680460314) (lf 1679437) (lf 1679437)) (lf 1007675) (lf 1144013270459334708)) (node (node (lf 12550758539) (lf 107764756799556) (lf 12550758539) (lf 12550758539)) (node (lf 52232775720983) (lf 140750240579646) (lf 52232775720983) (lf 52232775720983)) (lf 3326231) (lf 1135019264605519900))) (node (node (node (lf 7379454317793767374980) (lf 138553901154406) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1482805) (lf 846766899294666764) (lf 1482805) (lf 1482805)) (lf 62129454227529) (lf 3342697)) (node (node (lf 14161240211) (lf 1044959917515800588) (lf 14161240211) (lf 14161240211)) (node (lf 175926021652512) (lf 828750296124751892) (lf 175926021652512) (lf 175926021652512)) (lf 17114718383) (lf 1106010)) (node (node (lf 774711505958748292) (lf 1130524463487221792) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 990904631520952460) (lf 8191210137324945391642) (lf 990904631520952460) (lf 990904631520952460)) (lf 69826975096895) (lf 1080977169192976462)) (node (node (lf 97318390243469) (lf 1044959920871243838) (lf 97318390243469) (lf 97318390243469)) (node (lf 189121973256216) (lf 1153042463637340222) (lf 189121973256216) (lf 189121973256216)) (lf 3457325) (lf 1135039055815114780)))) (node (node (node (node (lf 1597573) (lf 117659824472116) (lf 1597573) (lf 1597573)) (node (lf 91277957943850287122169870) (lf 124809468690520) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 1576329145188270158) (lf 3375425)) (node (node (lf 80999653353768227677749252) (lf 9372080992216517935150) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 104465954128022) (lf 8191345237617185357836) (lf 104465954128022) (lf 104465954128022)) (lf 1941675) (lf 3416479)) (node (node (lf 3825475609) (lf 15235252244) (lf 3825475609) (lf 3825475609)) (node (lf 127008023044291) (lf 122058407919636) (lf 127008023044291) (lf 127008023044291)) (lf 1007735) (lf 94566926286892)) (node (node (lf 3825606697) (lf 1022424878693253158) (lf 3825606697) (lf 3825606697)) (node (lf 999912930287337614) (lf 999902482107449376) (lf 999912930287337614) (lf 999912930287337614)) (lf 3416479) (lf 1144040758115811430))) (node (node (node (lf 1351813) (lf 117661435084876) (lf 1351813) (lf 1351813)) (node (lf 1450033) (lf 792710503452540940) (lf 1450033) (lf 1450033)) (lf 843875) (lf 3178833)) (node (node (lf 783705509597364358) (lf 1035941170838798414) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 9224227824150620029098) (lf 846764700405596174) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 7315693613) (lf 1105948)) (node (node (lf 18143888236565) (lf 124804636803094) (lf 18143888236565) (lf 18143888236565)) (node (lf 13490512069) (lf 8117360108436166410262) (lf 13490512069) (lf 13490512069)) (lf 7852564533) (lf 1135002772535476270)) (node (node (lf 3959791659) (lf 140752723509296) (lf 3959791659) (lf 3959791659)) (node (lf 1728659) (lf 990895283926433840) (lf 1728659) (lf 1728659)) (lf 3211535) (lf 1080958476085461020))) (node (node (node (lf 1253511) (lf 138552827412566) (lf 1253511) (lf 1253511)) (node (lf 1080961229026295952) (lf 8117261023746805940236) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 108203214782563297027211302) (lf 3318163)) (node (node (lf 10805715087) (lf 124803965157388) (lf 10805715087) (lf 10805715087)) (node (lf 8523341871) (lf 82469277843476) (lf 8523341871) (lf 8523341871)) (lf 7449927727) (lf 12080685108)) (node (node (lf 2617548835) (lf 1022408385615937568) (lf 2617548835) (lf 2617548835)) (node (lf 44535388872717) (lf 8117306067439661121562) (lf 44535388872717) (lf 44535388872717)) (lf 2072701) (lf 1135009369605242938)) (node (node (lf 59926403915789) (lf 12617277528) (lf 59926403915789) (lf 59926403915789)) (node (lf 103367511432038389123694614) (lf 140750777450566) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3244321) (lf 1035941170838618140))) (node (node (node (lf 5033271307) (lf 139654889193596) (lf 5033271307) (lf 5033271307)) (node (lf 103916265447603) (lf 846773496364531724) (lf 103916265447603) (lf 103916265447603)) (lf 16175145161) (lf 3539307)) (node (node (lf 10182728842672787832836) (lf 1022405085873045518) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 13624713411) (lf 990879885126008852) (lf 13624713411) (lf 13624713411)) (lf 62129454063665) (lf 15435874309)) (node (node (lf 10846892702916925472774) (lf 140754333990944) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1695823) (lf 990876586591518746) (lf 1695823) (lf 1695823)) (lf 14093884496544365527102) (lf 1080981567239487574)) (node (node (lf 130304007577741) (lf 124807723810884) (lf 130304007577741) (lf 130304007577741)) (node (lf 104576584816600607743361050) (lf 1044942872669519940) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3408175) (lf 117659287601196))))) (node (node (node (node (node (lf 155653) (lf 98967723868206) (lf 155653) (lf 155653)) (node (lf 8707709976289488486540) (lf 124807858028614) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 68725718605853) (lf 140750776565830) (lf 68725718605853) (lf 68725718605853)) (lf 3211577)) (node (node (lf 11476770955) (lf 9371756731943835041836) (lf 11476770955) (lf 11476770955)) (node (lf 101167217918116) (lf 1153018271025725452) (lf 101167217918116) (lf 101167217918116)) (lf 893003) (lf 3457393)) (node (node (lf 1252047977019793414) (lf 124804099866638) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 11953832472922519257092) (lf 140748494503956) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 141303419314353) (lf 16912449541)) (node (node (lf 15503515811) (lf 124807187562532) (lf 15503515811) (lf 15503515811)) (node (lf 52232238784527) (lf 1153043560733065242) (lf 52232238784527) (lf 52232238784527)) (lf 1148555359906676926) (lf 131950321729626))) (node (node (node (lf 1597579) (lf 139650057355316) (lf 1597579) (lf 1597579)) (node (lf 131403519221927) (lf 1130525567025397852) (lf 131403519221927) (lf 131403519221927)) (lf 139652943757518) (lf 3178821)) (node (node (lf 774698310208405636) (lf 9298086856935755857978) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1515701) (lf 103363622633486) (lf 1515701) (lf 1515701)) (lf 1859787) (lf 3359103)) (node (node (lf 12416458905) (lf 15234433044) (lf 12416458905) (lf 12416458905)) (node (lf 8486466157489772093574) (lf 990900775847247892) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 811059) (lf 1144008872278605868)) (node (node (lf 12416524455) (lf 1044959919260631078) (lf 12416524455) (lf 12416524455)) (node (lf 62127843434569) (lf 1153043561135718432) (lf 62127843434569) (lf 62127843434569)) (lf 3211529) (lf 12080021532))) (node (node (node (lf 581639) (lf 117661569302606) (lf 581639) (lf 581639)) (node (lf 7583703081) (lf 990868890009632780) (lf 7583703081) (lf 7583703081)) (lf 1859747) (lf 3178841)) (node (node (lf 1187857) (lf 1080981565830021206) (lf 1187857) (lf 1187857)) (node (lf 139100906021045) (lf 1153018271159943182) (lf 139100906021045) (lf 139100906021045)) (lf 16175177933) (lf 112159112134684)) (node (node (lf 51129237069837) (lf 103364428587034) (lf 51129237069837) (lf 51129237069837)) (node (lf 6107537483) (lf 140750106050582) (lf 6107537483) (lf 6107537483)) (lf 2097384) (lf 963869285229969460)) (node (node (lf 11611234467) (lf 1022425979412856888) (lf 11611234467) (lf 11611234467)) (node (lf 1802450) (lf 990888681219489840) (lf 1802450) (lf 1802450)) (lf 3227925) (lf 102260621656092))) (node (node (node (lf 1384581) (lf 16912449626) (lf 1384581) (lf 1384581)) (node (lf 12148170915) (lf 846764700271378444) (lf 12148170915) (lf 12148170915)) (lf 1071984270166999206) (lf 3424613)) (node (node (lf 1204243) (lf 103363489062924) (lf 1204243) (lf 1204243)) (node (lf 17114325167) (lf 103364427989012) (lf 17114325167) (lf 17114325167)) (lf 17114734831) (lf 13825531982)) (node (node (lf 55528894275619) (lf 138001327063072) (lf 55528894275619) (lf 55528894275619)) (node (lf 100344827939107644646129676) (lf 1153018271965249562) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 14020088513050675347548) (lf 1035940073407561804)) (node (node (lf 11068532857727317475340) (lf 127555966140515) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 122060220809366) (lf 1044956072446328924) (lf 122060220809366) (lf 122060220809366)) (lf 3162407) (lf 1080981565829988380)))) (node (node (node (node (lf 548875) (lf 11677679662) (lf 548875) (lf 548875)) (node (lf 26941189349415) (lf 140754334302278) (lf 26941189349415) (lf 26941189349415)) (node (lf 16980353229) (lf 999920069864292432) (lf 16980353229) (lf 16980353229)) (lf 3359035)) (node (node (lf 13624270987) (lf 9372080991117006307372) (lf 13624270987) (lf 13624270987)) (node (lf 12416606359) (lf 140750105968652) (lf 12416606359) (lf 12416606359)) (lf 811051) (lf 3424627)) (node (node (lf 1677910037) (lf 124804904730644) (lf 1677910037) (lf 1677910037)) (node (lf 13758963909) (lf 999895880608120852) (lf 13758963909) (lf 13758963909)) (lf 1153054011731837104) (lf 17046741118)) (node (node (lf 2751782949) (lf 124805576327204) (lf 2751782949) (lf 2751782949)) (node (lf 100949364581849158054887438) (lf 1153011675298037792) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (lf 17249067249) (lf 131950321729636))) (node (node (node (lf 7158066364012550996100) (lf 12482986042) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 105015105872015) (lf 6124958620587021942796) (lf 105015105872015) (lf 105015105872015)) (lf 17248788641) (lf 3162439)) (node (node (lf 1171471) (lf 8855365009061525962828) (lf 1171471) (lf 1171471)) (node (lf 1531963) (lf 7305586271203111387150) (lf 1531963) (lf 1531963)) (lf 9224444023323630321834) (lf 3473791)) (node (node (lf 50031738724379) (lf 1022401787874983958) (lf 50031738724379) (lf 50031738724379)) (node (lf 7047028807) (lf 127550328864788) (lf 7047028807) (lf 7047028807)) (lf 2056371) (lf 918829990421299246)) (node (node (lf 15637749925) (lf 1022424879364341808) (lf 15637749925) (lf 15637749925)) (node (lf 12396716465226405969936) (lf 1153025969217847332) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 3326217) (lf 14362001436))) (node (node (node (lf 1630343) (lf 131955220676686) (lf 1630343) (lf 1630343)) (node (lf 132503030849709) (lf 1153003977374351372) (lf 132503030849709) (lf 132503030849709)) (lf 107598678076773038304280612) (lf 3342681)) (node (node (lf 2214731789) (lf 9372081014206750490710) (lf 2214731789) (lf 2214731789)) (node (lf 1135011022429913260) (lf 1153030365788028942) (lf 1135011022429913260) (lf 1135011022429913260)) (lf 15906480301) (lf 131948911755269)) (node (node (lf 51129237020685) (lf 124804905173018) (lf 51129237020685) (lf 51129237020685)) (node (lf 13758980235) (lf 6789122479731647971354) (lf 13758980235) (lf 13758980235)) (lf 1024123) (lf 1080962875541815348)) (node (node (lf 12550791339) (lf 1044959920468590648) (lf 12550791339) (lf 12550791339)) (node (lf 1761367) (lf 1153043562209460272) (lf 1761367) (lf 1761367)) (lf 3211543) (lf 112156226453532))) (node (node (node (lf 1646737) (lf 16912449636) (lf 1646737) (lf 1646737)) (node (lf 1466515) (lf 8191075021639542636556) (lf 1466515) (lf 1466515)) (lf 57731273498665) (lf 3424615)) (node (node (lf 10403111059) (lf 124803965648908) (lf 10403111059) (lf 10403111059)) (node (lf 4228259873) (lf 999883785980035092) (lf 4228259873) (lf 4228259873)) (lf 16040911055) (lf 737285)) (node (node (lf 88255274414891845003001860) (lf 124805307826208) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 130305886822541) (lf 990895282450038810) (lf 130305886822541) (lf 130305886822541)) (lf 1153060609606779068) (lf 1144026464464650316)) (node (node (lf 97318390292621) (lf 1022424880303865918) (lf 97318390292621) (lf 97318390292621)) (node (lf 1549287205854838808) (lf 1153029269497610302) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 3375405) (lf 138546787336220)))) (node (node (node (node (lf 1138821) (lf 138550143057966) (lf 1138821) (lf 1138821)) (node (lf 34637904994319) (lf 127558583386192) (lf 34637904994319) (lf 34637904994319)) (node (lf 69825364451415) (lf 1153043565162250332) (lf 69825364451415) (lf 69825364451415)) (lf 3506491)) (node (node (lf 1155085) (lf 95664223240238) (lf 1155085) (lf 1155085)) (node (lf 12819259543) (lf 140746884251660) (lf 12819259543) (lf 12819259543)) (lf 1941731) (lf 3219847)) (node (node (lf 2214797333) (lf 124806381305876) (lf 2214797333) (lf 2214797333)) (node (lf 98530627489893313900199942) (lf 12617121812) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 958563) (lf 837764097616855084)) (node (node (lf 3288670245) (lf 1022413883576811558) (lf 3288670245) (lf 3288670245)) (node (lf 131406606491847) (lf 103364831084576) (lf 131406606491847) (lf 131406606491847)) (lf 2105585) (lf 1080990363332509798))) (node (node (node (lf 303109) (lf 138550948364346) (lf 303109) (lf 303109)) (node (lf 8781505959783715651726) (lf 675616911396077580) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 17181687968) (lf 3457357)) (node (node (lf 9961593105863934074886) (lf 9298122896727891165262) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 11585104749883086422042) (lf 7010456380421731205134) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 7584194605) (lf 138547391594503)) (node (node (lf 12483518602) (lf 1022424877619511318) (lf 12483518602) (lf 12483518602)) (node (lf 5973352521) (lf 140753058463764) (lf 5973352521) (lf 5973352521)) (lf 137454121795762) (lf 95666437914670)) (node (node (lf 1400875) (lf 1022439173015715888) (lf 1400875) (lf 1400875)) (node (lf 6107586579) (lf 1153022671488221232) (lf 6107586579) (lf 6107586579)) (lf 3293453) (lf 16107044892))) (node (node (node (lf 79791760605869320014184452) (lf 14362116182) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 797232803100295312) (lf 846761401736445964) (lf 797232803100295312) (lf 797232803100295312)) (lf 108203214782563847118798918) (lf 3473755)) (node (node (lf 5436088337) (lf 1144040757645852772) (lf 5436088337) (lf 5436088337)) (node (lf 1564735) (lf 1153042460416114702) (lf 1564735) (lf 1564735)) (lf 7584210991) (lf 11677319173)) (node (node (lf 2214830097) (lf 1022439171539320858) (lf 2214830097) (lf 2214830097)) (node (lf 44535388921869) (lf 8117288053041151606810) (lf 44535388921869) (lf 44535388921869)) (lf 2072827) (lf 918836587491065914)) (node (node (lf 6862972516324592599178) (lf 124807724630084) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 48934106488855) (lf 140750643232836) (lf 48934106488855) (lf 48934106488855)) (lf 3490077) (lf 1144026463994478620))) (node (node (node (lf 1138699) (lf 139653412798566) (lf 1138699) (lf 1138699)) (node (lf 31339638464533) (lf 1153011673955860492) (lf 31339638464533) (lf 31339638464533)) (lf 62129454227497) (lf 3359083)) (node (node (lf 945853788618670227) (lf 140752723214348) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 175926021586976) (lf 103364830691348) (lf 175926021586976) (lf 175926021586976)) (lf 16040714415) (lf 819205)) (node (node (lf 810740302977712260) (lf 1022439171941974048) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1062962225558880396) (lf 1153025968546758682) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 14093884496544902529118) (lf 117656670388310)) (node (node (lf 130304007577765) (lf 140752723623998) (lf 130304007577765) (lf 130304007577765)) (node (lf 104576584825608357357961290) (lf 1153049060707205182) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3506477) (lf 1144046255204073500)))) (node (node (node (node (lf 1138823) (lf 12080332852) (lf 1138823) (lf 1138823)) (node (lf 105015240155307) (lf 127558583386200) (lf 105015240155307) (lf 105015240155307)) (lf 14967038159) (lf 3408193)) (node (node (lf 81000833945388945089052676) (lf 9298086853637220974644) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 101167016493206) (lf 1153042460281896972) (lf 101167016493206) (lf 101167016493206)) (lf 1958115) (lf 3441021)) (node (node (lf 5972959257) (lf 124807723646996) (lf 5972959257) (lf 5972959257)) (node (lf 127008023109831) (lf 127555966140436) (lf 127008023109831) (lf 127008023109831)) (lf 974947) (lf 1035922481221517356)) (node (node (lf 7046832169) (lf 1022425978204897318) (lf 7046832169) (lf 7046832169)) (node (lf 1071970524325265550) (lf 1044938478381236256) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 3514795) (lf 1135039056419192944))) (node (node (node (lf 1613957) (lf 13690945612) (lf 1613957) (lf 1613957)) (node (lf 3288719405) (lf 828739301008375820) (lf 3288719405) (lf 3288719405)) (lf 811075) (lf 3211601)) (node (node (lf 927820697673220230) (lf 1135020364117344334) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 9224227824150620029082) (lf 8117288046444081840142) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 8389501005) (lf 95666437472284)) (node (node (lf 18143888236557) (lf 1022439171270885398) (lf 18143888236557) (lf 18143888236557)) (node (lf 15638012103) (lf 1153018271696814102) (lf 15638012103) (lf 15638012103)) (lf 8523800679) (lf 1144009971790233646)) (node (node (lf 3959808043) (lf 140754334122032) (lf 3959808043) (lf 3959808043)) (node (lf 14430134467) (lf 140750106263600) (lf 14430134467) (lf 14430134467)) (lf 3244303) (lf 1144008871808172060))) (node (node (node (lf 1384583) (lf 139652339056726) (lf 1384583) (lf 1384583)) (node (lf 1080961228892078224) (lf 8191048000041778364428) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 131407277777095) (lf 3342687)) (node (node (lf 11879456911) (lf 1022405085738827788) (lf 11879456911) (lf 11879456911)) (node (lf 69823216705583) (lf 990874387567788052) (lf 69823216705583) (lf 69823216705583)) (lf 8523735119) (lf 12483354682)) (node (node (lf 11208532131) (lf 1022413883174158368) (lf 11208532131) (lf 11208532131)) (node (lf 51132727140365) (lf 1153011674895384602) (lf 51132727140365) (lf 51132727140365)) (lf 14020088513050675347548) (lf 963882479369502796)) (node (node (lf 11068262641749675245580) (lf 120958896332892) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 122609976631447) (lf 120958896275536) (lf 122609976631447) (lf 122609976631447)) (lf 3277089) (lf 1080977167783411740))) (node (node (node (lf 1812062219) (lf 7895990184446622285868) (lf 1812062219) (lf 1812062219)) (node (lf 101716973740197) (lf 7231916387398939181068) (lf 101716973740197) (lf 101716973740197)) (lf 16175145129) (lf 3285391)) (node (node (lf 10182836929063844724740) (lf 1022407284896333838) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 13624729795) (lf 999887084514967572) (lf 13624729795) (lf 13624729795)) (lf 13577312605488510992464) (lf 15436128358)) (node (node (lf 10847144904496058220550) (lf 1022408385884373028) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 52232238784587) (lf 140747823775770) (lf 52232238784587) (lf 52232238784587)) (lf 115457101795695841518534718) (lf 1135024762768031830)) (node (node (lf 103915460010125) (lf 1044959921273897028) (lf 103915460010125) (lf 103915460010125)) (node (lf 104576584825607806998102042) (lf 1153043563551637572) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3457327) (lf 11543461932))))) (node (node (node (node (node (lf 548869) (lf 102266258800686) (lf 548869) (lf 548869)) (node (lf 8707709974640019669132) (lf 1022439174492110918) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 68725718491165) (lf 8191345269503022563398) (lf 68725718491165) (lf 68725718491165)) (lf 3277113)) (node (node (lf 13624254603) (lf 9371783753541599313964) (lf 13624254603) (lf 13624254603)) (node (lf 103366241173668) (lf 8117396131735627300876) (lf 103366241173668) (lf 103366241173668)) (lf 892971) (lf 3482023)) (node (node (lf 14429642899) (lf 1130524462279262222) (lf 14429642899) (lf 14429642899)) (node (lf 11953940559313576148996) (lf 855775192826560532) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 1153054011731837160) (lf 16912523388)) (node (node (lf 15503581351) (lf 1022424878559035428) (lf 15503581351) (lf 15503581351)) (node (lf 52232104534031) (lf 1153049058291286042) (lf 52232104534031) (lf 52232104534031)) (lf 17249067261) (lf 138547391594586))) (node (node (node (lf 1335443) (lf 112162668904506) (lf 1335443) (lf 1335443)) (node (lf 105015240155279) (lf 140754334482524) (lf 105015240155279) (lf 105015240155279)) (lf 17248805085) (lf 3227973)) (node (node (lf 918813498284261508) (lf 9298122885732774887482) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1515689) (lf 855761998686879758) (lf 1515689) (lf 1515689)) (lf 1859755) (lf 3383707)) (node (node (lf 1269787) (lf 138003473989652) (lf 1269787) (lf 1269787)) (node (lf 1646665) (lf 120952453726228) (lf 1646665) (lf 1646665)) (lf 679987) (lf 1144008872412823596)) (node (node (lf 15637749927) (lf 1022418282294476848) (lf 15637749927) (lf 15637749927)) (node (lf 62127843434513) (lf 846773497975144484) (lf 62127843434513) (lf 62127843434513)) (lf 3227913) (lf 12482723868))) (node (node (node (lf 1171591) (lf 13825163342) (lf 1171591) (lf 1171591)) (node (lf 7583703057) (lf 999876089398591500) (lf 7583703057) (lf 7583703057)) (lf 57731139018789) (lf 3211609)) (node (node (lf 1140973581) (lf 1135024762163773526) (lf 1140973581) (lf 1140973581)) (node (lf 139100906021037) (lf 140750105985038) (lf 139100906021037) (lf 139100906021037)) (lf 16175177901) (lf 6711115781)) (node (node (lf 18143888187405) (lf 138001327013914) (lf 18143888187405) (lf 18143888187405)) (node (lf 6107553867) (lf 891795194960723990) (lf 6107553867) (lf 6107553867)) (lf 17181769912) (lf 98964972716084)) (node (node (lf 12550774955) (lf 101161714188344) (lf 12550774955) (lf 12550774955)) (node (lf 1720516) (lf 140749300236336) (lf 1720516) (lf 1720516)) (lf 3277077) (lf 1135009369000722460))) (node (node (node (lf 1646725) (lf 17046683738) (lf 1646725) (lf 1646725)) (node (lf 12148170899) (lf 720652911562194956) (lf 12148170899) (lf 12148170899)) (lf 1071983720075411622) (lf 3457381)) (node (node (lf 1543675923) (lf 124807187365900) (lf 1543675923) (lf 1543675923)) (node (lf 139650796044462) (lf 84667764260884) (lf 139650796044462) (lf 139650796044462)) (lf 16175194319) (lf 14362386518)) (node (node (lf 55528894308389) (lf 1022421579755667488) (lf 55528894308389) (lf 55528894308389)) (node (lf 112713566560397) (lf 8117396139432208695322) (lf 112713566560397) (lf 112713566560397)) (lf 141304224522429) (lf 1080976068271767557)) (node (node (lf 11068532859376786243596) (lf 127558584074344) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 118211594469526) (lf 140752253845596) (lf 118211594469526) (lf 118211594469526)) (lf 3211559) (lf 1135024762163740700)))) (node (node (node (node (lf 286739) (lf 11677761582) (lf 286739) (lf 286739)) (node (lf 26941189349391) (lf 15234433104) (lf 26941189349391) (lf 26941189349391)) (node (lf 16980353229) (lf 140752253059152) (lf 16980353229) (lf 16980353229)) (lf 3391803)) (node (node (lf 11476885643) (lf 9371756733043346669614) (lf 11476885643) (lf 11476885643)) (node (lf 12819308711) (lf 1153025967607234572) (lf 12819308711) (lf 12819308711)) (lf 614443) (lf 3252619)) (node (node (lf 2214797335) (lf 124805307432980) (lf 2214797335) (lf 2214797335)) (node (lf 918844288368394372) (lf 140749299908628) (lf 918844288368394372) (lf 918844288368394372)) (lf 1153054011731804336) (lf 17046683655)) (node (node (lf 3288670247) (lf 1130524463755657252) (lf 3288670247) (lf 3288670247)) (node (lf 100949364644899552838074382) (lf 846773497706709024) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 17249050865) (lf 138547391594596))) (node (node (node (lf 1089541) (lf 12483067962) (lf 1089541) (lf 1089541)) (node (lf 7010555477762724118670) (lf 7010402336126691033100) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 17181688028) (lf 3260743)) (node (node (lf 9961448974183116652550) (lf 963883576666538062) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 11585104751532957909034) (lf 1153003977508569102) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 7584194661) (lf 3506559)) (node (node (lf 102264984453258) (lf 1022405086409916438) (lf 102264984453258) (lf 102264984453258)) (node (lf 5436416069) (lf 999920069864292372) (lf 5436416069) (lf 5436416069)) (lf 1859795) (lf 927837189676056622)) (node (node (lf 12416589993) (lf 124806381568048) (lf 12416589993) (lf 12416589993)) (node (lf 1728595) (lf 1153018272770555942) (lf 1728595) (lf 1728595)) (lf 3195149) (lf 737308))) (node (node (node (lf 335889) (lf 138552290541646) (lf 335889) (lf 335889)) (node (lf 132503030849681) (lf 5903651734897633214476) (lf 132503030849681) (lf 132503030849681)) (lf 107598382910851810972958756) (lf 3359067)) (node (node (lf 3288473613) (lf 138546787418202) (lf 3288473613) (lf 3288473613)) (node (lf 138551150198964) (lf 990869989521752078) (lf 138551150198964) (lf 138551150198964)) (lf 7584211047) (lf 138547391594524)) (node (node (lf 10478164982626875817996) (lf 137999044706330) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 13893198019) (lf 846764701210902554) (lf 13893198019) (lf 13893198019)) (lf 1040507) (lf 1135006071070359604)) (node (node (lf 11745452171) (lf 140752723574840) (lf 11745452171) (lf 11745452171)) (node (lf 52232775721043) (lf 140750106329144) (lf 52232775721043) (lf 52232775721043)) (lf 3227927) (lf 112156897542172))) (node (node (node (lf 1384601) (lf 17046683748) (lf 1384601) (lf 1384601)) (node (lf 12550824099) (lf 1153009474932572172) (lf 12550824099) (lf 12550824099)) (lf 62129454243913) (lf 3457383)) (node (node (lf 12013723795) (lf 124803965714444) (lf 12013723795) (lf 12013723795)) (node (lf 3825606689) (lf 140747823333396) (lf 3825606689) (lf 3825606689)) (lf 16040911023) (lf 1089626)) (node (node (lf 99517413499043) (lf 124805307891744) (lf 99517413499043) (lf 99517413499043)) (node (lf 130306960629901) (lf 1044938477978583066) (lf 130306960629901) (lf 130306960629901)) (lf 1139548160517701820) (lf 963883579015348302)) (node (node (lf 103915460059277) (lf 104460249071678) (lf 103915460059277) (lf 103915460059277)) (node (lf 1549287205854838808) (lf 999903577189777470) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 3391789) (lf 139646433181724)))) (node (node (node (node (lf 1204357) (lf 139649654702126) (lf 1204357) (lf 1204357)) (node (lf 34637770711055) (lf 17181728848) (lf 34637770711055) (lf 34637770711055)) (node (lf 69825364451407) (lf 1153049062720471132) (lf 69825364451407) (lf 69825364451407)) (lf 3522875)) (node (node (lf 42333143932939) (lf 1135002771931299886) (lf 42333143932939) (lf 42333143932939)) (node (lf 12819161239) (lf 990868890010189836) (lf 12819161239) (lf 12819161239)) (lf 2056429) (lf 3375485)) (node (node (lf 3825410069) (lf 124806918242324) (lf 3825410069) (lf 3825410069)) (node (lf 98531217785703672605851654) (lf 12617187348) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 958547) (lf 918828890909671468)) (node (node (lf 3825541157) (lf 1022418281623388198) (lf 3825541157) (lf 3825541157)) (node (lf 122609439662223) (lf 103364831150112) (lf 122609439662223) (lf 122609439662223)) (lf 3195139) (lf 1135033558861054054))) (node (node (node (lf 565253) (lf 139650460008506) (lf 565253) (lf 565253)) (node (lf 8781505959783715618958) (lf 693631310173995020) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 17181671584) (lf 3490125)) (node (node (lf 113811198713999) (lf 1080977167783510094) (lf 113811198713999) (lf 113811198713999)) (node (lf 105016045559963) (lf 8117261024846317568014) (lf 105016045559963) (lf 105016045559963)) (lf 8389501029) (lf 139646903238663)) (node (node (lf 102264984453258) (lf 1022425977131155478) (lf 102264984453258) (lf 102264984453258)) (node (lf 7047094345) (lf 8117261029244364079126) (lf 7047094345) (lf 7047094345)) (lf 8389566565) (lf 1035923580733145134)) (node (node (lf 3154485291) (lf 1044959919931719728) (lf 3154485291) (lf 3154485291)) (node (lf 1761491) (lf 891816092124102704) (lf 1761491) (lf 1761491)) (lf 3326221) (lf 16912449564))) (node (node (node (lf 1106053) (lf 126458199326806) (lf 1106053) (lf 1106053)) (node (lf 1080961229026328744) (lf 693631313797922828) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 108203214782563847118798886) (lf 3490139)) (node (node (lf 5436219409) (lf 1144052852273938532) (lf 5436219409) (lf 5436219409)) (node (lf 4228341807) (lf 1153043559927758862) (lf 4228341807) (lf 4228341807)) (lf 8523735143) (lf 11678031918)) (node (node (lf 1297054836503805968) (lf 1044959918455324698) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 42336231399437) (lf 8191075029336124031002) (lf 42336231399437) (lf 42336231399437)) (lf 2089211) (lf 102263507681338)) (node (node (lf 1417261) (lf 108864268427334) (lf 1417261) (lf 1417261)) (node (lf 52232641372183) (lf 108864268337222) (lf 52232641372183) (lf 52232641372183)) (lf 3178785) (lf 113255738097692))) (node (node (node (lf 1006739467) (lf 138554572243056) (lf 1006739467) (lf 1006739467)) (node (lf 11363716797751741530148) (lf 7010510422517748121612) (lf 11363716797751741530148) (lf 11363716797751741530148)) (lf 13282128667113555558440) (lf 3391851)) (node (node (lf 29139004465171) (lf 140754333827084) (lf 29139004465171) (lf 29139004465171)) (node (lf 4765294659) (lf 87966299193364) (lf 4765294659) (lf 4765294659)) (lf 1974385) (lf 1089636)) (node (node (lf 810742502202318980) (lf 1044959918857977888) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1062970472097464460) (lf 8117459189826991996954) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 14093884496544902529086) (lf 117656670470230)) (node (node (lf 103915728511117) (lf 1022425980218163268) (lf 103915728511117) (lf 103915728511117)) (node (lf 104576584825608357357961242) (lf 107758045757508) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3522861) (lf 95669054717996)))) (node (node (node (node (lf 1204359) (lf 12080414772) (lf 1204359) (lf 1204359)) (node (lf 97318524510351) (lf 17181728856) (lf 97318524510351) (lf 97318524510351)) (lf 17114587351) (lf 3473729)) (node (node (lf 81000834017446539126980612) (lf 1135006070466183220) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 104465551376534) (lf 1153043559793541132) (lf 104465551376534) (lf 104465551376534)) (lf 2056431) (lf 3473789)) (node (node (lf 5973155865) (lf 124807857881108) (lf 5973155865) (lf 5973155865)) (node (lf 7896134315035445444742) (lf 17181409300) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 974931) (lf 1080958477495304236)) (node (node (lf 7046897705) (lf 91266109538342) (lf 7046897705) (lf 7046897705)) (node (lf 1071978770998050958) (lf 140750106132512) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 3547567) (lf 1144052852743716988))) (node (node (node (lf 122887) (lf 126457528238156) (lf 122887) (lf 122887)) (node (lf 62125695688749) (lf 103363488415756) (lf 62125695688749) (lf 62125695688749)) (lf 811043) (lf 3244369)) (node (node (lf 7600842263877932630150) (lf 1144027563506303054) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 9224218816401005428890) (lf 747675608838094862) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 8389500973) (lf 95666571690012)) (node (node (lf 51129505521691) (lf 1044959918186889238) (lf 51129505521691) (lf 51129505521691)) (node (lf 15638012101) (lf 891816090379272214) (lf 15638012101) (lf 15638012101)) (lf 8523800663) (lf 1144009971924451374)) (node (node (lf 3959775267) (lf 103366441852984) (lf 3959775267) (lf 3959775267)) (node (lf 14430134419) (lf 1153029268558086192) (lf 14430134419) (lf 14430134419)) (lf 3260687) (lf 98962086723612))) (node (node (node (lf 1646727) (lf 819290) (lf 1646727) (lf 1646727)) (node (lf 3959857203) (lf 1153006176397639692) (lf 3959857203) (lf 3959857203)) (lf 131407277777063) (lf 3514795)) (node (node (lf 10805715085) (lf 1022407284762116108) (lf 10805715085) (lf 10805715085)) (node (lf 12819325103) (lf 720660604922314772) (lf 12819325103) (lf 12819325103)) (lf 8523735087) (lf 13691314252)) (node (node (lf 12013838499) (lf 1022418281220735008) (lf 12013838499) (lf 12013838499)) (node (lf 51132458639373) (lf 7010510430214329516058) (lf 51132458639373) (lf 51132458639373)) (lf 1711436586065756268) (lf 112159112249420)) (node (node (lf 11068532859376786292772) (lf 138003474776156) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 118211661586583) (lf 17181409360) (lf 118211661586583) (lf 118211661586583)) (lf 3178789) (lf 1135020364117164060))) (node (node (node (lf 5033287691) (lf 9371729710346070769708) (lf 5033287691) (lf 5033287691)) (node (lf 103915996995749) (lf 792710506137124876) (lf 103915996995749) (lf 103915996995749)) (lf 1080992019110232232) (lf 3375473)) (node (node (lf 10182836931263069331460) (lf 103363623280654) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 14161600707) (lf 140748226035732) (lf 14161600707) (lf 14161600707)) (lf 13577312605488510992432) (lf 15436144742)) (node (node (lf 10847144907794593103878) (lf 1022413883442593828) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535523139599) (lf 990876586591584282) (lf 44535523139599) (lf 44535523139599)) (lf 1153061709118554334) (lf 6711623685)) (node (node (lf 6936768500368374268044) (lf 140752723673156) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1810525) (lf 108857557385286) (lf 1810525) (lf 1810525)) (lf 3309873) (lf 126455380754476))))) (node (node (node (node (node (lf 90119) (lf 113261375242286) (lf 90119) (lf 90119)) (node (lf 8707709976289488437388) (lf 1044959921408114758) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1810637) (lf 1153043563685855302) (lf 1810637) (lf 1810637)) (lf 3309881)) (node (node (lf 10403045515) (lf 8855401020266358947884) (lf 10403045515) (lf 10403045515)) (node (lf 103366442524836) (lf 990895281510514700) (lf 103366442524836) (lf 103366442524836)) (lf 909387) (lf 3539313)) (node (node (lf 963853893275631750) (lf 1044959917650018318) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 11953940561512800755716) (lf 103365904564244) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 9445818464107210014896) (lf 16912539772)) (node (node (lf 8486285992611741450374) (lf 1022425978070679588) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 52232104501263) (lf 6493992592248802672672) (lf 52232104501263) (lf 52232104501263)) (lf 17249067249) (lf 126452763508836))) (node (node (node (lf 1597587) (lf 113262180548666) (lf 1597587) (lf 1597587)) (node (lf 131404458762415) (lf 1044959923018727518) (lf 131404458762415) (lf 131404458762415)) (lf 14967087265) (lf 3293509)) (node (node (lf 918828891447050372) (lf 102261293006906) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1515673) (lf 990869989521260558) (lf 1515673) (lf 1515673)) (lf 2056395) (lf 3408255)) (node (node (lf 32437539397643) (lf 124809468690452) (lf 32437539397643) (lf 32437539397643)) (node (lf 5436416071) (lf 17180524564) (lf 5436416071) (lf 5436416071)) (lf 111830139851395718072385586) (lf 810743599364210734)) (node (node (lf 11879653541) (lf 103365904982064) (lf 11879653541) (lf 11879653541)) (node (lf 12396576851988690042896) (lf 1153018272636338212) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3260681) (lf 13690830876))) (node (node (node (lf 1237127) (lf 13825245262) (lf 1237127) (lf 1237127)) (node (lf 91882494582086001678942224) (lf 140746883760140) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 59930162274341) (lf 3227993)) (node (node (lf 2214731791) (lf 1135024762163855446) (lf 2214731791) (lf 2214731791)) (node (lf 139100905971885) (lf 891790797451083790) (lf 139100905971885) (lf 139100905971885)) (lf 16980484301) (lf 8926298140)) (node (node (lf 51129505521685) (lf 1022424877887946778) (lf 51129505521685) (lf 51129505521685)) (node (lf 13893214411) (lf 1153043560464629782) (lf 13893214411) (lf 13893214411)) (lf 2097336) (lf 98964972798004)) (node (node (lf 11611234443) (lf 124806918438968) (lf 11611234443) (lf 11611234443)) (node (lf 14765670596) (lf 8191345257408394657840) (lf 14765670596) (lf 14765670596)) (lf 3326229) (lf 1144016568389681180))) (node (node (node (lf 1253521) (lf 15435874404) (lf 1253521) (lf 1253521)) (node (lf 1532083) (lf 720652912099065868) (lf 1532083) (lf 1532083)) (lf 1908841) (lf 3506533)) (node (node (lf 1812111379) (lf 1022424876948422668) (lf 1812111379) (lf 1812111379)) (node (lf 4228325425) (lf 84668301131796) (lf 4228325425) (lf 4228325425)) (lf 16175194287) (lf 14362001415)) (node (node (lf 55528894341157) (lf 1022424878290599968) (lf 55528894341157) (lf 55528894341157)) (node (lf 121509793849485) (lf 103364428431386) (lf 121509793849485) (lf 121509793849485)) (lf 1153060609606910172) (lf 1080976069681348684)) (node (node (lf 97318390292645) (lf 17181728956) (lf 97318390292645) (lf 97318390292645)) (node (lf 122060220711062) (lf 140752388063326) (lf 122060220711062) (lf 122060220711062)) (lf 3309863) (lf 1144031961552699420)))) (node (node (node (node (lf 548883) (lf 126455514972206) (lf 548883) (lf 548883)) (node (lf 34637904994343) (lf 138003473989712) (lf 34637904994343) (lf 34637904994343)) (node (lf 1826911) (lf 140752387293264) (lf 1826911) (lf 1826911)) (lf 3440955)) (node (node (lf 13624369291) (lf 918829988206706734) (lf 13624369291) (lf 13624369291)) (node (lf 12819308695) (lf 8117459182130410602508) (lf 12819308695) (lf 12819308695)) (lf 109412288176133264657432618) (lf 3449251)) (node (node (lf 3825410071) (lf 124805575901204) (lf 3825410071) (lf 3825410071)) (node (lf 1630279) (lf 101160975794196) (lf 1630279) (lf 1630279)) (lf 1153054011597586608) (lf 17046757502)) (node (node (lf 3825541159) (lf 1022439172210409508) (lf 3825541159) (lf 3825541159)) (node (lf 122609439695047) (lf 1153018272367902752) (lf 122609439695047) (lf 122609439695047)) (lf 2105597) (lf 139646903238756))) (node (node (node (lf 106501) (lf 126456320278586) (lf 106501) (lf 106501)) (node (lf 8781505959783715651750) (lf 8117206980551277395980) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 14899970208) (lf 3342663)) (node (node (lf 9961593089371192508422) (lf 8486466157483194499150) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 11585104751532957909018) (lf 6125012664882062114830) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 8389533805) (lf 3539327)) (node (node (lf 10403070090) (lf 1022407285433204758) (lf 10403070090) (lf 10403070090)) (node (lf 5973286981) (lf 140752253059092) (lf 5973286981) (lf 5973286981)) (lf 1859763) (lf 963865986695086126)) (node (node (lf 15637815465) (lf 124806381633584) (lf 15637815465) (lf 15637815465)) (node (lf 6107619411) (lf 1153022670817132582) (lf 6107619411) (lf 6107619411)) (lf 3244301) (lf 819228))) (node (node (node (lf 335897) (lf 139651802185806) (lf 335897) (lf 335897)) (node (lf 132503030833321) (lf 6493947545257412608012) (lf 132503030833321) (lf 132503030833321)) (lf 107598678076771388835266596) (lf 3391835)) (node (node (lf 5435957261) (lf 1135033558256894042) (lf 5435957261) (lf 5435957261)) (node (lf 138551150198956) (lf 140747018469390) (lf 138551150198956) (lf 138551150198956)) (lf 8523751535) (lf 11543085061)) (node (node (lf 10478164982626875768844) (lf 124804905238554) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 13893197963) (lf 720660608143589402) (lf 13893197963) (lf 13893197963)) (lf 1007707) (lf 1144013270325116980)) (node (node (lf 12550758563) (lf 104466221916222) (lf 12550758563) (lf 12550758563)) (node (lf 52232775721031) (lf 999903583498125374) (lf 52232775721031) (lf 52232775721031)) (lf 3277079) (lf 1080976068271767580))) (node (node (node (lf 1646745) (lf 131956831289446) (lf 1646745) (lf 1646745)) (node (lf 12550824083) (lf 6493992581253686394892) (lf 12550824083) (lf 12550824083)) (lf 62129454243881) (lf 3211625)) (node (node (lf 14161207443) (lf 1022439170599796748) (lf 14161207443) (lf 14161207443)) (node (lf 175926021652528) (lf 792721498568917012) (lf 175926021652528) (lf 175926021652528)) (lf 17114718415) (lf 737287)) (node (node (lf 6641602578041397330052) (lf 1022438072430329888) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1062970472097464516) (lf 140750106083354) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 2089087) (lf 1035941172919189582)) (node (node (lf 103915728511141) (lf 1130524465500487742) (lf 103915728511141) (lf 103915728511141)) (node (lf 1549287205854838808) (lf 999903577189843006) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 3440941) (lf 139646433263644)))) (node (node (node (node (lf 1335429) (lf 102266661453876) (lf 1335429) (lf 1335429)) (node (lf 91277957943850287122169894) (lf 17181925456) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 69825364418639) (lf 3350935)) (node (node (lf 42334217805837) (lf 1144009971320258606) (lf 42334217805837) (lf 42334217805837)) (node (lf 104465954128038) (lf 140746884317196) (lf 104465954128038) (lf 104465954128038)) (lf 1941707) (lf 3391869)) (node (node (lf 5972893717) (lf 12617277460) (lf 5972893717) (lf 5972893717)) (node (lf 98531217821735768226848774) (lf 120958896275476) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 958515) (lf 963864887183458348)) (node (node (lf 7046766629) (lf 103365233893414) (lf 7046766629) (lf 7046766629)) (node (lf 1071978770998051014) (lf 990895282852692000) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 3326211) (lf 1135033558256893959))) (node (node (node (lf 1155205) (lf 113263388508236) (lf 1155205) (lf 1155205)) (node (lf 8781505959233624260750) (lf 720652908340871180) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 827491) (lf 3457359)) (node (node (lf 113811198697611) (lf 1135020364117262414) (lf 113811198697611) (lf 113811198697611)) (node (lf 103916399648923) (lf 1153006176531857422) (lf 103916399648923) (lf 103916399648923)) (lf 7315693645) (lf 1089564)) (node (node (lf 102264984453258) (lf 124804636737558) (lf 102264984453258) (lf 102264984453258)) (node (lf 7047159881) (lf 720658409657204758) (lf 7047159881) (lf 7047159881)) (lf 8389566517) (lf 1080959577006932014)) (node (node (lf 3020251171) (lf 140749300326448) (lf 3020251171) (lf 3020251171)) (node (lf 1728707) (lf 103365904826416) (lf 1728707) (lf 1728707)) (lf 3162383) (lf 17046683676))) (node (node (node (lf 1187975) (lf 131955757547606) (lf 1187975) (lf 1187975)) (node (lf 1080961229026328720) (lf 693631314334793740) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 108202919607636519910162470) (lf 3539291)) (node (node (lf 9731956877) (lf 9372081023002843512934) (lf 9731956877) (lf 9731956877)) (node (lf 8523341883) (lf 720658405899026452) (lf 8523341883) (lf 8523341883)) (lf 7449927759) (lf 11678048302)) (node (node (lf 10805772432) (lf 1022407286104293408) (lf 10805772432) (lf 10805772432)) (node (lf 51132727140421) (lf 1153009475872096282) (lf 51132727140421) (lf 51132727140421)) (lf 2056379) (lf 1080966174076698682)) (node (node (lf 26941055082509) (lf 12617277520) (lf 26941055082509) (lf 26941055082509)) (node (lf 103367511432038939215151174) (lf 999907981544636486) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3211553) (lf 113256409186332))) (node (node (node (lf 1812045835) (lf 139654083887216) (lf 1812045835) (lf 1812045835)) (node (lf 11363716797751741530132) (lf 6789194529629104635916) (lf 11363716797751741530132) (lf 11363716797751741530132)) (lf 16175145191) (lf 3457387)) (node (node (lf 83417800140907063963435012) (lf 124804099375118) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 13356277955) (lf 87966836064276) (lf 13356277955) (lf 13356277955)) (lf 62129722695761) (lf 1106020)) (node (node (lf 1368103) (lf 140752723378208) (lf 1368103) (lf 1368103)) (node (lf 1062970472097415308) (lf 1153030366593335322) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 14093884496544902398014) (lf 1035945570965700694)) (node (node (lf 130304812916909) (lf 124807723745348) (lf 130304812916909) (lf 130304812916909)) (node (lf 104576584825608357357895706) (lf 1044942872669454404) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3359023) (lf 102266124582956)))) (node (node (node (node (lf 1204363) (lf 126455917625396) (lf 1204363) (lf 1204363)) (node (lf 105015240155303) (lf 17181925464) (lf 105015240155303) (lf 105015240155303)) (lf 17114587343) (lf 3522881)) (node (node (lf 112711552835723) (lf 9371981916323250487348) (lf 112711552835723) (lf 112711552835723)) (node (lf 1515577) (lf 1153049057351761932) (lf 1515577) (lf 1515577)) (lf 1958091) (lf 3506557)) (node (node (lf 10805780631) (lf 6644432916) (lf 10805780631) (lf 10805780631)) (node (lf 8486430125394151096454) (lf 999903577189629972) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 974899) (lf 1080958476085460999)) (node (node (lf 11342766245) (lf 124805710479398) (lf 11342766245) (lf 11342766245)) (node (lf 1071978770998018190) (lf 8191210140623480274976) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 3383707) (lf 11543085084))) (node (node (node (lf 188423) (lf 138552156323916) (lf 188423) (lf 188423)) (node (lf 7583703087) (lf 76971182817292) (lf 7583703087) (lf 7583703087)) (lf 1892579) (lf 3342673)) (node (node (lf 927837190414786694) (lf 9371981930616901648462) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 9224227823600260169882) (lf 1153012773601722382) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 7315497005) (lf 98964972404764)) (node (node (lf 15944730714125) (lf 140754333909014) (lf 15944730714125) (lf 15944730714125)) (node (lf 1663051) (lf 103364160061462) (lf 1663051) (lf 1663051)) (lf 7986798679) (lf 837768495663366196)) (node (node (lf 3959775243) (lf 124807187726392) (lf 3959775243) (lf 3959775243)) (node (lf 14832787653) (lf 1153030368069730352) (lf 14832787653) (lf 14832787653)) (lf 3178773) (lf 1135006070465789980))) (node (node (node (lf 1187973) (lf 15435874394) (lf 1187973) (lf 1187973)) (node (lf 1482931) (lf 6493974566855176880140) (lf 1482931) (lf 1482931)) (lf 128108608413863) (lf 3375461)) (node (node (lf 11879456909) (lf 1022408384273760268) (lf 11879456909) (lf 11879456909)) (node (lf 17114325179) (lf 792718200033984532) (lf 17114325179) (lf 17114325179)) (lf 7449731119) (lf 13825064965)) (node (node (lf 8338730055520019054755) (lf 103364831240224) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 100344827939109294114947140) (lf 846773497304055834) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 1711436586065756252) (lf 112156897542149)) (node (node (lf 90673421184014633310388236) (lf 122058407960670) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 122609976533143) (lf 122058407919704) (lf 122609976533143) (lf 122609976533143)) (lf 3195173) (lf 1144027563506122780))) (node (node (node (lf 9597722763) (lf 810742497637990444) (lf 9597722763) (lf 9597722763)) (node (lf 103916265447589) (lf 8117360102938608271372) (lf 103916265447589) (lf 103916265447589)) (lf 909421) (lf 3408241)) (node (node (lf 1252013892092182534) (lf 1022424877082640398) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 14161633475) (lf 103365099159572) (lf 14161633475) (lf 14161633475)) (lf 13577312605488510795824) (lf 16107217008)) (node (node (lf 11745419427) (lf 1022418281489170468) (lf 11745419427) (lf 11745419427)) (node (lf 52232238784583) (lf 8191345245313766752282) (lf 52232238784583) (lf 52232238784583)) (lf 1153061709118554302) (lf 126452763508826)) (node (node (lf 8707709976289488486564) (lf 140754334285892) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 68725718605901) (lf 990900775847329862) (lf 68725718605901) (lf 68725718605901)) (lf 3375413) (lf 138550008840236))))))
set_option maxRecDepth 524288 in
private def p18576 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4b401b86b71a33345c531813f1699345e09c814514a5345616f870a9a271a842ce82ee9a2313842824d0f827e1ada651c54b19461572682c1671a093436030805f02ad342e13382dd1a130b4415c4d07806e00e412581c10401341629c8437097208ec0da844b03ba198c34785ee9a0733fc3a64cdb8476336a680c2cd040933fe01c8cfd84be33f22fbc6a50bed33f6151828299f7062c4d14cef99de014a67cc21d044a0afa679c05f00c6094a672c4e30afd338e270846299bf13942824cdb836a085a50fc2a305a10fbe1f7803b0a520f12332c6850cc916de01d83c4815f00f434885b7015d27fe2aa8557044a0b9247ac03d015d1db626a84528b4b1a342d2805287530ea466f805287df0fbc6728cdb08f61274285876d09ea23d24bcc05319c605a249fc535096a10dc141816108961574484c6630d1e1a6a47aca17127e25e40698a1f0666046c1d486478c7a122e346864707e10fbe6728cdb08f61274285876d127e11dc27a8379142e25e40698547143e046c1f783231212036c67943ef942e287c19983790a520f2c1f786470d1a18f41d5848b12120f9406d812100e1122e1a8831f18be008c4ff8359091623d267bc21f030d24fe49f854699d3190c2e4c6910b91282e3368652927f048c674476d893a129c022804b073624fc3b68909942e282c1c089088edb14a4023804b07ca1db450f83d3141524fe023893e99eb0e041e9876c99e70a9c03846458c8a170634985c099e30cbc1f84cef99d6168a62cc0e5020116b662c85ac8d17011c024829c8a4f14e4347868b0a4d33b6346864699b31754462c6910b6d22de45b8cd9118922de2098417116d33ae34985ac99d303840384ce7808e012414d4ce5893a11e42824ce38bbe168a66fccdf0b4933863238cdf8d1a18f266ec25100e1169e02985a70cf619241f84cdb893a14123c8c78f0f2201c2099cc1d05dd04c6099801f0261336620a88b299af092c27382328c2b0ac430a83fa99ab0a7414b80eb0242041a669c4bd0ac10b862aa84f105c1185630a86210cad33462aa84e90afd31b62a98c6c8c831a3c32042b38aa204ac20082b2999f188430a466d8d0a19b2638c48f18e21842666c23b0431332e18d846099931a8c30585758a9a15d428f82ac998f30ec34a4cc589fa08e4117445988721162661c53b09aa15ca660c0db017532fe1888452997b11a427e4cbb84760bca65cc34706dd32de19e807098c7318c02946078cb2181a2cfc59f0bd532d626185048c9f193c2b94cb3899e15ca33bc677091d323e271857c8d2f0c4460345998b321a5a637c3a109fd193e201854f0d461a9c2cf85990d2a193c63784830ac1320e2a783430976320a344c1cb095519362a786890c9a323a61ec3b507c5193632685730b3e144461e4cb18d4a1932647c54f07ee0fd42438c8e8af315342bc4caf86363062656c2f319571a5c34c861a8d13152c35186a70b3e166434a864f0d1130ae2ab8c2a99530edc1dc802a84af319c2fb425584ae01a412a4ca78aae0b7c2c14ca5869e0d340154ca398f632862a6853b09aa15d2170c2e10afd327e171857e993b10fc22181868ce7167c339848e8cab123c34a86a50ce5166e2cd86548ab710542a68c9b0ab61a542cf864d0d46187a64dc415068a136c2a685110a2a15cc61c83f299331a64327434986960d240154c399872193a013c027025d0bfe04782ff01e200aa64bc2c5099207fa64ac24109f9324e2348454992319ac3544c8f8a3a15ca646c441088600aa645c53d082e15ca319c6850c65322627e8c878d2e1a6433f4c85983619f2628c4cb18a1320e35385990c9e1a8c2cf869507fe156c28a83f29903133c63fc54d0ae931f612084fe97432e845908145151931ee63386a298e71534639466b8d1e19aa63cc1bb042d31de0da823d042d19d633a848e88b30c4422c4c7581be0962639c1b505b208ec2bd8c65042d31c6342867698df153c20183f30a2a157a2b9c54d0ae531b620485668c631a8c352863098d706ec11f821698d31934633c6a50d2917ee34285fa98cb17ec34286aa98c719ec2d34c6184d614cc077829898bf0bdc18f445d80921174111818698bb00e40cf815b02e5028e01b81f50145316e2e08c598d26175a62bc2610571315627380a90146130c04281cd0955314e0ad8170871f25a4193896a85f70e3c17d831c98a3155c0e284aa989f13ac1a384aa989707046254001801600041814b878336065c5c34c4d8246055a625c4ed04613126025833b00e1311e078812e988b07ec61f4c43899607fa620c0dd02ad30fe01b80a28bbf1a4c2ef462b8d2218aa61ec6950ac51a261fa83f70a2a120c2b142b3856614941fc448b81be0292240c4810ac61a542cf860b0d120ab42458526890312042428527055a1a2c347860e98771a943054c398b321a9a614c4370a7212e46144c378b9a1a342dd461f8a9a136c1a285730a3a0fca2cec59d0c3d30d61338532986714dc25e855c9863155c13382b8984f0abc28b8c26985f1a9c306c6990c1930b612e82ac9857099c0e582b89853059c2274c27856212142ae4c258b6e1a4431c4c238a9a13740da85751843123c35386758d3219d260fc23b09ba0b641778575183b186460dc6a50d45053604b814c983310fc276818508c922e626684d11171305e033806d04b5) (ReplayFast.packedGroup 6 0xd141f94c2789de15f260fc1b50cb50e6624f839897e70bdc19044d98a7213625d0c0431991022e021808a927f152c49f46158aa21852240c54b09010226022808885670d0c15947998d1633523b6c03718a91cd62a58c268d4b153460f46998a7e32fa349c4dd18e5187e20a861e8d2310e45f9468f8aaa327a346c1470f311a162ab8cf88d07154439a467b807e316233cc4390ed919de0248cf68ce315345d046698a96334a331c4d318ed19860408c4688af10e422b42b18aa20ac2224c437089103de01880f688a710e4229416b806605aa0b4c03302d10c0e01a8302860b00d4182409d805e027204cc02f0131026e017809a820300fc0804103807e040a07fc03f01fd03ee01880fa815b00f405640b1807a02c2059c03d016505ee020817a82f301040bc417d808205f207ec03101f90c1e01a830681f300c407c431580860c52189c04306250c5e02183168aef15342bb4455887211522f6c6990bd9197634c86608c5b1a9433445b18cf616c22dec67b0b79189633d862c8c431a3431245cd8d1a17322e1c68d0b8517d631085f48c6b197431a45d38cba174a32dc6850ced196634286828c031a3c300464b8d1e198a30bc6170cb518a630b86288c7f185c338462f8c2e192a2fec6170c7d179e30b862e8bc719642fe45e18cb2179a2d5c6590bc1165634985948b531a442f1448f8cf2123a029c5ab00a5168e2d480528b43168c02945978b42014a008c597002116562ca80109927133421c8c92855b154415642af8aa20aba2b1c54b0ac515862a585608af715342bd43f78a9e0fda1fdc54f07f50fce2a783f287eb153c1fa43f98a9e0fe2225c4370895113621b844c889f10dc2274beb808a2faa5a4c4c51691338e2aa8ce4998301146604cd7887e338a5adc4c316b516de26185b6992f070466b4c8f8aaa323a22ec1a108b9028e06f80a298bf012c62f4c8b838a325a62bc4db1915314e2ab8c5685f7012c17d419f833e314a0c3c049030d0c860258320863f012c18f431d80960c72191c04b064516062aa85808aff15542bf457d8aaa15f22c1c5550b0505c601c8170857f155c15f456b8aa615aa053c037014d029601b80a482bf110c0af40bd808a02f2060c0450181119621f8464820f011c08340bf808a02fa05cc045017102ee02280ba815300dc0544463887e118a230c43f08c105be01c816e82eb00e40ba4173807205ca186c03b06190ae62ab82b88577155c15d42bd8aae0af2619c54b186515b62a9856c8ad3154c2b445678aa6159a665c4c51a0d32760248c9c99930354045c3270751022605c8089011612aa638c32108820bf42994c67894a07440e7853307760ef40154c2d894a128c0488c8c97e7135422a4beb811602ea5d5c1cb05ba08ca364c43f030a1b225c4c4b902ce07725abc4e5087e11dc6654aff95fe012c1f34b4984a22d6a389c2a70e252bfe1f383e305fa0c7a57ec3b507891e6609c814514b11e3e09085468eab0efc299474f89ca1cfe1a3839c8e270a9403846a380360074097465f837617fe16d85fe8c170ff42ae45ff89ba167e2a587988abb00ec1e445458b3e182a26cc4370cbe17fc225827508ce0a7c2a242e18a6a12d410fc54b0ab9074e21f86c8802b074c00a8cff0e8d0056382854b096a14d42ae86950d4a33fc35184d9002a341c17081d30e7e0b2c16b821f17a1136600a81d307de33fc26c45f19a322b8a26cc4e7193e1d3a170ccff0e0a0fbc00a81d305c213640e5854b0e8e14d425a855d0d2a1a943518d07043e099c684421f85a632843a4843f043d136667f874e83a709c400a8d0703a62bf416589e683a71c1413880151a0e0fbc57e82cb1a0e139c64f81d309b21e3c3aa82d717a1136601c84d917522f440b382d70e25141e34285f083a714dc68382d3043e074c29b8039096a13646518ba902ce1c6a26cc03909b21c8a0e9c78f03a61c6210fc4e708ee118c10f850695fb00540e582711a0e0fbc68545b7806e00ec1bb4015802a14b42db4a6d827e250200ac01514d92bbe29a84b51945297e5a48aef027e297a536ccff0db1157e2a5855e8e6b06ec61646c988ee338a0f4c1e90955005668680150de9074e25e8ca30f0d04b657e8a6d027e2d5a00ac7050a6e09c402f806307de12d400a82530a0e04b41658735096a10dc01c81d309b3059c5d441d3802e004c0e9854b0e461c4c388871b09c606ec12e82d509b212ac156833f18e104b602f806304a612d429b812d0d921cd657f81670e692d6e272850a8e6b00e45c58ba704760bac651873495ff14dc388871b05b2328a283c47709c2141a364c05f00c6094c01c873b0e4608ec0b38ba6825b0b7c672401587de04b43648271006e00540098039025e0b345c48aff1a2e1ada364c0370072071410286c91a3e00dc01c8b8b17562c0c53982d9028a1aea364c2b5006e00e45818a731a1e2d6a096c70507de04b43644ba1875e104c1fa46c99a361b223ccc55d18ce3322364cce5006e2fac23b87990e6a1b2416c8ba097d700ec68f8beb05b2344439a4beb97e611145f54d1f99ca1c2a31bc6850c6d346e67285371a35347616c82d70e51346e25a870b19460b6436a4d15882615ca096c543025a11dc37d412d85a61c1425a853704e2328c68a82cd006e0054009812d1a362b8c5798a3d02761ada68dc0150026)) (q (ReplayFast.packedGroup 6 0x393e076810685270a4c2994e4d8b0e338a725c07f01ae0292144c2890a653926387870b00e10cae021832a9c8f004c00d80709c8b0c9c1bf83a681ef33ac07b435d86ba026a17cc2f9061909ee13d81729c8713ac231439f82260e7a09ac0f10269020e0418085095539061c188f49c7f0e0447a4e1f8062387a71ec031022e0ccc70f4e3b8f521eb420a87b69c73035c61f4e37806e037403844ef89de160a6d1c2d50d050b1e16b81b90ae908a62108c26843b0b1c6d141e5843a08a425541db83b612140f24e35822e03e432283ea87b70f6c07781069c670e5418e4e31831605640b540058c4a318c002831298b7051c0aa8c5b01f138be19c83951a4538b603d80ac9a2f345c51e4e2b83fe081406f80a4937f0f4c49e49a993520bb44df4c8d810e3232714c4a51c51240e06389029c5308146c682029c4f13e44b54e25854637e2711c52d19f70c041e240ff8216039407f497b92f633ec4c84e218236044c4914e1f98c6171407c4e1d81ae01fc05c4e1b807200dc1024099819601dc04c4d8d8886363270cc11f1b2525ee0cb819112f5385e01a8033130925e60ac89789c2b032c06988ea81ef170407b4e1381b6089412c491991ca051448c4e11851a3532707c01b00ae0292706c52d0789382e03f80bc9c1338244da818d134538260cd81911325176e63185db02a904062e781009c0f047c0ab4ce9820233a41f545ad8276032c03b80990b5a0552702c58f099231b26fcc4431bf1380e4e389c106b22382700c043007e24d26ffc4431bfb06ac0b946c1875e0fd235fc6bf0d8201c235ec6bb0d7a01c2673c52f19cd272e4c8892904e6272a6fdc4690f5d1836353860d055d37e60d48172939b25744ab8273121926e64bb89cd05da26e249dca0514320f4c49d4ba187022e826fbc52d07852afe21f806f00da11f2556c03f155a010455f82910a8d182615086090c5e0fc21eec3dd0a650ae613681cf057137d606c8d1e9be7138423b85049be310fc2874def878a0da41e1450f876a14ca286c50f0922143234cc4390d3137b62718d5a9bd7047c0834de998d20fe26f3c56318d231526f2cd2b190e3252639c4ef0b1231ca18dc31b07c1345629e8d148adb349c2b9440d898e10342b64de3876a30d2627c43f189d378666786af18fd377e271858b1ab5377623484cd1929376e12a82411775376612081dc992b12cc64a4dd7898231b26eac6730bd5374e20f8d2c9ba30edc2a1833d0619373e2c88cc89b9b133c16b8d909b97166c34f85609b9315546d04dc783720ab26e2c467047213f2698c5311b6a34c415e48938806224a6e1c4af0ac1197632e867e9b83306c63f4c538aae314a6dfc47b002a01c26dec21502f103b607780ed0a6536ee03f80d7187e02946cb80b91a970d1c2798d4a9b7313b41174db781b2055a2d4c5a90b2d0dde07280fa86e30ddc24b837086db0db41b384aa9b6b09b40e782bc800f032c017811301fa17142d88c63000e026a2d4c5a902f2082405c4db3893212a41ba4db1828a03e26d7cceb013a07540ba439f81ce04e407c439987320e7a2f1c4e90b05091e2d185e3048d16d618186290b6935ae0368d6a9b5b0cec191473f89de1cfa6d5c491093e0dd26a5c4cb1a9502be03d80ae9b1712bc6c5432b865616926d4c4af0a6e087a6d3c25f052d3696276818508c5368e264856c821f0654019803f021e318a6d0c25f0a6503de07b8d9f801202626cec28b0a6535b66b680f89b37039c09f80f89b3305ec2eec5a90bb909ae135802a816301d40584d819b0216ea6cbc07f01ae02ea2bacc1b187615d26cac61b0c32183460d85749b2714bc14d4d918aa2364432d86110d5615d26c8c51b0a46363e63f8c2f985e0ab26c6c1a702e5362e64485629b1306a40b845cd8b7617340804cb7807632da007cc6300a6173c2f38101001e0c4a6c3c9090891361628f82ac9b0701ec47a4d818b9a03fa6bfc4dd0376167a6bec333142535ee203842e8cf314ec6508c910cf135e60dd821897e70ce45f9416982b205a26bbc1f102e135d611280db04a530d62ab8c34829f025c0a74d6984ce35a26b9c0dd015135c606c80be9adf02040974d5984ce0b7c6ac8d5a9adb16c42e24d6b80ce09626b4c2dd03960afa6b3c34306c50fb6631864907d9359626482c50ad1358e0c2829c9ac312ec2b04d5f81d6041a6aec2a31aa1356e16f857e9ab3128415f4d5789d60c6c2304d5582ce14e42254d5389ba15e26a8c25f05011a3e278868e9a9f0a8c2a34d4d838208ca6a5c1c1095535260b3827498a709846338c529a8f319c15e4cd38976334a60fc4df183d3516233846291570d141a188aa9a8716942dd4d4180d60c3269fc3b507850c2618483c09a7b09841404d3b856a04c269cc2c30ad934de25a85350ac534d60e28c529a67073c698c1d1195134be0418c3e82db05b40ff4d2d89d215f2695c4bd043d34a660d83f3090e15ca693cc7b043d34960ae816e9a470bdc18e4d2199320fca68fc0870171346e0d8847c9a23168c2f081788183021c0604d0f880e10d22dcc5950b71343608085c90b2d342e0438cc09a13021c05d4d07868e0e5a67cc4f10af933de25d856299cb31a42af4cd589760ffc65f8cd398d2158a664c4c7081a159a65fc3af07fe327e1a183f298ef13bc639c41f0af931660d7847c98ab) (ReplayFast.packedGroup 6 0x39c210cc1bb047e0b8412b82189a8711a434c4c79847e134c2a584ad086e0b540dd82e10d3a1a5435085fb0cb2196c61d859d18f235e47618c2b05620bbc179819101920df42388d830232350a785c3451e153c3634e86591ce5372e18083c0826f03ac043813687ef12ec1a18dcb07ed3c2e26d8d209e13133c6904c6f848231ba783c53d19653c162018d669e0708fc1794979831625e2780c07501593a060fa8c3e99b30104631408981b6022474080be8b6b031c2da8cd91c593bfe34d821e9b1713446c54efd89ca32d26b3c3af08223152677c4011acd026667780989df7130c2854ee187920edc1864eb381ca387a1dec557077909b60a28eb2839f073c136431b88360c6a6aac4c31dc109ee25c8d5482bb057413d45a9808216a277cc41d0af9323e2c5841d191d31be2588c6e9def24242b142f785ee0c3277ac4cf09f51f3625d84b50f9933a60888ce8874b0e941c4460f82b637f213ac2750c1d3bce20d842c9a9b13cc6a64ef1999e1abc309859b075e104c2bd848707f50c6e1da831a9ddf04ac755c4011d5507ce0e0823083cf079c0f984aa9ddb121469341df836a08f40ef4cc7855a331c2b142758c0209d2752cea508c907262578562830307240c046718ce230e661c8d1498a70b0c6294eeb899e3452774c0811cb119ce26f83410ce53b561a28ed48bff1314101426b837212f42ff426984d209aa773c2c70bd53b9609c8b14850b00e41424ee385b23b2a610c4d5184131f62598c7c9d97137463f4689899e12bc69343bd89ce1a220f2c1e516b50eee1f183e70a5214b41de83bb00963b2a76dcedb057d3b2e76584aa9dc30d1c1b94e8f858a3a3a230c4e908c130ae11f8c2a9d8708fc26984fe8c2f12f4695823b036a3b0c34e40118c2e004276fc43909ae0d1432d4edd8b8618f275cc1b504763ae276dc1c505a137162338ed88b670a842d9809a830306046e24ed98546152276bc13f14d1181e279839c8b67181c2d94ed589be196a766cd8302323b32769c04900961192768c4a904010d861a183609d9f33640aa4b0984ce2c22766c3351a8518b634c862d09f93b2e0e681c900550d7e1d0835e9d9304ac158c2d503760ac2763c3f91d8b12341584ec189a23b0268bc13b1a2d3b0e28381e09d830e8427d4d4582562192331c4d30bf619643318d4519293afe2fd8659042e13f46a2c1771a89118e274846289df107c2774205892e12a4102415f839206040af4ebd807200dc0fe44f189e20b8c2c14ebb86a613fa75cc097097e0782033c06d00ce094a75bcb17150e05145cb4eb5835a094a759c14b172d3ac643a823f10253abe0e2826105820af269ac2c11a69329e1a283fa98df13446374b0985be0afc2508ca686d72c245b0813f14fd0d961b2836b09553ab66b58ea09d570d0c1fc4ea981060292715ce2b01020812753c0df015130ae26984fc804f0b7461540238046009a5b2c0530bfa0e9a588c06b00de055a542cb1116ca04fc5424ea580960c640154ea38346061a32ec4ad08d2377432e8d548c5b18b433e4c17982e3a8607081569b7306146dc4e9f8406392c6a64cc1845e330411b40bb804602ea136c26d1d160afa74ec46719293a6e25981e09d33036c12d448f8686123c32d8ccf0ca60aca690cd15075e104c69086a69d2f020405341c3898a142a0b6c1c302d93a5609081069b8b13b41178dc508c533e620e8cf89d2712d429a844a9ce7134c7394e919d1636d25c4c23b036a2e222bfc5890afd33162768da5030a119c6624de18d2a12246f04e8f838a30c2746cc191b4a0cec18e4cbd847e32f2745c021004a04ba6eac23d036a37540f04a71812e29c2744c1b5047a30cc743cb891d0b17d43504d279a4e31fa6e3c25d1b8d36fe23c8dbe800700fc0014d478aae351a610c54d18410016021800498b7044c62d4007828a001a633c55718cd31c60258c709ce712bc73945b5821a16d2007c329001d38fe0648e3e8b5b04342d64db1822636c271cc5890a8509ee0d4827a82d3062c0b44e29892638a204cc13b0131369e1518da68d33135c34c40b1818a02c26bbc1a71aed1a4629d86908cf7042c33d4677834219da080c0d70201375e2c78cc88b2316446eb4e0b80fe38e2556c03d1559348e06b8e0a892b0ce469143ef892a0fba62fc33918bd067e01c819e984310e46108ca09bc330ec1564d8f85ae04ac6f082b0890b11fc2428d8e820301fc6cb84f30171003e1e7837f0625000e007800500060402741c03f02221692740c4e504b139fe27285091cfb125c1ce4e7b89e60e6a73cc0e7022e050407c4e41898a142261fc0df187d30967208c25074d367e07c81d51b3d39de2e280fa9ceb161c64741e589860d1c3a781e50113036c044435f86820d7a643cc8709fd39ce11f84fc9b03216c427841110c908d66c180e91b0108b611a84a1045939c626982188a33146c28c848e9a1303646844e6f81ba30fe0408c3e9cdb071c0484ba582ce2e92735c3df020d39a618e8e430641399e1ad814b00ea031404d4e6582b205e2731c3791b0538fe03d8e3e9cab0e546cb45b582720552103c3590b6a39520fec1fd0932081a730c5d702a9099613282809cbf18bc1f54e5d827e394a72dc3690149396606e80a49caf037461f4e55819e0d6404d4e5380ee026a210c42109dd394603a80c511e9))) (q (q (ReplayFast.packedGroup 6 0x115415187c1000e07fc12d82511001096e24d84930b26142a0ffc45503fe032c0ea8eb508ae001c71282a3054e21cc39d873d112e223423d825a90e7032c15382a508ae001c11d8873136a11e43c8487381960a8c22b80070926341411d8751113226d23e0c1d505a224643f787a11a0a1f020ffc007092607fc2d6c593002907fe40080cb0546032c0d4845503fe0a3c22b8007094a124c6fc8e2904020ad40d685ad08f20a9c72445ad91e224f42d6895483ff032c22b8007094a14bc249868b057e34d468f8df9040207fc0d6829d024201c423c89a3102911560658007094a124c01384551002092c1608df9040111560ea8455004d06a60658457000e14bc0d482dd0d1621cc62680cb08ae001c249897511330a9c2a08dbe90e7126c249824d181603644ba86818a82142a0d4c0cb08ae001c0d481d50d020a8c2a082d112c2126c2498c050a151a0624d849312ea3014284467791b6256c0eb89568353032c2528493088619dc34d86811bf206a435ac17104fe080a34dc1231d411a0625284930402200233bc0cb08ae1294249844312ea25840d88455058219dc0b982008cef032c153845712ea001c24982510a060054387847a88ab287c065c455019619dc4dc466b834a061a127c27b0c961a6c61940cb88ae001c33580cb08ae001c340824f05821ad441147bb94da243235ac9cb0a06151a127c0070d02032c1274681819614bc14182d08cd7279428189e688ab19ac22a811f1d4119ae33586778b26001a335c0070936124c28540cb82c2115c43c80cb10d909de2218039034e33740b8424f8a5e092c12781f5193a09dc14b462d880e0c32304cd1305c1115e00384670b26115a2f3cd2b1d0a2e2222bc49b0926141222ac52f087e110c14c86771b2509de25284930402092c17241ff894a124c100824b049e32720b1c7bb02ce1fba007cef70891001e21f8007001e346c19e8e0c801f001c43b843f10da003c2348872801f21b42a1858f095a0a8c296843f001e227c46b85391b521a743328cfb0891003e7128991006621b450d85430b1e12b4151829f094a124c266800f03fe377465e84fb09fa0ccc11c82450486115429a8163099a36a434e869b0cda18042298457008209da0ffc58f0d0207fc325866b1142114c29c853f0892232c1808afc801f133443685430b1e12b4151849b094614b421f830f001e13f4340864b03fe228429c844906020f041fe842507c20e5c45f41ff8cfe1664340864b0a5a14d469b844907fa372a007ce25132221b42a1858f05460a7c2528493047208fc1208455001e058e44181ff1119003e0198163001d115671282a3094a124c445889903ff07fc3048200801f14e4121823f048a286c1948043099a12b42968da90d3a1a6c332866d0cb2180422484fb04ee0c0417a8455078205e421285e9144e179c00742778a3e14fc13b811707d9182624d852d17560b3212dc1671321001e2a38549117a096c21f8abf10ee37dc2158007135e26944ad89ad023a034c19983f10c92182423e8189035606944be899300663362304c4250b1e119c24d84a306760e5c31640078856339c22188c90c12034412182ed135227244e386b5066637040d581fb196e24544708e03000d18264b5895d12da0ccc0cc811d0c11232621582711bfe091412186b505da2732460c1a519391ad64bf89c912ba271c019811b06660fc43248c630086010435a89c3132a069462448bd887e22e6035806908f90c7e21f8441063d096e21f854908ce21dc24d84a30a5a08e40d78c591cfa01ac19d833d04b60e6c2a38e05078218b6296843f07fa10941f088bf11a6235445e88b9119212bc31648bf9182235c45f85351b15230625684cd09fa1a0433f866b0b3234dc4608699119539f606d82590a5e089411082969c4f110c0f781a702e132364ba8e2712b52eae5d58def1c95032e25a85351d26192c77f409992ce239c4a380cb022602624f8c0eb1919268e48389f1042a268a6d1c2df19ef10742c04c0b89ce2eaa554cb21161a084c5544c0581c23ad25c5c4af0ab50aee76d82ba9607124473e4a73806e00e45818a73028a2e2a601c23b04821cda23dc47908f601c2568cc0b15a20e046024acf959e0e1c6014ad5981e301c1c08ad4999b13a4769400d81f600340b54b47836a33322dcc5b911e9282e1e783d3168d116650584588a8b368c2a28b88998f0b6c653c4dd0a2d15ee1ff8cf6891312242bd4c91875e329a303c3470c0d30be6508c910d21195612e8537198d116629f84588a4713a40c184648a430b5c209853d075e04ac1fd8ef11d89146e21b84b50caa0b82240c5210a26146c291848086c312ec1ff83608b3f0b5c28bc59f1e2a145c6174f1598fe14442cf4f13895e087a25bc4b70a6a0ffc2b14d858b361ab432b8ccf0d070b5c6c2427584ba1a0c29b82749b8306ac0b84cab89ba32ec65586190a22370222cc4d708b13bb6040802a9bc3149428e8515090b0b5c2428eed1bc2087a6ccc03905051fd612087f4988707141608c4282d305646cc8168996b138c65a4f118a4a0fea655cd2b195632ea18fc33b063d307e21b8c1e98f312441cb421989a631e401e82189e1f2ef42228ba69a5332c46944c1f8972307a6a9c2d91aa531ee63d85789b0b15e42bb84891b093b560dd8ed49af3133c2bc4257847a) (ReplayFast.packedGroup 6 0x1412045c4f508f9000e003800301662504079808b12de050448640af874e02bc31c408b92d60324220836912da068c486830d022e25d4018806b06722584054896903f607d41c08b87191a022a079c0cb11b502ce00180b3000e02ac6fb80f3063e0dbc251849b07360c9421383a9027e23b4475838f11dd0ea6490892712460e3e1c081fe86df03cc296842707c10c96474813f123903ce01d849b094614b4297843f0096317c5f98c2d073a0f7c079431f9bee252c055894907022524251849b0736253c296842707c2254c0ffc3cf03fd09461e98ce8816702ac003849b094610fc05981a198be2fcc20d839c8167000c05980070342128c24d80ab073605e46fb852d000e03741fe836907c202a4702842b141228741e78250834303744a98a05142227844938031028228841b481a3143202a4513811703f607d44c789b3032613e45d04179887e0de462f8179034210a450a41a1887e0de462f838108522822001c003034237dc05580070936128c21f839d18be0c7c0bcc17914220e04502431f800e10fc62f852d07c2094c18f81fe801f14d425a800e83ff0ff421581ff04a10c7e49d831f079e0f4449a431f94060f5449c4253823e357a128c8ad116612d429a85630d3a1994224822188ce150a0d0c003007a02ac003849b094614b421f8973121a00c41ce896b18be03241c18969071e37dc1fe896d07c2045c1e788ad115e10cc4b08565116612d429a8d370d3a1994224846908d60ea2040c44101020da46a08e5a8173011c07580b88007000c059c52d084e0f0a001c96b0192243405580070936128c296843f088225b408b800306f20e6c19c8bf3061a0f2c1ef8def125a236c07280750b9a23d2001c96b12da0ccc486811701660324003852d087e317c4b48381034202e407583e5125a0f4c45688af034625d42358002834714b422082508343243446d814b12de10944bb40b392d625b4055849b0946011c02580b3125a0e6c67a896882f30e0c1c38a00800f001c48d410387d6190c2e48102817f0ccc67440b38a5a028e023804b07c9001e00389c1014626ac12982ed12cd028e05180b313ed028e051800713821a044c28273017e0454018887d18c6181415040a3808200f405140bf800e27040cc819513561a044c240b98886110401b8eec8167001c4e080c301aa032406780d3135623fc47389670e7a01fc4cc82210171028e47f8999013306841108c9c800f00c40598999008205e405189ab031a094c4b3811305d627ac05f8209042223fc70e800704a602cc4cc80a313560634020887d0062239c0d18098800f028c4d580b3133200c4020800702f20634129896702260bac4f580bf042223fc02282090b82110c2208d1f010e017c06b802b11ce038c6d840bf93ee02fc43e85a50b76128c249824703aa068c4fe89d311ce382c47f8e2d128e3a5c15a836f0aca0b3a05fc0bf13f9094e29683c7085627f20ebc0dd189906b606c8c4c8347110c0ea81d71b122612051c0a30d36259a051c0a311ce02cc4cc8179008221f4018811308aa05144c2818b0bb5028e05188ff035a02cc4cc8179008221f401884431aee037c4c2818b13a607d47408253128e082403d8c4d12ce044c2d285bb0159028e05180b31332001c0bc872510fa1a6c4b381130b8233ac47381451b3e26140c580db035a094c104868482f327dc06a80c9019e140c4d540a38146274a059c87d13ee068c64e80b301aa03244d5822111fd02ce05982911266042c3dd803118c6173c07f40b383463274104844310e6173c2de81791356088447f8f010166239c1bc83811aee27d44c2831f032e27ea0bcc193130a114462e40078b9621cc00340bf89f215044fd4007933217943e0828f017e1d444fd8191000e22140bc400793d6126c2c182d9000d09de0698154817f02fc08b89f8817f0a3c4f585e5006209dc441832513f602fc442c159130a1c966fc845184fe274a05fcdbd02f605e447f8451041202fc1ca89f4864b09dc14789eb0242011c02085e5036222144c281591b7a05e447f8209017201fc72388e7064a1c942d048858362110c01c8071064a27dc2d080cf01aa239c6bb89aa910706443a889fa84ef0484023843f00d6220c0c5818d032226144d589fb04ee346a441c0c30082168443ec9f9066627da3e0c5cb0f8121ce14887c181fe24ca3ddc041007e266414889328ea315044fe473d82ee3a8414f8e188e4b033c4fb46858082261470b81591a211a062978e270502363232ac1fb1c15140e4e988ff11ce028e03f80a288af06bc281847c88ab389c4e942758d0a0b3a12dc06d02ad09366a287b683ff124c63641a983520cdc19a8a0c835335f450d4163942611444cf40cb8f76051409d890a800f032c2c88006819738340b180cb000e14b422082a3049a07fc0d48251867a37bc186424d8936124c340850883ff037c0fa8e81059635a475a41a988ae27920b1c1a90196115c00384931c4a0a9415182a702c607fc0ea82cb13ca260c23c88990f22059c3a841ff8352032c1518493094a3894003845702c6340406582a308ae001c2498725059622644f24163853e1294249825b02c608040ff416381c2093412882cb10fa22244458883110a0b540dd84b50caa09d447289610292058a12dc1d503ff0b2c4f2854113cd06a606584570352)) (q (ReplayFast.packedGroup 6 0x1e5426786c90f350066154803b15fa093c07984af00320bde30585608553093c01d8afd096a091c00cc06300c2017c032804d01661a7434a86591836330c1548019099e3c1c6bc871705a60704662401980323a34364806300c2017c032804d01661de429e857705a60b5c0c98756855302cc38d877719963c1c3c9424f80762bf467f806300c2017c032804d016600dc12782f719861ddc3a4853d18ae3c1c29b85730ede1e4c6aa876319aa0aa217bccff05ed093e67f806300c2017c032804d01661b246d28467049e0bde353859918660b843a3424f85ee093c3a58f070e850bde3c58f070ee90aa605984cf09aa1e0c364877e850b10242ae427f807e0c7a128c4770a85091e059803b15fa15741fe8407081234dc3c2877b0ed20d0c69084cf09aa1e6c3ca81ff88ee06c62c985428357133c257856c81e703cc38c41a985a229c20d1c34307fe34820cdc03f1a19064e6b48267195e06143cc41638ed6041e20385b681ef10dc29340b381661c2a079cccb0f15034625a84af0f15032e57b8a67027e2d4205cc0370be102ce2ae84f1084a1a3a055caf91dae2d4a052ca3d15e604ec571409d82322c3a04cc2cf00d502063ad84130eb9013e2c68566809b103c278804f00e2013403fc03b15f901ae12f828480a7163c2a1404f881e13c4724804b008e103c1f386e908261bc2026ce49003f1bb420986e4801f069419d845f08f9002619c82f6800f07ac697400587a20022001ce23000e37dc0598549000a000c712800e800700140c48549000e37dc0d4849b094a124c21f84430882007c0cb800306d20c3419c804d051a061c148804f1bf205c46bb827f1d3d013e487892f130e0394128404d888638246bb897a8007001400f81910a92000c0278005003e065c2a48189033601ac026829100a501ae2528493088625f435a8df880a710fc221818704120264712890f11ba24bc47d8f01186e03fa027c04f009a0624221891111be25ec0a28df902e209c40ea80f71cc1007e00285491bee24a400f8df904fe279200fc04d0006001c4bd80cb132208240c98291136a24f404c80ff120e173c2da85bd12aa3c0404088f0801f286c0cb898a800b001449180031c42152405580b9000e37dc50680d3035203444a7800f010223b2007c005000638844918a0d01a602ac0188a1b14060cac2ec814502a900162a481a90156000c0028351001e007c05c811b01e6169a00fcdf7000e06a42a480ab088200141a8800f00a60c34037806b0172000c08d80811c96029400f807f006203441f6894907960f4c083892a80ff046c48e890b11ee38fc24585ba80a702e4001811b02c6248401883ec801f000c04e8e4b1c2900160038df7000601fc6fb81a90a92003c05580050172000c08d81b103fe03cc0d585a100a633ac2fe81a3123a0de4490890b07560e0427c88f71a16244a0d5c0b90006046c07980530bfa06aa0ffc00706d2248448e83811c9623da0d8c1a90a9202ac05c8003023600c42d341ab91d623a472288ef084a23ca0d1c13b1ca503ce018802f11b102e607982911c010016001811b000a02e40b18647074d058e1e580030236280402183d3126e04846af894b1242034609c81a28173001c001807f8186027470a807f1cb5001608d83eb0c8618ac00280d301a2027450089ad062e02640b1400587d619240ac8005140102ae00380ab1bed003e001811b000e10fc2208a1301a6003c62f833917e60de418683cb06a20562007c003023602e44788a1301a606a45038043005e16842e0854907da24a41e5800f1b62048407181068173281c02180031426034c08d81a9125200c41f685a1001e170405c839f12a9068e0738e1e8157110405541a1836232da0bcc3790845056619983a719c20faa079c0430082266a065c189193a25ea04ec0d31205003e50d89bf140d000e0798003085637da004c0e919d1000e0798003000e23e4065833d001e1504004400f887e115a004c00701e6000c47c890d12ba04544b580310882032c19e830d06a2119c296843f12b603540cc815908fa16344b681a307860ccc46d817907fa003c4ab8dff04e206844ac80410b4233ac2e0809d001203ea0d0c95d12b6230411582e712c9003e252852f09260584139828304022204007887e82b325744b5890d022a06940d5895912ae27344b6804112b6035448680310666068c0bc8978819725d44b58335121a07fc46d80cf01960c940d08957013225640ac804112ea065c01985a10b82091c6cd8940848f02644ac80db010e16a2065c96b03fe236c067890d12ea0cd40d08957032e00cc022803b09361294249843f0886256c64685090cee080438f80cb13e224b4085824704120c7c0a5896f12c215942a482d104e20aa44bc818712b1032e46d80cb0f710c9608b896c83ff392c1b48df6834315246fc827f12c103ce079897682f3110c0ea8dc10ced03ce6fb849b000e109c251852d0882101c186833907c20e5c5048a15143a28a41bf81fe8167110419e862c81570ce43164003800e000c0558179000d02ae21f837918be25a41c0896a8007000c0798441000e02ac19e830d080e37da055c0ab0936128c0d0839b140e126c249843f0165068624d84a3087e0682059c7d901661f5a18fc10b1d6503ce001830f0946126c055839b0f5102ce23487db0b26) (q (ReplayFast.packedGroup 6 0x162478740558db2015474486f480ab00dc00c805f00c6005412c86d9050a00e43c58c0305a22e9200bc01500261b6400b80550ece00dc38e8d050f15015600b80130db20a1400f8769006e1c84682878c806f006402f8063002a0964142807f00a9007e7868da8802f006400a8013003e1b6414287390e6e1cb4395853709a23794388807f059a0202009c0130b120132009c0150032017c01b803b00c6005c009825901e5004e00f8013002a1dc400c823f0e59005e00f8013002a1dc400c872d047e017c00a801900c609645e0401380321b5403082850e0a12c436c854b0a6e087c1d084b109be0d0402f801f009a004c00c80bd0db2005c031869d0d2a18dc32c84ff09f6119c083838b12020c3c33984610416061c55e4107874212c401c8213041a0844339899d13da247c4c4828d04e62712032c5370391007e00f8c730e15018600a86fe80ab0b3475e4015802a1b62026c01f0e150056142801f003201343ce87390f1a161c7268015098a1c842a282df0eb101361428019009a01542c38e4d002a130c18b87610e56151416f875280ab007c0b1404d89760a1400f8019009a1cec39985871c9a00546f682d3098a1ca4388825d1b8e059c61d84d8809b0a1402a8587002a37b426282cb1cea004c01d83c50aba04d4213804d0d6d0156142801f00c2017c02a806300ca1e440d8859308ce36fc68284c50e4503f60a28139149d026e2b384c90591026629c8d48803f0a1400f402d895a0b6426e8cbd190a328200fc02d0136006402f80370072018c00f8259174e03f4537401f803e026c3cd823f013100b600f809b0f36026411f802d003e026c3cd80990032017c01c803b00c6096416c8b0d19fe1d3413982ef0c3a1e3432c84ad1e1e093a016c02d01fb007c04d879b0132006402f803b00c6096411f80fd15fa15743bd8785084a104c58540fd803e026c3cd8099047e0b6401d80fd028a0bcc30c8c1b190214f457e877a81fb007c366402d803e1b3407e801f01361e6c35980990032017c01b802d0076018c12c82d9047e29ec3c68447088a30ac540867d0d0e150460d859d14ee29f464082f3032a0454197853d02a60fb207ec01f01361e6c04c801900be00dc0318259047e28e204dc01f0132041c16c81a909ba08ec0d98ee30d5617ec6818b470d5e16740ea801919e600dc01c803b0b1a2e9c5868bbd150626dc35282f303b2031403a8115028a308c1aa809b0b5e170c07e41b3820e007c681853b020e13042c68df319fe1d22083c1a9013208ec16c84dd003e041c29d81b30982075400c8cf3007216346f98ba702ce1e1a0d9c7950f1a074c5c481770bd617dc66d4107813206a40ea801919e608ec16c801f0d4a3b8c35586af0a0e16745c482f30f1a163408386c681a3130406841a9803e164439084c50b59041e0a882ed14e609cc58640d18b1a15a204cccff0032026439b801f0032164439c409980321c9c00f87390e661534030805f006e00e4031806509ea133c25680d10e6202640b3871109921af40d482c504b2041a0d4c01900be019403180610d7a13243988733086e103470d872b0366071424787288133006427a805f00c6096400c801f0e721cc406884cf00c2017c01b803900c6019404c87110992322c35e810784021ca40d98d8e813300e4120858f174d02062658037007200ec102837280ff006402f80370072018c26581c504b20802035c2db0551007e01d83c900fe007c03584cf080e1b0c3ae875b010214f4327401f803e01ac25782f6803f1a5460d801900762bf41e2855d075a0ff400f87310ee614f4771401f8d2a32c41a1801f07e501ae00c80990e6e1374035807f0ef2068c3c140998132041c035801903c61c9c388873302ce00643888559006e00e40d486ba83c7041c36880990dea06d426e806b0a9a018402f806300ca0b8428d869d0cca078c04b835518521afa0f1c2e10d3a141c03581b509ba153428d83430976078c0b387448133041c1358559013109ae00c86d504c2366414f806b04d61c6436386a5012e144430b426b85b213741308d99053e155c03584bb0a6a2bbc3048d27047614f438d8df10e2d041e26285590b59034600c803b0a7a2bf4397406b803201ac06881070e561d0416c8761096a14dc00c872b09ba0b8469386950a7a306c18f875a81a301ac01d874b0f1612d413580d10a7a2bf43bc426b80320b6439b40d18a6e006439b84dd1a4d01ae135801901a2041c39587610e2a0b6429a84b500d60b046bf8752855306ec65340d184d6006402f80630ece1c7412c80390f1614d406880190e6e310c32f875684d70064192832b0e6e1e2c29a826b0eae09846cc823b05b20aa2195c019065609846cc829f020e1cac3b0823b05b21822195c32b020e1d4a195c4bd0372331c00c803700761cac68e8d550a2e136c3964325864a0cac08387408657006419581070e550cae29b81070bce1d82192c0190e6e1d2c0da8c3304763a1c3c5431f863e14ec771431f89ba1bec16c8b570af21b8420a86ec862f130c262871485530a7c304424f899e13f2027c4c1009d091e0e582dd1b7103ce5de8359150502e62678c94816714d466a404d806e02e468c8af3006e345a00cc0b300760a1457e80190ef614f402686a70b32091c00c878c809b018c030805f00ca01340598cc30ae6) (ReplayFast.packedGroup 6 0x13e459344bf981a2f2427c8c14892707d475340ab892602aa251cb25152204fc5bc449b828e04f4571427d84fa349222ace8b0d4604bc1428454891f117c14d434b8f3e19743d8428797722e340a48a7881230d2c0484281907e100c41d40fd891e03f409d8a3883ef04e40a28a5482e30a040b8828683d307dc0f444938d1a2ba409d8a42891f03f456f448b94a2051457042c5835e0b12242c1eb03f212aa240cb1302722d9a23dcc51026109b61368eb7028e052451e426d94c609b4579446b827e2992230c4cb06e90e6e142839a88bb13e45f1445b892e3b4222bc2690a651156043839c88a308fc3fa444f873a02c61cc834d0641018603088c5016111362ef816a888f357c5b1409d833e0272222c32d0609110e2e285b11cb90b1602282c488831a3c63b8d70887f31c41cd440d85c214d46c343db82260f6a1f0c04b067201c21edc11702162cda1e3c10d02362b621ddc20f04262a821d5c4c91cb208021d4c52b05310bd62e480fe840f0cb417a8206874b2ebc0c68bb2814b3464052438f827604e4523438b881216142b3856b092213242bf854705460b7c164435d95860e045df42f995aa0e0c1bf8aca84d706540cc8ba6846709ac628400186ae0cb406783a70c7a18ec3108ceb00020d720f3c5310781067e08b811b023a2bc2046c087011a08ca006c11504e6003205dc0d91c660e5405d415b82b61174024833d033e079c13582f881db03b46f5413584ba14dc09a41d99a521a540ec43739b0a14821b7c239049d0d9e095883085ff093441a42cb88120f22163c33307e10b1606d807085870b0c54c8a450282296a161c2c316fe052c57542c3827e050c59642b1868e13ac1cd426395122c640a28b98846f2d8c5bd84f9170905c613181708397133c0dc824105ae0b1c1af8d910cfa3aea0c9c4ed03960b740c28d69032633040438236849306e42cf40b5816a09240f9420588ce24fa07bc25d01ed034625886591d76196a05ec0cf1cb9020e24b849f06ce020c72c40998a7602f46b4880f09ba034443880990a221ec429e885505fe157c34a8c1b0af2103c34e86591bc6099c252852d057e0f8c14785470a92164c2338e7310dd034629d80bd1ad2203c26e853d10aa1bf413382cb058a1ec43fe885f01a2375c41e40d1836a0d0c75c84bf0bea146205ec53b0f6214f429d88550132144416180d110e202f443784cf03ca103c6f18547187a0a3c4f940bd8a76049416180d110e20dbc2ab885f0a22157c34a8c1b196214f429d88550a3a0ac4102861f107a103c05e884881a314ec29e82c3013235943fe885506e60b7415a838b01a221ba1c5c4f51bb50dce4f98de286df0ff417f88710ace131c42f840110790bfe201885e8587049429e853b10aa144428e885f0b1e21c4158883d076a101c1e140998a7a14ec133851f0a3a0b4c2b8868b06de215417f82c3103e0afc3d8812510be163c1698e8f0ffa02641fe84010ace131c41e409987ea1944300854710ce0a7c04c436f8ae214ec43882d9101e35a409287b110be0816288851d080608120ecc5610abe11fc288864e818b031476781d886d30d0c20083f2855f1494157435f8372133c1208ee71d350ac61a1857b07fe37a210bc4810376152c25784d3047e158434e86950d4217ec32c865b1876167473882171d8630ac15882f305de03241be81911d99077e25981de864b0d0c690403380660c94379435589aa34521a0c4030ac10c7e2c48546844312d418f8d3680671be438180330b1e31b426486ce806716441af84bf0b1e375c1a087890066199c31a8354806700cc01a822108990d0601780330482076c2f785f30c9618d41a084bf005e00d43be8cef0d890d7e6eb802f00661d9412081db0bde1d7c325834086ab00bc01a87650d961e0425f8cee869313142c98b490026337a1a0c4ad006600d4234844c843b102410e432b880615846348d66864b12d4170831f921200cc01a8535089d077e017803303bd0c5e088811715b5004e009847a8627004c7524269802609a217fc01318a50bde00983ba85db004c69942db802634c2165c0131a8d0b0e0098c668553004c17f429780261c4a142c013194909ae009834884b3004c654421f80263122015c013005501c600980708433155c098420d8b26353a105cbb7176a0e04560420599ca0fd20f2cc7b1e25078e16a82188393134c0e441b38a9e3b520c5c4ad036505a60c5816883270b740c941dd831639920ecc0c51e01028e1da80a2839312cc6ea41b3899a32f20d4c4d10749061e2598dd882c712c41af415383e230fa09ac53d090903be14e829701de3a52083c2c31ab903ce6838399020236aa05ec0131dfa2d6c0d784e5068e1d3c1cb81e501b63124296878f07c5020609083db1b3901fe12f850e80c716f431288f500160c4a030c02f018a165a02fc3b507c1015620b8850809b0ebc20884031bcd00ee25981b5047a077201ccb1d028a2a2a01bc4cb038e027c10040198c26333c2cd86a107f2120c2b04017863a39a4190845b0739005620f831c802733fc1428705002600dc3b08013006e00543b380190e5608fc00b805f00c6096402680390076018201bc0170032017c031801504b2013401c803b006e015438e87110e3208fc0304055802e006402f8063002a09640268039007601543998c0300c3))))) (q (q (q (ReplayFast.packedGroup 6 0x68c42f42638a620a642338afd05ba0b4c2288c470cc234ec04382630732015442281d9108511462578dc30d3a1a5432c8c1b049e3204228853d1d5e206400f880889532bf421284cf07fa353c2b884a90b0f218c42c8325107d15c609885b48953000c257840f099e370c34a8c1b0af23c1c1698587024a1934428400788021204052800709f212a42de4493800615c2003c003014a1204200800709f216f2096c061092604b22e6c2d70f490f6e2a0833b07b631c22e5c00305250fb60018c3481ab0b9c06a884d074220fa06ac4cf066612bc6e1869d0d2a196460d824f18fe03540cc853d0dce0fb22cfc4cf09b61f6a254c1f91d4d0fee20983fa88df137423742d589a60b521ffc3ff190632cc28883430a3a334c1f943ab89520eaa136c26d034d00060a58000801b065400642d585aa31aa09ec13d12c5163612c83c289af2a5426b8b7c874b16341d2453f8b3e0a62047c08f025d137e29f8ab888bb11745dc416f804205ba0a1c4df147a050c57145bd971a2c1c09c8b5e84431bcc110870286cb37dc1b2445d88ba2f6a2dbc40316d516d616680608b5f2f94545814b1639165e5b78b1d02822f92065c5af0195051e5868b8f028e2f22003c0df000e3aa2281c45f0cd50f1e1ac8158846b0e0c11a4115823a045458a4111878e0442247c33300090f6e2478548870f03241c18d8286ff2a1c2818b6a86632a141988143028228ea198ca5102962b820cfc38706fe0e0c564411187b6165c0888ad68237067c08d8c0906622fd22d7c5af148204ec57345af828a04e452b419f866616ba04ec09d033e16d22a5c54b172916d65c8811502322bda2d7c32d066a2fe22d6c383158d046e197833717ed044e0898af3022e2e52089c11b02262c52240c4811725152e7728b688a7f2a8c09c8ab08a5f2bf462f805e86db2f7c1e98b40800f037c003836c8a0704fc58b44f7960e29e409f8b5e86cb0d941e444d7827e2ca2261c2d907b2307476543cf879e0f5459f43fb875e0fea20bc417082a104c4584417916a105c461423b8476221a237c2d91d96319466d402980520c821bac4c306e911b612584e71df50f6616c8cba87af033c5b2437388260dca1d1c4b3047a06d40f0433f9b9a024c19f8374855f136c1a2841502560aba1c6c46d015d0dc66d5837117e6341a0ecc53d0806104c1d781d8871305dc6d342af9b0a3c4429741bf880600660958de105ae006439a8c69055d06ce34a8c1b19861a7432c866d0a76114c1bf8ef483530c4426b853f08720ebc20883450a06194c32886370cda19041c6838903521a641eb83d909ee0e8c2378e830366152c2dd81bf015916a65eb8bd507a22cf22d0c4030955140e20885028acb09042b242af855e3b1a10bc2d5042d0c261db8308815f0324057459f9d460a722b5cbe116860f445f3450382563242266c3af1ddd026e04d856a8917122c281440196da13345cd432588020c92297c2d70c1a15e2281caf114c204fc5a544bf897e2f92030cb9d0a062c7201ec03d00c112962c384a50b0e14bc15f44c984b230d2260c49d094e0e7211bc4c1046e13222cbc3c707b62bda2c6c18f03322eb22c3cc350b0b099c17682be8aff3b841e1443f89ca11dc21f40b1816215fc73f40b189ca0e7473f84770161086e10d82e48b070484727457f86760e622a8c0e519d105c60f8817080c70f4c031449985ea1752118c49904610fee2678c3907f503de2a880f68af7133c3384249897a09222b8cd9d0a91142e29a856c892f125c24f850a8acf382c0538085073914865c18a9d027e2cc21ddc56715f629ac09f8b54841f0eec290820f042628aa290c52114590eee1dd813f0ae2083c1098aae8ae32acc1088b5c87770eec58282111549159e2b38aeb027629122b3c1450272296a2afc04500960e62255cc9b0abe1a546588c1b0c3d089e2578c891b85086e10d8227095515962578c871b85158e5908a8d027e2dca284c509161915761a38bea846f04fc11b40638cf6018c2e7454f81d635ba0f2c4cf03c903be29880ee813b044c04e454b8a9e3b7a206c4b50819151608d82c6839712c40e54055882a0152296c2d919550dde08583768a57107c39f43c782260f1a041c4a70105149e2698ebe8937249424d89708a4b2c8c5ba813f151d14861088a748887033c22145058a0a116c63c451f9c0a382a28dcc81190a093a282c45b040212841cb44f189221264117449b828e04e44a8434f847e090443d41a7834e2bcc24d8b16834f14145cb813916d504f64ee813d128905c60d3817084db30fc13640ab815613c41a78a4d02962b721a7c143028228da0bac34f1cd905c60b881748a332a9c517813f1569137e0a084de870f0e1c5ff42f985f22b3c56a4283859e0b340fd8282897f2c740a38b9c880b032406a8ac2871f130425f8141046d033606680cf178100e601c8b9c825b04b41c7840515d9026e04d82cc8a2f12bc25887d0870f0e1c566448b891604ec09c8a3a88d72e04597813f153507de2358ae503ee2d3a235c46b03ee04ec51f446b88d62bd20aec15d053914260a28a828a0b126c0a08b4c8a0704e45b740fd81fa297a27dc3471cf513c634680ab027a052451a44df8296294a26cc13f151510160a28a5c85030a0420282810802218a266c139163513265418a9f09f22a4a260cb0d1666) (ReplayFast.packedGroup 6 0x4b402f400783d6164c6eb8007080e07ac04181b108f2164c1ba849701c2029a0f5c1eb06c3016402b815683ef164c2a34083810607ae2c98d0e816f1c3c57786f6800f001c21a4083836211e42c980dd014e101c2c980b701063bec2718b5b085a028c21140b781ba164c1f7846d016d020e2c981b10a020fbc2a38c0503ee07ac0418364869b09342184015883a00520e1c78f03850d262138006858f30ec60d84150d050ace126842e846708cc43b42ad883e374c1b842a79a5609046564293825616da144c815047e21da12ec413103108ce42b841310c101566c082331b020154209884284a3312c57f424d8812001a121c5a9079e0db2119c0551089088620a884c843704ac4194003800613220fbc003090907a60018da08387000c72741bd800611ea0d1c00303d1058e001823281db000c076415b8006056a041c00301050206001808080ff000c03f40898006022209cc0030779046e0018d4a8227000c1ee41118006143a07ec0031b7503560018dc88197000c3aa40b780061db2059c00318c102b60018532814f0a5c2a340958006378a003c407000d02160c987a080e704ac413401981a62d92008c69518361a743368dc519421a441698388800f000c00c8555000e0efc008841d012a0a4c61e40118006006418f8555000e0efc008807305123932039c5891c72119c3d98433081e044200cc085000e00440398019084a106c1b083ef014e02b43e887dd01661fc2056c42507de02b43e587e90faa02ce1d08a16815b103c1fe80ad0f9e145c09c40a782621f4c3e387df049a046c3f94073810a00441fe87b700e61f443f587e50f8a104c1d78c9f0cae166c66786ad014e10cc2c98eeb0fe1029e3f584130a7a10946a787bf04ba0b5c24482ac80e7001c00880850f6e0efc1fe80b30866164c153830100e604c42e680a705ca002400184f307320e5c05b84a7069a115a053cb7117da2c7c5cf80a717dd02ce008808507fa103c21280cb04a202ca065c4250f6e353c06587c30fc204d43de40cb8f4e02b620783ff0f65029e1cf86450a8901ce05387cb0fd21f843ea80731e0d029e2cf80a7090612bc69087e2814f156c09c87da813b0a9c3db40958bc61084297401180220d242c4843280e718c40b14011800e0efc1a484330b260ff4042813100e6004400cc00900bd0046180801102620254166854b0032090c43a4019834612bc267821b0a2a14742b683cd003102560018da119fa35741518ed9093a129c0f781fb0012088404e848b08ce03f41dd81f701960e5c06a8416802321dc42087090e1a21e443288351ac212ec17f83430d3a1a541fb8633196230ec0b18363099a3bbc1598419012a0ecc1d881bd002101ce16780a50902070c2a58113014e3a9c06482c700e616f432188c511ea02b41c1820904260b945e74349810a0d221b0c425077e04b42114349884a353c2b8408580060214003412d8006151c040800907c902161df8c34800f04b43da812d010a001c2c58433081e323c3d587ad0f4e0b6e65f859b0d3e12dc3d741c3814a392c26f412d810a001c2c584e31bbe04c4030812d03860b3a042c007010a164c21942a78f56104c3d64085810a001c1fe842515fa0a9a059c7cd0166158434a8c1b1876330c341882e854f1ed4128840f0f9a02cc2b085990d4e330c3d840b38fa61fb43f780b30fcd0a960678158803320a400c8850841b21642098862810f097c14d408595fa001c2c9843307de108c0438131041a0b340d8854708f20a9c1a483c5014a14c472580a7010a10fa043c003000e164c219842309ca09446a78c350362151c1db83b908f20a9c190834905a23a4416d84c9010e0e6a131ccc310bd09162678c7b1b85090e43c84cf0b0d001e00387b315fa090c0d188748487090c219858910ed090e1e283ad10ee31cc43a8861081e0ff445583f30447166c34f8d3710d1068e43081d910ad04e62ad83ff0f91046e1d0894c800f2bf4003811b0b121eb43d387b50f561edc20983fe82372bf400385430866103c23381118a2e1eb43d387b50f5632fc1ff86530f6e19646398ec10f51001e1e28007034616240018529075a2bf41fe870910ca210438688790686370c34e86950d4218cc658859d07f23bbc09288350b0a0b4c111811b0a920a7c2c182ef05e204441228243027204ec2d3836109f22caa111c3fd1b861a7432c84671ce60b7440a41a3875a0ff42198543081e119c0d1887910c620fc63984b106d2213432986591d81068e2578dc30d3a1a5432c8cb1034631cc1118c5506d220da111c83b1d8221120d1c86506d22102003c3c515fa0ff426784a90866001c2c38003078a14a457e85830a92119c1d6821b034604947458c470552021c6e186951962306c1ed421b899e370c34a8cb11836086c29e8eeb18fe0b5c415421b907220a47778850834716146b482d308a1001e2678afd0b0e000c2b7852915fa0ff40d185491db20a941318131059a001c05284810802124424f84f90b7a086c63a822301dd098e1fe8531075a370c34a8cb11836098c15d81cf024a311c154808707b70f6c41c8eab10a10f6e267853d18ae19c44228ee3073a13cc4054263899e0b4c1468c810af214f404c80551c86210a0d1c4cf0ade14c42948afd08ce15041ed829905360b4c0bb8c2f04c60b9460c8855107a)) (q (ReplayFast.packedGroup 6 0x306c771853d0f561a7432c87b31ce6119c6ab8e3a821b155c07e809b0f6a059434e866d02261edc0c982dd004e1ec404c8c9703ea1ecc116817719261eba083c09b0f6a059434a8c3b1836044c3db81070d061e92083c09b0f6a044c3db81650d2a306c0838d530f41041e04d87b502261edc0b286951836330c08640b39b4a1ec204dc4091c0a1e7c083858f009e026c3d98241016600040c98254821b064c3d84107820e08743cf41078b22075408687a702261edc3d981cb020e1e920c0c42508560562086c79f098e102c6e787b302261edc69c87a5021a072c3d3417982221eaa089c589019b38e4233838b0f6a044c00387b302f239cc066417987161ed433f859902cb0b843d7412d847e0002089c1130f4e04b4089840f0f5a0e2c16d87b4825b10743d541139a5a1ec408981650f56309c09686970f51044e08987ab02cb08a4696852e82271eb42088c770f51006e00d811280c7006c031416380360d320acc01b056502de00d8348814b006c12640a380361632001c01b0005021e00d84a480e3006c0b1405d80360682009c01b0025016e00d8e3680b3006c1764057803632da025c01b0551012600d8296808f006c142404580360962015c01b00550076038801b803a006c02c805702ae1024217401d808a012c00d839900b2015c02d805d0092011c37187071c9200745c586f0808f028c04380470dd1021e022804b00360e6437140478092333400d804b008a1c1c37e801d062205640238c010742101c36e40478096011402383d10301006e051801b0d72016402b805b00ba029438086b10dd23924666819f010d029620780a300361ae402580450e021ba4267853d014a1b8c3788573064a1aac36e8659056213ec37e86d703161bda052c0a30ade05e2043c6fd0dc61bc40d481b10db50126380801b86c21a8c00d401d8d72100c378401b803a021c16981650036077405b86fc803b07742ac80490d7202940038e0e803739d466686b90096007400d841d083e162c09781b10dfa1ba437186db0de20c440958b768093012416641dd8b221c1a0e6cc111416301a0d8c2df010d067e20f855e830316b45fe416f9c6217740ee408784ce1a2a023c04b008a011c5a283831555012602480470546021a0b2c04b009213842324159833e2b420aac23b1121051e59c8bc707a22f0a096cdad0a85044e213824c821b12cc0dc833f06bd033634787a0817f30ec155856f0f5a1734163868319421ea404e8caf0f6102f60cc819d09f902ce3d7834b0f4502a612a800080c733140c28c1909da06040e68319062609a40828d62806b044c14e402987261252005c33b0a06117c014400180022f1408b8b0c80032f14586800b085a000459d80351376020201ac00b1792000459d80351cf22d8c03182530166106c0548bc11a121012059c00b085902a60008b3b04a60f2c08f80eb00162f24735841b178234241ae815906a20d6c13b4063801610d201ac00b0b82175c01a8b8f028e08f201ac06300022cec01a8a830b8e18bc2e2803113762f0419983eb079637ac0548aad18c60e9414a80b2815326ec07e4063806a2a0c4dd8bc101fa101201ac5c70c5e17142d8800b1792000459d8bc1086a0ccc1ad811f07d602f41e5844680172f140008b3b008e0934213800b0796000459d825316c62f041998bcb13762c340318a8301ba03f45568ac3080a0e0c6c180af0b760d4401a80a880c7000459d825316c62f0409f8bcb00c62b0c1c187a918ee0272031c4410139002e0008b3b008e09345e08333084e2f2c4dd800b01fa2b0c20283830a9e2d8c03d88f50b7633b40eb83eb023a2eca01acb0d03ae00c408b8bb3177607ec13585a48017000459d8047049a047c6db80011676011c1268a83084e2f2c5e08ac3070639445868117066600d42dd4001978200045c780d3021a2c34005850909320552005cbc5161a00045c780d303d626ec19980fd049a2b0c025806280032f040008b6301d2002c2138bcb178a0f4405f403599da0faa005cb0d00022d8c5e48141021603a45e080f90b7e171446285b1178a10b41998e3507960f4c5df800b177a0d5c05e8a8301ba3954202816f0361002e7178495158610147314001961a002c5e48bc100022b0c08580e50515002e5e0842717962f14586800987a20ccc2a84001978226ec07e8d0915060de40668b0d021603940008bbf064e002c0048bc880170d6c0a583a71dba03e2004cbc100022efc1938b0d01ca109c5e58bc507aa33a2000cb0d137603f46848001177a0e545e580091506101c5e48ef302960ab404e4001961a03940858bc104fe26ec1b1800b01fa2a0c06680011792109c5e5812d1789002e5e08b0d021603941b1827f065a00d401f8405074e2d9431e863b0312170c3108377060e0c0c138816500162e9c6d782f486c70de46848ac307062f2c2138bc905170a2c17aca8302de3102145c14b1ada399a13fc35106b209de7748a8283d707ac5c7423d84ee2f020f5c151086905be5e0806d023e048c08480dd02dd018e5df835d00c505be5e28b0d066610145d98b3b021e2e9c0b782f50b7d05be1bb8271177631140fd816e821f039408782731ced06c608580e504fe03e40c485c707c218bc6788bbc825b0f440ac40a7836a08f4293408385160f8a02fc0070b260fbc1da8afd0012) (q (ReplayFast.packedGroup 6 0xf605584d7023e2cd403783cb07a20f4c5bf80bb0a4900e60368199032a2d840128b588063033c5bc4029821202ac08f8b3515d2296407284d7005e066c1998b78804b07bc13e8e9900ce013c13a401d80d2096a006c00d003a27a407e8029001b00e458e800d1686042c01e80250ad601440218bcd021e2ea45f08031007e006c2cb85af02a600040cc85a680a3029425f4043801a00f42b580250036075c2d7403d80722f840068b430aa22c7201cc05717c100965f0800d16862c74072803f004a38f45ee4025801a2d0c58e80e5021603e42e3862f17c201441f84021802221642018850801b00e45ee800d17ce00945628383004100960088b1d13d203f401284d916dd00865f08b1d022e2f74199811f02ae3a8406c80dd00022b14545804317a2084c01e8199031a00845e6404380020a3c14a8bb1074a084401e40259bea009c09b400d801a0094014ca8b019e2f72012c00d13d203f400ecac501922f72006cbe1001a2a2c0128b6f163a039c0408bcd023a01ec00e8bd900860ca470f8199032a2eec0b88ba8803b00945b780e7010a03740408bcd023a01ec08f8e5500ae2ab470f8189033a087c5f4400d81022f345f0811d004a01ec5b78085023e01845ec83df00ae39ac0718b1d17ba00341ac8bd30052007470f406181022f345f0811d065200bc021806118c617140128b6f1b362c72030c02516de01dc03d8081003a01845ee4025810a094c0758d6f15160f7c5ec8081179a04545f083cb084e2f945ee835b004a0a92040c9e9010101ee04284270b2d01d608f8db680c3081c5e940398072004202ec1d5015100765e68195003a2ea201cc0610a9e00e202bc33317b900765e689e9031e06640ce8bb1177600745f4402980862ab47178bd8804b0de41c08d09158900861488bb0803b183c132815a801b110c6cd400993b200744af89d7122e00844e8800d126200fc01880e50012277c02b83cb07a600944ea88fd0672125401482fb01920de402e807500f6238c4a18ee9037a39ba02ec43d087616e202bc00d12620ccc02b4009801a0024498401d93ae034c48b800d126203940a88c5b0039015e33d85d1033e397a012c02113a2003449883cb07a638bc4ea402193ae008421d84370889008648b86230b92003407f8930803b02944ed400d833e00344cb801d02420a3c4e7802113a2245c0128189032206344f189a700ae038406d80df12be23f44718145042a0312012c9d9004a0ccc4eb4025887a10e4006899702f610dc00e85e90c7e178448b8031004227440908041033e168c061805d08ea278a010c91713b20cbc00e828f139e04840068997033e10f421d84390362189c31186290bc218ac2e3817b02fa06440c68209042a278c4d388fd058a036c19d8d1f13aa250c18a8d9b06f2348c471401d937a00344cb818f087a10e40bd85e50b8227642f4863f03d6278c48b8d510bbe00744c081a51bfa00940108041033e03d40b580f881eb37f40128021006210f421d843701ea165409789431b6a04a409388a6834b37f40128021033e03ec0b5c0e7025e250a00ec43d086e09cc0b5400d852a273c14889bd13b235440ee866f001a27440f589e3034a0cf417382e9134e257c08f80e1003907ae21c8437033a0cdc23a400d8522354448b89bd13b210ec21b832f060a189c31485ab0b8e00320eec917137a10dc2e085df001b003462e8980836310ec21b830483431134301419f93b2045c48b410386660f440814179823216ca0b2cd6b1d42021209cce9102e5044e1f6858f0596375c6e8410d877209bc05641078a7a11ba082c25d103503c61e18dd1079102a627a8241015102fe1da85cb187902d627980b48167048c6268ea101b238440f9409d98320b9204dc58f1ac902160528434809714dc25d8d268023044c3db80850f66133c04d87b500961e7c0b2869d0cb23a7404d87b5010a1ecc025879f00221e8476c87a31d121eba008c0b302261edc04d87b502ca1a5460d8ca100960b642e687a1004e0044168408581361ed40b286951836044c3db80850f42137404e87b10a760b6463f409d88ee044c3db80850f421374025879f01361ed40b2869d0bf6335c0bb82d919b5021604281ff0f61021604d81130f6e13543da81650d2a306c29d8c7f0b9a35a4661840f09ce38ec22a80f107d9012e04287a100961e9404d87b502ca1a5460d8113017e1eda042c1130f6e026c3da804b0f4a1ebc25a806a8097021408681c5020e103c08981790f6613142ff82010582067c3d08c0b05ba35a427381391c7602740e784550722012c08283e8833f026c3da81650d2a306c08987b71dc6026462e81d282f3099c042855701361ed40b286951836044c3db819f048e1e84771853d02f1067e042810d038a026c3da81650d2a306c34e866d0cca044c3db87b10132328477182d30f421ebc2348c931d2605dc0b084f10401021604d87b502ca1a5460d869d0cb2044c3db8239010a1ec429d84d51dc61e8412587b3095e37ec27e4085810a155c04d87b502ca1a5460d81130f6e3b8c29e826702f104360e28557020e026c3da81650d2a306c08987b7021a1e84771809904ce067c0fc81f503e20af47158c4f1c75067e08987b701361ed408687a102ca1a5460d8ee30132041c0cf84e108ee39020cfc1130f6e026c3da81650d2a) (ReplayFast.packedGroup 6 0xb64027880c809700240258511054e0794032c151081e0562025c2410966133c0258c7f1a4e1aac35386af00ca141c32c85990b3a06dc63e8dc305de0bcc1ad80bd02320a840d081da8013017403b8009009f009c416400980f2015c27a805d002200340c080090482075412a8bb914f2382c560804f11262252027c4cf0a9a0e8c0e485eb0a0e17d403e8c1b0c3a1a1c6a983d90172013c63e4079812601dc02b805d001a0604120807901020b4c16c882d004e30c46d9888e810722a401388948103133c179861b0c32166460d8c7f0a2214f478988c7012a22a203cc09300ba00440068181048207540a8826d050d01de02b84cf049221aa03ac05705a101ce0288d7880cb144c28882410966133c2a68c7f0a361aac35386af0a0e196432d85990b3a3a6c0c38c7d00f20d4c6e182ef05e6033c0cb814902f1017602b886b03aa015c16880110482133c42e84031b8a089a01dc1670cca141c13d803b08ce369440240578b1e102466484350812015a02dca69182e29fa00cc2d7099e36542ba8dcd05e60bbc33e8345017a046427e84ff08e20062029c1330aed0146431822110f1013e0638383066a3092012c0c100490126129853e807b009455d403584f202b2015cba31ae62a72011cbf104262b4a00ac2cf0019002e091800a800b001408f842b149600142158a97000a10ac00d8a9d000a10ac2478a92800b008c008800515220494027811f1492042400a8a9908522a6a00ac0c904690016092811f002200540a08a3f066600ac00282c2805710a45234023952a29040a08010802f27fc6ba8e13044a1314044401594920504519400b9d422c4400e815700b6004c0118015005610ac0058b110d1e16046ac857d18ee0e2c696828f092212841668aff0646080c27b824300a1002e215800101b200f4215803901b2002c032803d002e10ac00980530092017401a40658a62020a01ac55300ca00d410783990512201c20a880a80cb014c148800f07cd017611681851171012606c8b11051e0a3417280490ad20b2405a825080931244118403d812a002a00bc42b0a41002e215852108560ff40098b11053e05441198055046e0e64233803d0aae35a413383ed01da002c17e829d002e0b4c02e82f10092187430d809b08b619942cc807b02c23a4c0328080807b10ac0098233046e015458180390ad20b240ba803d09e60b94000823f100a158c16b8288807b154c0768dd707322c441ce844f01660eac22f82e502b900e6166800c80570054011815701b22c4400e805b058600ac01c826705760a345848557162210b42a080ad017e01541cc8e4305fa0c82015c58f0859005600a842900e9005600e84290a86006c011815700260364588805b1b660c2404888b9014600ac00a852280730b3401c4023803a2c4402d809f0262008c01e801b0792006c089804305a2023c039403d803a027c588805b1d4200f4745802302620adc10c801d162202a4215858f05a205cc03b40a9819610b201ec01d02ae027c7508b1100b603640548131056a160401182b70432030c1658111007a150c16882530176002c1cc80b08177030c6a6831d0163015417c8a9d181e2cc460881cd17f6045c1e340a988560f2204fc1311d420074588805b02ae027c2a0800c813f009c054828d051e004c58880b1001a10a4215809f0046117405d8e690486014453c814b160d02ee10c80be8163009c06c80a9051a0a3c10c80131622150c214809f004602fc73483990486014410588b0815304c415c8c3103a2000a050c22d020208ba04fc159014207f4151809e8143056469e81fd013f007409c40819b86227203dc20d10f101de22d807388c20c32009c0730b26001c02f8013189a038406c80b100eb006c078401380e6048c009807300ea038406c805f0b26006c73a850d08ee36b402a83ef03860be42c9805f039a210a03ac593000e03c2009c5930026150a039c5930109012640087fb08261fe2015c40707860ee4184802b025e34fc21183c9061601cc02484071bae004416780391cae069a039c4071bae3a4450f8049868e1184050804880df12e4285406d8a7a0ebc69486950ac211fc2418d2080d3132c0b68069038e028a034c4cb02da080c04f80a280cf162c65a40618b163bea02bcb110afd01461a78154809f009428c40438aae043201fc4db036500f61e28afd01dd00e60a1837e806300944a8849b009e241451184a7093a155c1ce8a0f070601cc4224025804a392c70584cb006200e40f681f501fa38740808d97045e00fc01e8043009f10a45124043997203cc0c28bf2807b0094705803903ea03f44d88031007a27ba01fc0251b2e106c0128e0b0202387472580d70aba132c17b802501fa00c44f78e0b007207d44d88075007b0bac4b84039804a00e403a813d01f900e601880251c1603f470e8101027a02cc1d44031804a00c41698e0b03aa03f470e851f0aae1554104822b05fe00a44d089dd0caa0b344c6827102d22bbc0b74031804a254407e402f86ce2182014c21b10c50096055807500520364235803114862b6c01780e906fe135c18b8157189a007419884290586128c1e880cf0666066c0ca8199160200941b54031805204fc0558075149211ac26b811708520b0c08184a2805302ac06c81570156296401e812306620dfc01880390051)))) (q (q (ReplayFast.packedGroup 6 0x1f46158ec3071a39c201bc02d0126022401b8024803300b40498089004a00640398343006f3c2469080a709aa01f200cc067004a0224049802d000e15ec00c8011024a023c6b48028805b011403180ad0102155c00b80250166005402c807d000e00dc016811b011d016626583ed00b2010c2ab8017189e00dc03c8083030601c2059c025012614f400b807b011202cc03e8193011e00643498177010502ce1aa86ab0cb2377400340ad8112024c01283730021013e27a81648027004c027405b89ea016a053c1ff009d028e27a8c16800f001c027405f80be013a04cc4f50511003e27a800e811b13d404c408383a6013a03cc4e1009d01de27a825480d3014c034880b082a00d601a809080d3010440a40538082202c40a8413101101462988492809f013c0488c7300a6215c02880951061014e03c8877016a2182028c87710c2023403c404f802201e443084030b4221dc056885704463c12012c0170105005600a80668047119c206885c802f018c2c4801700f2009404780230bf6026432c84d3095a13f4233818b00fa118c274817705aa356c0404023808200940088611011e02047648088802f16246f6802305a6323c04985890102138c029804f1df6022400b83af0a560244208834500a206e40dd806708da023a029c58900a631dc04840538022323c0498589011204c4014809f08222e0400d8b8280a30224040801100521852017c035012202b40398051074200ba01ac053076a106c0ac8d3f030200440d6800b001a130401a4053876a151c0c083c2805f00bc048841b02b2303c2158d3e805f0de404880371a7e0ff40178010808b027c00840378122013401b80730106024c00884d1064a022201bc037009a020c049809100c6101c2568dc518ae1aac32c801109a232541278067047201a404482c1068a028c1fd4037809a020c04980a7012201dc62b86ab0cda00dc03e8d4300c500de62b86ab0cb2199435484070a7a13d4031803708ce1524044829f075e0d141fd80f7024a02040438da505a6026402940378a7212b4224844b04f630ac127830102c2019c04782390782079c01b815f00890136026809101661a5460d8c570022168442840b3802202cc62b86a719323c14170885c81670b84429404d90b602444368535095e21940268010812302cc1338557022202cc020884f0122210c42280b583b20042059c0910026212c36f88270166213c2c4868f100e078c42340b3908a0244413808d837e0042023c04703460232058c80903262152056c589015900560588015100102c63fd8011037e1fdc0ec80950ff100562c4802305be0052036c41300d902b602e841d02c501260a8815880830b7c011402585c6008e2c4868f0b12338c01188610b12160400d802319a233dc277881100f221bc4258857019a100c0128bf115a6085422c8d668047162402480230162058a011c5891ab23ab42c48001019a13bc67b804119a202b455480b30282008c00d858081672dcc1098ab6815b2014404880f10161b4c0d488068093012405640b18b1202140588049809204c2058c589010a006c66880111d5a0e3c00e8b1108f902b62c48084809316246688cf7039e099c0248d58808301046b880a48153152476c800a80af000421481468027004c0fb405180ae014203dc05700f5029e02b88b68053015c014402180ae0082051c0570435027e02b82808137015c141409980ae3ac2049c05710b1024602b884c811f015c409408980ae218a041c05710f1020602b883280fb015c438407980ae21d203bc057104101ce02b883e80cf015c3ff406380ae21aa030c057059901762c4841d191e3be467c82291a5a124425083b500c2035402b82cd00b901862c48da280bb2c44756801515fe080c06e8e06809f138c03081af00cd012e1a08010805f012c2c48da30072012c2c48c13181e33e46478131170600bc1d0804f0256101c412404f80ae00a437786eb1056085c405404b80ae00e404a8131009600a417f84db009e20ac02f802f095e09146e1806b05a61a7434a880b0cb2306c0318262809f015c2d0802880972e0c0c08b7e8063086401840419ae210d201cc057016e34fa00ac057002900ce02b80388033002402e803300ae0062019c0570012017401982d9099e31fc23786ab0082141c0ef8072806714f4004803307b2054402782d9009622cc41c84eb0cc61aac6bc840f1af500ce02782d90966187405384eb009622ca00cc1b5005a090425980330f2e01cc4678019013220ba039c04f05b2090425984cf18fe146c26186a50d5611cc23881190a0e19641d183d718f90176004802d009e072c2a684cf048210dc02e86ab05b2320429e805700e6026400482d90a9a133c120843700ba1aac640853d00ae2164025c04f0636012a039c8a3105e0c6c452405d836a141c06883a2809f06d416c84370966133c2a6804f1d8619fc33e8675183617dc6bc838504ad013e0da82d9086e12cc267854d009e1aac6bc837b070619d42fc8b46809f06d42fd8c1f06fa095a025c56f05b2012c35580728097141c32c8b890172371444d40098966017402b80090396012c04182d9036a013c05c8c6f08ce22ec03b88d118420d0c46640779c86355c0bb8107118d013e02b805d0012072c02580830cfe17b475c8010809700240e5805d0096) (ReplayFast.packedGroup 5 0x205c6d4869d0cb2002400a8ddd007620ba004c00f100a001441a80070002205c6d4869d0cb212bc0e0800d08d20dbc004400d801e20140068181000a20d426780070002205c6d4869518361a7432c84af105e33141698c810a7a34fc414400d800200ca004c1c1099e001c6d4869518361a7433686650a6e12bc29d8cc308d2324c6518453081e112c01f817705a60c3c0b0809101421412002c5890d1e2014027812c8003003c0008005106a0a8c18f4005801e00040028829000e00440ec882a800b0004002800f000e0ed400881e9005220aa000c0411aba004c160800d014600042148015048200442ab8005000e34fc026800910ca216c20180ed00ad00260028d3f0582028c0a880150482001c25e801104c214b400b805309e6002404f80190ace025c02d40098c0e00240d682050a91005e2678241000e2f1c00b8020801b0b0400a8011000a001c0ac840f0072108c1bc800d0806219442884cf002f14f40378008801b00541208007097a00446e1869d0d2a141c6588c1b001a219442d83af0d8232fc1f98125091a121c0f08565044e04ec19a80af007900366a98cc31e0e02c2000c2c1002a00040424005800a0ff40078007001a20ac00b8835095600d200bc05d014900362ab807f000b00441fe800f000e0014414882b00da20d4203882509760cac00b40058302003413882c1080e0012000c24101460002002c00707fa0054334869f0ba612f40c080a502a2006c0088d730032025c0a6814f152600ac54b800501ce045c07d81570b7e0364462838714610066003883b10720cac036809118e62102007c0190302003c15581310022009400380610526219440d81351a7e2142007c02f1622007400c802d04be008c01282ab00263b642a080ed01160a6414d800f013900be12f82ab0262004405581a70546026a016c25f0222008e00c8007004606040088029880600c2011c02510ca006416b8529000e004c257818100d60f0440583010046001c76c8da51036217c29b8ca28047008c00340258b12006600682ab1a9e018200bcc730121001e003805f002e00bc0034017804a022400b8091005200b404040178032001c00b808f011200dc18d807c806f06ec01284cf0a76363c0084019800e00dc657807d003211a40314019806e001c657807d09e60d1c00c80250cf20c3c20d8396806f0244014808101120094016c2af002100a604a80068033001c01282d7002f02540404007802e0224012809300f614f41d7802d1e1634a4048867d003200dc2468483090e0d0c68a867100e61aac09284cb0bf6001c00880290aae099c0e28d69057e313c047808d05a6)) (q (ReplayFast.packedGroup 3 0x1c25785110a7a14ec789869d0cb230ac00c4009800a001c004800f05b2005c29b81ab0a7a14ec00cc0950161005e00782d90012001400384af0002200c0c9881f19861a9c2cc804b1035003e0048001000e0794006c5350a6e2072004c467000a103c007800d0012001c25785371b521a2465186a10a7a167405880491e0500360028467081e0034007c5570222014461e400d800a0b6403482d30082000402a82671ad21e640bf802700ea000e0138d6909e6155c0218047000500260028001012a0412002c0070002003c40b8da90d42167434a8c1b000a20d400482d91aa601947814009801e20b40038001001e) (q (ReplayFast.packedGroup 2 0xeb46d486a10b3a1a546588099102a007c233854901520a7c21782ef081e0b4c1fa8125010d00360028001002a01d4120802700ee2ee2005c0010022151c005808480130024267800500820004003800f04ce0254026800d0d1206ac6f282d305b201a400a80870f3205fc001400d801a001a007c009000a) (ReplayFast.packedGroup 1 0x26001404a8007000a0104026800910ca002c0c080110806003400082dd039e000a000c0050082002443280070002208c008840307da))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18576 : (runProg 6 (evenMask 217) (s18576,get4 s18576 0) p18576).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4049 := (m.poolC true [14, 21] [1] 0 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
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
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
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
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 45] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h30 h32 h64 h74 h78 h79 h91 h96 h104 h106 h109 h112 h114 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u108 := (R u124 (R u112 (R u106 Z2280 106) 112) 124)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u106 Z2975 106) 121) 124)
  have u123 := (R u124 (R u121 (R u91 Z3029 91) 121) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s18576 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4920 u15 15) u79 79),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1125,(R Z6630 u104 104),Z1125,Z1125⟩,⟨Z2357,(R Z7820 u104 104),Z2357,Z2357⟩,Z3566⟩,⟨⟨(R u65 Z206 65),Z5086,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R (R Z1337 u74 74) u122 122),Z6827,(R (R Z1337 u74 74) u122 122),(R (R Z1337 u74 74) u122 122)⟩,(R u53 Z2722 53),Z3828⟩,⟨⟨(R Z515 u15 15),(R Z6077 u104 104),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1712,(R Z7091 u74 74),Z1712,Z1712⟩,Z2892,(R (R Z4108 u15 15) u79 79)⟩,⟨⟨Z956,(R Z6361 u30 30),Z956,Z956⟩,⟨Z1984,(R Z7394 u64 64),Z1984,Z1984⟩,(R Z3260 u123 123),(R Z4633 u109 109)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4950 u15 15) u79 79),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1161,Z6690,Z1161,Z1161⟩,Z2444,Z3620⟩,⟨⟨Z270,Z5417,Z270,Z270⟩,⟨(R (R Z1418 u27 27) u60 60),(R Z6888 u74 74),(R (R Z1418 u27 27) u60 60),(R (R Z1418 u27 27) u60 60)⟩,(R u117 Z2745 117),Z3879⟩,⟨⟨(R u68 Z580 68),(R (R Z6146 u74 74) u104 104),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1815,(R (R Z7144 u64 64) u74 74),Z1815,Z1815⟩,(R u57 Z2926 57),Z4182⟩,⟨⟨(R u68 Z1002 68),Z6436,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2033,(R Z7460 u64 64),Z2033,Z2033⟩,Z3351,(R (R (R Z4734 u15 15) u78 78) u79 79)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z5001 u15 15) u79 79),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u32 Z1197 32),(R (R Z6743 u74 74) u108 108),(R u32 Z1197 32),(R u32 Z1197 32)⟩,(R u121 (R u117 Z2550 117) 121),Z3719⟩,⟨⟨(R Z333 u79 79),Z5752,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1531,(R Z6972 u30 30),Z1531,Z1531⟩,(R u117 Z2781 117),(R Z3988 u78 78)⟩,⟨⟨Z659,Z6234,Z659,Z659⟩,⟨(R u53 Z1874 53),(R Z7254 u30 30),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u124 Z3096 124),Z4266⟩,⟨⟨(R u117 Z1053 117),Z6502,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R (R (R u106 Z2183 106) u108 108) u122 122),(R (R Z7677 u64 64) u104 104),(R (R (R u106 Z2183 106) u108 108) u122 122),(R (R (R u106 Z2183 106) u108 108) u122 122)⟩,Z3413,(R Z4798 u78 78)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R (R Z5032 u15 15) u79 79) u109 109),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u121 Z1268 121),Z6782,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R Z2660 u123 123),Z3776⟩,⟨⟨(R u68 Z377 68),Z5986,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1594,(R Z7057 u74 74),Z1594,Z1594⟩,(R u117 Z2833 117),(R (R Z4078 u15 15) u79 79)⟩,⟨⟨Z864,(R Z6310 u30 30),Z864,Z864⟩,⟨Z1948,Z7339,Z1948,Z1948⟩,(R (R Z3182 u30 30) u64 64),(R Z4490 u114 114)⟩,⟨⟨(R Z1100 u30 30),(R Z6558 u30 30),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R (R Z2236 u108 108) u123 123),(R (R (R Z7762 u30 30) u64 64) u108 108),(R (R Z2236 u108 108) u123 123),(R (R Z2236 u108 108) u123 123)⟩,Z3495,(R (R Z4868 u78 78) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4928 u15 15) u79 79),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1129,(R Z6650 u64 64),Z1129,Z1129⟩,⟨(R u112 (R u106 Z2386 106) 112),(R (R Z7835 u104 104) u108 108),(R u112 (R u106 Z2386 106) 112),(R u112 (R u106 Z2386 106) 112)⟩,Z3587⟩,⟨⟨(R u65 Z213 65),(R Z5182 u114 114),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u91 Z1368 91),(R Z6845 u30 30),(R u91 Z1368 91),(R u91 Z1368 91)⟩,(R u53 Z2729 53),Z3833⟩,⟨⟨Z546,(R Z6100 u64 64),Z546,Z546⟩,⟨(R u106 Z1743 106),(R Z7114 u74 74),(R u106 Z1743 106),(R u106 Z1743 106)⟩,(R Z2908 u104 104),(R (R Z4117 u15 15) u79 79)⟩,⟨⟨Z970,(R Z6377 u104 104),Z970,Z970⟩,⟨Z1998,(R Z7401 u30 30),Z1998,Z1998⟩,(R u124 (R u112 Z3296 112) 124),(R Z4677 u114 114)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4970 u15 15) u79 79),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1165,(R Z6706 u64 64),Z1165,Z1165⟩,(R u112 Z2490 112),Z3641⟩,⟨⟨(R Z280 u78 78),(R Z5575 u114 114),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u124 Z1435 124),(R (R Z6900 u64 64) u74 74),(R u124 Z1435 124),(R u124 Z1435 124)⟩,(R u117 Z2751 117),Z3883⟩,⟨⟨Z608,(R Z6162 u74 74),Z608,Z608⟩,⟨(R u4 Z1827 4),(R (R Z7163 u74 74) u108 108),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u121 Z2940 121),Z4198⟩,⟨⟨(R u68 Z1010 68),(R Z6454 u30 30),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z2055 u48 48),(R (R Z7530 u30 30) u64 64),(R Z2055 u48 48),(R Z2055 u48 48)⟩,Z3357,(R (R (R Z4740 u15 15) u78 78) u79 79)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z5007 u15 15) u79 79),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1211,Z6760,Z1211,Z1211⟩,Z2581,Z3729⟩,⟨⟨(R u4 Z341 4),(R Z5806 u114 114),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R (R Z1547 u78 78) u96 96),Z7018,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,(R u117 Z2788 117),(R Z4030 u78 78)⟩,⟨⟨Z667,Z6266,Z667,Z667⟩,⟨(R u117 Z1903 117),Z7295,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u124 (R (R (R Z3102 u108 108) u122 122) u123 123) 124),Z4294⟩,⟨⟨(R u117 Z1062 117),(R Z6514 u108 108),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R (R (R u106 (R Z2188 u74 74) 106) u108 108) u122 122),(R Z7684 u64 64),(R (R (R u106 (R Z2188 u74 74) 106) u108 108) u122 122),(R (R (R u106 (R Z2188 u74 74) 106) u108 108) u122 122)⟩,Z3422,(R Z4838 u78 78)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R (R Z5043 u15 15) u79 79) u114 114),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z6789,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,Z2667,Z3784⟩,⟨⟨(R u1 Z398 1),Z6002,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u32 Z1612 32),(R Z7064 u74 74),(R u32 Z1612 32),(R u32 Z1612 32)⟩,(R u117 Z2843 117),(R (R Z4088 u15 15) u79 79)⟩,⟨⟨Z885,Z6322,Z885,Z885⟩,⟨Z1968,(R (R Z7357 u30 30) u108 108),Z1968,Z1968⟩,(R Z3206 u122 122),Z4506⟩,⟨⟨Z1104,(R (R Z6568 u30 30) u64 64),Z1104,Z1104⟩,⟨(R Z2241 u123 123),(R (R Z7768 u30 30) u64 64),(R Z2241 u123 123),(R Z2241 u123 123)⟩,Z3506,(R (R Z4879 u78 78) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4933 u15 15) u79 79),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1135,(R Z6662 u104 104),Z1135,Z1135⟩,⟨Z2412,(R (R Z7847 u64 64) u108 108),Z2412,Z2412⟩,Z3594⟩,⟨⟨Z225,Z5281,Z225,Z225⟩,⟨(R u91 Z1375 91),(R Z6870 u104 104),(R u91 Z1375 91),(R u91 Z1375 91)⟩,(R u117 Z2737 117),Z3866⟩,⟨⟨(R u4 Z555 4),(R Z6118 u74 74),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1782,(R Z7124 u74 74),Z1782,Z1782⟩,(R u57 Z2914 57),Z4122⟩,⟨⟨(R u4 Z980 4),Z6394,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2016,(R Z7439 u108 108),Z2016,Z2016⟩,(R u112 Z3304 112),(R Z4692 u114 114)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4975 u15 15) u79 79),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1178,(R Z6730 u64 64),Z1178,Z1178⟩,(R u112 (R Z2503 u108 108) 112),Z3671⟩,⟨⟨Z304,Z5721,Z304,Z304⟩,⟨(R Z1471 u30 30),(R Z6922 u30 30),(R Z1471 u30 30),(R Z1471 u30 30)⟩,(R u53 Z2756 53),(R (R Z3898 u15 15) u79 79)⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),(R Z6193 u30 30),(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨(R u4 Z1834 4),(R (R Z7171 u64 64) u74 74),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u121 Z2944 121),(R Z4222 u109 109)⟩,⟨⟨(R u68 Z1016 68),Z6480,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u57 Z2100 57),(R (R Z7596 u30 30) u64 64),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3376,(R (R (R Z4746 u15 15) u78 78) u79 79)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R (R Z5021 u15 15) u79 79) u109 109),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1224,Z6768,Z1224,Z1224⟩,Z2623,Z3737⟩,⟨⟨(R u4 Z351 4),(R Z5855 u114 114),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R (R Z1552 u78 78) u96 96),Z7031,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,(R u53 Z2809 53),(R (R Z4050 u15 15) u79 79)⟩,⟨⟨Z758,Z6280,Z758,Z758⟩,⟨Z1924,(R Z7302 u108 108),Z1924,Z1924⟩,(R u57 (R u53 Z3123 53) 57),Z4312⟩,⟨⟨(R u117 Z1069 117),(R Z6537 u30 30),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2196,(R (R Z7740 u30 30) u64 64),Z2196,Z2196⟩,Z3430,(R Z4847 u78 78)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z5049 u15 15) u79 79),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1288,(R Z6796 u30 30),Z1288,Z1288⟩,Z2678,Z3800⟩,⟨⟨(R u65 Z431 65),Z6022,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),(R Z7071 u74 74),(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,(R u117 Z2847 117),(R (R (R Z4092 u15 15) u79 79) u109 109)⟩,⟨⟨(R Z913 u114 114),Z6336,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R Z1972 u104 104),Z7367,(R Z1972 u104 104),(R Z1972 u104 104)⟩,Z3230,Z4538⟩,⟨⟨Z1114,Z6594,Z1114,Z1114⟩,⟨(R (R (R Z2268 u42 42) u48 48) u60 60),(R Z7793 u64 64),(R (R (R Z2268 u42 42) u48 48) u60 60),(R (R (R Z2268 u42 42) u48 48) u60 60)⟩,Z3531,(R Z4899 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4943 u15 15) u79 79),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1153,(R Z6678 u108 108),Z1153,Z1153⟩,(R (R Z2426 u15 15) u48 48),Z3614⟩,⟨⟨Z249,Z5312,Z249,Z249⟩,⟨(R (R u91 Z1390 91) u123 123),Z6878,(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,(R u117 Z2741 117),Z3875⟩,⟨⟨(R u4 Z563 4),(R (R Z6130 u30 30) u74 74),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1805,(R (R Z7134 u30 30) u74 74),Z1805,Z1805⟩,(R u57 Z2919 57),(R Z4166 u114 114)⟩,⟨⟨(R u4 Z987 4),Z6418,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z2025 u104 104),(R Z7450 u30 30),(R Z2025 u104 104),(R Z2025 u104 104)⟩,Z3331,Z4706⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4993 u15 15) u79 79),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1182,(R Z6736 u74 74),Z1182,Z1182⟩,(R u57 (R u53 Z2518 53) 57),Z3689⟩,⟨⟨(R Z328 u79 79),(R Z5738 u114 114),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1495,(R Z6936 u30 30),Z1495,Z1495⟩,(R u53 Z2760 53),(R (R (R Z3976 u15 15) u78 78) u79 79)⟩,⟨⟨Z653,(R Z6214 u108 108),Z653,Z653⟩,⟨(R u68 Z1848 68),Z7234,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u57 Z2955 57),Z4246⟩,⟨⟨(R u53 Z1032 53),(R Z6490 u64 64),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z7648 u30 30),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3384,(R Z4764 u78 78)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z5027 u15 15) u79 79),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R Z1233 u96 96),Z6775,(R Z1233 u96 96),(R Z1233 u96 96)⟩,Z2639,Z3756⟩,⟨⟨(R u68 Z365 68),(R Z5958 u74 74),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u32 Z1562 32),(R (R Z7048 u74 74) u108 108),(R u32 Z1562 32),(R u32 Z1562 32)⟩,(R u53 Z2819 53),(R (R Z4058 u15 15) u79 79)⟩,⟨⟨(R u1 Z814 1),Z6298,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1937,Z7316,Z1937,Z1937⟩,Z3158,Z4414⟩,⟨⟨Z1095,(R (R Z6549 u30 30) u108 108),Z1095,Z1095⟩,⟨Z2215,(R (R Z7753 u30 30) u64 64),Z2215,Z2215⟩,Z3471,(R Z4854 u78 78)⟩⟩,⟨⟨⟨(R u1 Z182 1),(R (R Z5056 u15 15) u79 79),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1315,(R Z6819 u30 30),Z1315,Z1315⟩,(R u124 Z2709 124),Z3809⟩,⟨⟨(R Z462 u42 42),Z6042,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u65 Z1692 65),(R Z7078 u74 74),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2878,(R (R Z4101 u15 15) u79 79)⟩,⟨⟨(R Z938 u27 27),(R Z6348 u64 64),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1977,(R Z7384 u104 104),Z1977,Z1977⟩,(R Z3235 u64 64),Z4606⟩,⟨⟨Z1118,(R Z6610 u108 108),Z1118,Z1118⟩,⟨Z2320,(R Z7810 u108 108),Z2320,Z2320⟩,Z3538,(R (R Z4912 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4921 u15 15) u79 79),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1126,(R Z6634 u108 108),Z1126,Z1126⟩,⟨Z2358,(R (R Z7822 u64 64) u104 104),Z2358,Z2358⟩,Z3582⟩,⟨⟨(R u65 Z207 65),Z5087,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R (R Z1338 u74 74) u122 122),(R Z6828 u64 64),(R (R Z1338 u74 74) u122 122),(R (R Z1338 u74 74) u122 122)⟩,(R u53 Z2724 53),Z3829⟩,⟨⟨(R (R Z518 u15 15) u27 27),(R Z6078 u104 104),(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨(R Z1734 u42 42),(R (R Z7094 u64 64) u74 74),(R Z1734 u42 42),(R Z1734 u42 42)⟩,Z2903,(R (R Z4113 u15 15) u79 79)⟩,⟨⟨(R u91 Z958 91),(R Z6362 u30 30),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1986,(R Z7396 u64 64),Z1986,Z1986⟩,(R Z3263 u123 123),(R Z4634 u109 109)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4951 u15 15) u79 79),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1162,Z6692,Z1162,Z1162⟩,(R (R Z2453 u79 79) u109 109),Z3632⟩,⟨⟨(R Z275 u78 78),Z5540,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u124 (R u91 Z1424 91) 124),(R (R Z6891 u30 30) u74 74),(R u124 (R u91 Z1424 91) 124),(R u124 (R u91 Z1424 91) 124)⟩,(R u117 Z2747 117),Z3880⟩,⟨⟨(R u68 Z589 68),(R (R Z6150 u74 74) u108 108),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1816,(R Z7154 u74 74),Z1816,Z1816⟩,(R u57 Z2927 57),Z4186⟩,⟨⟨(R u68 Z1004 68),Z6442,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2036,(R Z7487 u64 64),Z2036,Z2036⟩,Z3352,(R (R (R Z4735 u15 15) u78 78) u79 79)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z5003 u15 15) u79 79),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u32 Z1200 32),(R Z6744 u74 74),(R u32 Z1200 32),(R u32 Z1200 32)⟩,(R u121 (R u117 Z2551 117) 121),Z3725⟩,⟨⟨Z334,(R Z5792 u109 109),Z334,Z334⟩,⟨Z1533,(R Z6981 u64 64),Z1533,Z1533⟩,(R u117 Z2782 117),(R Z4002 u78 78)⟩,⟨⟨Z661,(R Z6253 u30 30),Z661,Z661⟩,⟨(R u53 Z1879 53),(R (R Z7256 u30 30) u64 64),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u124 (R (R (R Z3099 u108 108) u122 122) u123 123) 124),Z4278⟩,⟨⟨(R u117 Z1056 117),Z6506,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R (R (R u106 (R Z2185 u74 74) 106) u108 108) u122 122),(R Z7678 u108 108),(R (R (R u106 (R Z2185 u74 74) 106) u108 108) u122 122),(R (R (R u106 (R Z2185 u74 74) 106) u108 108) u122 122)⟩,Z3415,(R (R Z4818 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R (R Z5034 u15 15) u79 79) u109 109),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u121 Z1270 121),(R Z6783 u30 30),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R Z2661 u123 123),Z3778⟩,⟨⟨Z387,(R Z5989 u30 30),Z387,Z387⟩,⟨(R u91 Z1597 91),(R (R Z7058 u30 30) u74 74),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u117 Z2834 117),(R (R Z4080 u15 15) u79 79)⟩,⟨⟨Z873,(R Z6312 u30 30),Z873,Z873⟩,⟨Z1949,(R Z7342 u64 64),Z1949,Z1949⟩,(R Z3183 u30 30),Z4494⟩,⟨⟨(R Z1101 u30 30),(R Z6561 u30 30),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R (R Z2238 u108 108) u123 123),(R Z7764 u30 30),(R (R Z2238 u108 108) u123 123),(R (R Z2238 u108 108) u123 123)⟩,Z3498,(R Z4872 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4929 u15 15) u79 79) u109 109),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1130,(R Z6652 u64 64),Z1130,Z1130⟩,⟨(R u112 Z2388 112),(R Z7837 u104 104),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3589⟩,⟨⟨(R u65 Z214 65),Z5192,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u91 Z1370 91),(R (R Z6847 u30 30) u64 64),(R u91 Z1370 91),(R u91 Z1370 91)⟩,(R u53 Z2732 53),Z3837⟩,⟨⟨(R u4 Z548 4),(R Z6106 u74 74),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u106 Z1749 106),(R Z7115 u74 74),(R u106 Z1749 106),(R u106 Z1749 106)⟩,(R Z2909 u104 104),(R (R Z4118 u15 15) u79 79)⟩,⟨⟨(R u4 Z973 4),(R Z6382 u108 108),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2000,(R Z7410 u64 64),Z2000,Z2000⟩,(R u112 Z3298 112),(R Z4678 u114 114)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4971 u15 15) u79 79) u109 109),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1172,Z6718,Z1172,Z1172⟩,(R u112 Z2496 112),Z3642⟩,⟨⟨Z281,Z5659,Z281,Z281⟩,⟨Z1447,Z6910,Z1447,Z1447⟩,(R u117 Z2752 117),Z3884⟩,⟨⟨Z609,Z6170,Z609,Z609⟩,⟨(R u4 Z1828 4),(R (R Z7165 u74 74) u108 108),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u121 Z2941 121),Z4206⟩,⟨⟨(R u68 Z1012 68),Z6462,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z2056 u48 48),(R Z7538 u64 64),(R Z2056 u48 48),(R Z2056 u48 48)⟩,Z3359,(R (R (R Z4742 u15 15) u78 78) u79 79)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z5008 u15 15) u79 79),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1212,(R Z6763 u64 64),Z1212,Z1212⟩,Z2582,Z3732⟩,⟨⟨(R u4 Z345 4),Z5816,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1548 u96 96),(R Z7021 u64 64),(R Z1548 u96 96),(R Z1548 u96 96)⟩,(R u117 Z2789 117),(R Z4033 u78 78)⟩,⟨⟨Z670,(R Z6270 u104 104),Z670,Z670⟩,⟨(R u117 Z1907 117),Z7296,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u57 (R u53 Z3110 53) 57),Z4298⟩,⟨⟨(R u117 Z1064 117),Z6526,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2189,(R Z7686 u64 64),Z2189,Z2189⟩,Z3424,(R (R Z4841 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R (R Z5045 u15 15) u79 79) u114 114),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z6790,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,Z2670,Z3787⟩,⟨⟨(R u65 Z424 65),(R Z6006 u104 104),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u32 Z1614 32),(R Z7065 u74 74),(R u32 Z1614 32),(R u32 Z1614 32)⟩,(R u117 Z2844 117),(R (R (R Z4089 u15 15) u79 79) u109 109)⟩,⟨⟨Z888,(R Z6326 u104 104),Z888,Z888⟩,⟨Z1969,(R Z7358 u30 30),Z1969,Z1969⟩,(R Z3207 u122 122),Z4510⟩,⟨⟨Z1105,Z6570,Z1105,Z1105⟩,⟨(R (R Z2264 u42 42) u48 48),(R Z7775 u64 64),(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,Z3527,(R (R Z4881 u78 78) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4935 u15 15) u79 79),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1137,(R Z6666 u104 104),Z1137,Z1137⟩,⟨Z2413,(R Z7850 u64 64),Z2413,Z2413⟩,Z3595⟩,⟨⟨Z228,(R (R Z5286 u109 109) u114 114),Z228,Z228⟩,⟨(R u91 Z1379 91),(R (R Z6873 u64 64) u104 104),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u117 Z2738 117),Z3868⟩,⟨⟨(R u4 Z557 4),(R Z6122 u74 74),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1787,(R (R (R Z7131 u30 30) u74 74) u104 104),Z1787,Z1787⟩,(R u57 Z2916 57),Z4134⟩,⟨⟨(R u4 Z982 4),Z6402,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2020,(R (R Z7447 u30 30) u104 104),Z2020,Z2020⟩,(R u124 (R u112 Z3307 112) 124),Z4694⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4977 u15 15) u79 79),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1179,(R Z6731 u74 74),Z1179,Z1179⟩,(R u112 (R (R Z2505 u104 104) u108 108) 112),Z3675⟩,⟨⟨(R Z306 u15 15),Z5723,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R Z1472 u30 30),Z6923,(R Z1472 u30 30),(R Z1472 u30 30)⟩,(R u53 Z2757 53),Z3967⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),Z6202,(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨(R u4 Z1836 4),(R (R Z7172 u64 64) u74 74),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z4230 u114 114)⟩,⟨⟨Z1023,Z6482,Z1023,Z1023⟩,⟨(R u57 Z2102 57),(R Z7642 u64 64),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3378,(R (R (R Z4747 u15 15) u78 78) u79 79)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R (R Z5023 u15 15) u79 79) u114 114),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z1229 u96 96),(R Z6769 u30 30),(R Z1229 u96 96),(R Z1229 u96 96)⟩,Z2634,Z3738⟩,⟨⟨(R u4 Z352 4),(R Z5856 u114 114),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1553,(R Z7033 u64 64),Z1553,Z1553⟩,(R u53 Z2810 53),(R (R Z4053 u15 15) u79 79)⟩,⟨⟨(R u32 Z772 32),Z6282,(R u32 Z772 32),(R u32 Z772 32)⟩,⟨Z1928,Z7303,Z1928,Z1928⟩,(R u121 (R u117 Z3136 117) 121),Z4374⟩,⟨⟨Z1070,(R Z6538 u30 30),Z1070,Z1070⟩,⟨Z2198,(R (R Z7747 u30 30) u64 64),Z2198,Z2198⟩,Z3456,(R Z4848 u78 78)⟩⟩,⟨⟨⟨Z175,(R (R Z5050 u15 15) u79 79),Z175,Z175⟩,⟨Z1302,(R Z6805 u64 64),Z1302,Z1302⟩,Z2679,Z3801⟩,⟨⟨(R Z436 u74 74),(R Z6026 u64 64),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R Z7072 u30 30) u74 74),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,(R u117 Z2848 117),(R (R (R Z4097 u15 15) u79 79) u114 114)⟩,⟨⟨(R Z914 u114 114),Z6338,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R Z1973 u104 104),(R Z7369 u64 64),(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R Z3232 u64 64),(R Z4590 u109 109)⟩,⟨⟨Z1115,(R Z6598 u64 64),Z1115,Z1115⟩,⟨Z2316,(R Z7796 u64 64),Z2316,Z2316⟩,Z3533,(R Z4900 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4944 u15 15) u79 79) u109 109),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1157,(R Z6682 u108 108),Z1157,Z1157⟩,(R u112 Z2432 112),Z3615⟩,⟨⟨Z250,Z5371,Z250,Z250⟩,⟨(R (R u91 Z1391 91) u123 123),(R Z6880 u64 64),(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,(R u117 Z2742 117),Z3876⟩,⟨⟨(R u4 Z564 4),(R Z6138 u74 74),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1808,(R (R Z7135 u30 30) u74 74),Z1808,Z1808⟩,(R u57 Z2920 57),Z4170⟩,⟨⟨(R u4 Z989 4),Z6422,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z2026 u104 104),(R Z7451 u30 30),(R Z2026 u104 104),(R Z2026 u104 104)⟩,Z3337,Z4714⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R (R Z4994 u15 15) u79 79) u109 109),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u32 Z1184 32),(R Z6737 u74 74),(R u32 Z1184 32),(R u32 Z1184 32)⟩,(R u57 (R u53 Z2524 53) 57),Z3690⟩,⟨⟨(R Z329 u79 79),(R Z5741 u114 114),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1496,Z6942,Z1496,Z1496⟩,(R u53 Z2761 53),(R Z3982 u78 78)⟩,⟨⟨Z654,Z6222,Z654,Z654⟩,⟨(R u68 Z1854 68),(R Z7237 u64 64),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u57 Z3010 57),Z4250⟩,⟨⟨(R u53 Z1038 53),(R Z6492 u64 64),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u121 Z2123 121),(R (R Z7651 u30 30) u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3385,(R Z4767 u78 78)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z5028 u15 15) u79 79),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z1234 u96 96),Z6776,(R Z1234 u96 96),(R Z1234 u96 96)⟩,Z2645,Z3757⟩,⟨⟨(R u68 Z366 68),Z5970,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1568,(R Z7049 u74 74),Z1568,Z1568⟩,(R u53 Z2820 53),(R (R Z4068 u15 15) u79 79)⟩,⟨⟨(R u65 Z840 65),Z6302,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1939,(R Z7319 u64 64),Z1939,Z1939⟩,(R Z3179 u64 64),Z4478⟩,⟨⟨(R Z1097 u30 30),(R Z6553 u30 30),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2228,(R (R Z7755 u30 30) u104 104),Z2228,Z2228⟩,Z3472,(R Z4855 u78 78)⟩⟩,⟨⟨⟨(R u1 Z186 1),Z5064,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1316,Z6821,Z1316,Z1316⟩,(R u124 Z2710 124),Z3823⟩,⟨⟨(R Z464 u42 42),Z6046,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u65 Z1698 65),(R Z7079 u74 74),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R Z2880 u64 64),(R (R Z4102 u15 15) u79 79)⟩,⟨⟨(R Z941 u27 27),Z6350,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1979,(R (R Z7387 u64 64) u104 104),Z1979,Z1979⟩,Z3237,Z4614⟩,⟨⟨Z1119,Z6622,Z1119,Z1119⟩,⟨Z2321,(R Z7816 u64 64),Z2321,Z2321⟩,Z3540,(R (R (R Z4913 u15 15) u79 79) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4923 u15 15) u79 79),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1127,Z6642,Z1127,Z1127⟩,⟨Z2368,Z7827,Z2368,Z2368⟩,Z3585⟩,⟨⟨(R u65 Z208 65),Z5114,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R (R Z1339 u74 74) u122 122),Z6835,(R (R Z1339 u74 74) u122 122),(R (R Z1339 u74 74) u122 122)⟩,(R u53 Z2725 53),Z3830⟩,⟨⟨(R u91 Z535 91),Z6088,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R Z1736 u42 42),(R Z7098 u74 74),(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R Z2906 u104 104),(R (R Z4114 u15 15) u79 79)⟩,⟨⟨(R u91 Z961 91),Z6370,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1992,(R Z7397 u64 64),Z1992,Z1992⟩,(R u124 Z3291 124),(R Z4642 u109 109)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4967 u15 15) u79 79),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1163,(R Z6700 u64 64),Z1163,Z1163⟩,(R u112 Z2483 112),Z3635⟩,⟨⟨(R Z276 u78 78),Z5557,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u124 (R u91 Z1429 91) 124),(R Z6892 u74 74),(R u124 (R u91 Z1429 91) 124),(R u124 (R u91 Z1429 91) 124)⟩,(R u117 Z2748 117),Z3881⟩,⟨⟨Z599,(R Z6156 u74 74),Z599,Z599⟩,⟨Z1818,(R (R Z7159 u74 74) u104 104),Z1818,Z1818⟩,(R u57 Z2928 57),Z4188⟩,⟨⟨(R u68 Z1006 68),Z6450,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2040,(R Z7502 u30 30),Z2040,Z2040⟩,Z3353,(R (R (R Z4737 u15 15) u78 78) u79 79)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R (R Z5004 u15 15) u79 79) u109 109),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u32 Z1202 32),(R Z6745 u74 74),(R u32 Z1202 32),(R u32 Z1202 32)⟩,Z2576,Z3726⟩,⟨⟨(R u4 Z335 4),(R Z5794 u109 109),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1535,(R (R Z7000 u30 30) u64 64),Z1535,Z1535⟩,(R u117 Z2783 117),(R (R Z4025 u78 78) u114 114)⟩,⟨⟨Z663,(R Z6256 u30 30),Z663,Z663⟩,⟨(R u53 Z1885 53),(R Z7272 u104 104),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u124 (R (R Z3100 u122 122) u123 123) 124),(R Z4282 u109 109)⟩,⟨⟨(R u117 Z1058 117),(R Z6509 u104 104),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R (R (R u106 (R Z2186 u74 74) 106) u108 108) u122 122),(R (R Z7681 u64 64) u108 108),(R (R (R u106 (R Z2186 u74 74) 106) u108 108) u122 122),(R (R (R u106 (R Z2186 u74 74) 106) u108 108) u122 122)⟩,Z3417,(R Z4824 u78 78)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R (R Z5035 u15 15) u79 79) u109 109),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u121 Z1271 121),(R Z6787 u104 104),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R Z2665 u123 123),Z3780⟩,⟨⟨(R u1 Z389 1),(R Z5990 u30 30),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1603 u79 79) u96 96),(R (R Z7062 u74 74) u104 104),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,(R u117 Z2835 117),(R (R Z4086 u15 15) u79 79)⟩,⟨⟨Z879,Z6314,Z879,Z879⟩,⟨Z1957,Z7349,Z1957,Z1957⟩,Z3200,Z4497⟩,⟨⟨(R Z1102 u30 30),(R Z6562 u30 30),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R (R Z2239 u108 108) u123 123),(R (R Z7765 u30 30) u64 64),(R (R Z2239 u108 108) u123 123),(R (R Z2239 u108 108) u123 123)⟩,Z3500,(R Z4874 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4931 u15 15) u79 79) u114 114),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1132,(R (R Z6654 u104 104) u108 108),Z1132,Z1132⟩,⟨(R u106 Z2391 106),(R (R Z7839 u64 64) u104 104),(R u106 Z2391 106),(R u106 Z2391 106)⟩,Z3591⟩,⟨⟨(R u65 Z218 65),Z5207,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u91 Z1372 91),(R Z6855 u64 64),(R u91 Z1372 91),(R u91 Z1372 91)⟩,(R u53 Z2735 53),Z3854⟩,⟨⟨(R u4 Z551 4),(R Z6110 u74 74),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1761 u114 114),(R (R Z7117 u64 64) u74 74),(R Z1761 u114 114),(R Z1761 u114 114)⟩,(R Z2910 u104 104),(R (R Z4119 u15 15) u79 79)⟩,⟨⟨(R u4 Z976 4),Z6388,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2003,(R Z7424 u30 30),Z2003,Z2003⟩,(R u124 Z3301 124),(R Z4686 u114 114)⟩⟩,⟨⟨⟨Z35,(R (R (R Z4973 u15 15) u79 79) u114 114),Z35,Z35⟩,⟨Z1176,Z6722,Z1176,Z1176⟩,(R u112 (R (R Z2501 u104 104) u108 108) 112),Z3647⟩,⟨⟨(R Z302 u15 15),(R Z5719 u114 114),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R Z1469 u30 30),(R Z6916 u64 64),(R Z1469 u30 30),(R Z1469 u30 30)⟩,(R u53 Z2754 53),Z3885⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z6174,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u4 Z1831 4),(R Z7167 u74 74),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u121 Z2942 121),Z4210⟩,⟨⟨(R u68 Z1013 68),(R Z6470 u104 104),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2083,(R Z7577 u64 64),Z2083,Z2083⟩,Z3373,(R (R (R (R Z4743 u15 15) u78 78) u79 79) u109 109)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z5010 u15 15) u79 79),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1218,Z6764,Z1218,Z1218⟩,Z2583,Z3733⟩,⟨⟨(R u4 Z346 4),(R (R Z5826 u109 109) u114 114),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z7023 u104 104),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,(R u53 Z2807 53),(R Z4042 u78 78)⟩,⟨⟨(R Z676 u30 30),(R Z6272 u104 104),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u117 Z1909 117),(R Z7297 u30 30),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u57 (R u53 Z3116 53) 57),Z4306⟩,⟨⟨(R u117 Z1065 117),(R Z6530 u64 64),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2190,(R (R Z7696 u30 30) u64 64),Z2190,Z2190⟩,Z3425,(R (R Z4843 u78 78) u114 114)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R (R Z5046 u15 15) u79 79) u114 114),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u121 Z1279 121),(R Z6792 u64 64),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2672,Z3789⟩,⟨⟨(R u65 Z427 65),(R Z6010 u108 108),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u32 Z1623 32),(R (R Z7067 u64 64) u74 74),(R u32 Z1623 32),(R u32 Z1623 32)⟩,(R u117 Z2845 117),(R (R (R Z4090 u15 15) u79 79) u109 109)⟩,⟨⟨Z895,(R Z6330 u108 108),Z895,Z895⟩,⟨Z1970,(R Z7360 u30 30),Z1970,Z1970⟩,(R Z3209 u122 122),Z4520⟩,⟨⟨Z1110,(R Z6577 u104 104),Z1110,Z1110⟩,⟨(R (R Z2266 u42 42) u60 60),(R Z7784 u104 104),(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,Z3528,(R (R Z4882 u78 78) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4936 u15 15) u79 79),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1146,(R (R Z6670 u64 64) u104 104),Z1146,Z1146⟩,⟨Z2415,(R Z7851 u64 64),Z2415,Z2415⟩,Z3596⟩,⟨⟨Z237,(R Z5301 u114 114),Z237,Z237⟩,⟨(R u91 Z1384 91),(R Z6874 u108 108),(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u117 Z2739 117),Z3873⟩,⟨⟨(R u4 Z560 4),(R Z6126 u74 74),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1788,(R (R (R Z7132 u30 30) u74 74) u108 108),Z1788,Z1788⟩,(R u57 Z2917 57),Z4142⟩,⟨⟨(R u4 Z984 4),Z6406,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2021,(R (R Z7448 u30 30) u108 108),Z2021,Z2021⟩,Z3319,Z4702⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4978 u15 15) u79 79),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1180,(R Z6732 u74 74),Z1180,Z1180⟩,(R u112 (R (R Z2506 u104 104) u108 108) 112),Z3677⟩,⟨⟨Z317,(R Z5728 u109 109),Z317,Z317⟩,⟨Z1476,Z6928,Z1476,Z1476⟩,(R u53 Z2758 53),Z3971⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z6206,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u4 Z1837 4),Z7184,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u57 Z2951 57),Z4234⟩,⟨⟨(R u53 Z1027 53),Z6486,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z7645 u30 30),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,Z3380,(R (R (R Z4749 u15 15) u78 78) u79 79)⟩⟩,⟨⟨⟨(R u68 Z159 68),(R (R Z5024 u15 15) u79 79),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R Z1230 u96 96),(R Z6773 u104 104),(R Z1230 u96 96),(R Z1230 u96 96)⟩,Z2635,Z3739⟩,⟨⟨(R u4 Z353 4),(R Z5862 u114 114),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u32 Z1555 32),(R Z7035 u64 64),(R u32 Z1555 32),(R u32 Z1555 32)⟩,(R u53 Z2817 53),(R (R Z4054 u15 15) u79 79)⟩,⟨⟨(R (R Z780 u15 15) u48 48),Z6286,(R (R Z780 u15 15) u48 48),(R (R Z780 u15 15) u48 48)⟩,⟨Z1931,Z7304,Z1931,Z1931⟩,(R u121 (R u117 Z3142 117) 121),(R Z4398 u114 114)⟩,⟨⟨Z1076,(R Z6541 u30 30),Z1076,Z1076⟩,⟨Z2207,(R (R Z7749 u30 30) u108 108),Z2207,Z2207⟩,Z3469,(R (R Z4851 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z5052 u15 15) u79 79),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1310 u30 30),Z6809,(R Z1310 u30 30),(R Z1310 u30 30)⟩,(R Z2690 u60 60),Z3803⟩,⟨⟨Z446,(R Z6028 u64 64),Z446,Z446⟩,⟨(R u1 Z1663 1),(R (R Z7076 u74 74) u104 104),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2859,(R (R (R Z4098 u15 15) u79 79) u114 114)⟩,⟨⟨(R Z916 u114 114),Z6342,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R Z1974 u104 104),Z7379,(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R Z3233 u64 64),(R Z4598 u114 114)⟩,⟨⟨Z1116,Z6602,Z1116,Z1116⟩,⟨Z2318,(R (R Z7803 u104 104) u108 108),Z2318,Z2318⟩,Z3534,(R (R Z4904 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4946 u15 15) u79 79) u114 114),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1158,(R (R Z6686 u64 64) u108 108),Z1158,Z1158⟩,(R u112 Z2433 112),Z3617⟩,⟨⟨Z251,(R Z5406 u114 114),Z251,Z251⟩,⟨(R (R u91 Z1393 91) u123 123),(R Z6882 u64 64),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,(R u117 Z2743 117),Z3877⟩,⟨⟨(R u4 Z566 4),(R Z6142 u74 74),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1813,(R (R (R Z7136 u30 30) u64 64) u74 74),Z1813,Z1813⟩,(R u57 Z2921 57),Z4174⟩,⟨⟨(R u4 Z990 4),(R Z6425 u104 104),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z2027 u104 104),(R (R Z7452 u30 30) u64 64),(R Z2027 u104 104),(R Z2027 u104 104)⟩,Z3339,Z4730⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4997 u15 15) u79 79),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1186,(R (R Z6738 u30 30) u74 74),Z1186,Z1186⟩,(R u57 (R u53 Z2525 53) 57),Z3691⟩,⟨⟨Z330,(R Z5742 u114 114),Z330,Z330⟩,⟨Z1498,(R Z6965 u104 104),Z1498,Z1498⟩,(R u53 Z2762 53),(R Z3984 u78 78)⟩,⟨⟨Z656,Z6226,Z656,Z656⟩,⟨(R u68 Z1860 68),(R Z7250 u30 30),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u57 Z3011 57),Z4252⟩,⟨⟨(R u53 Z1041 53),(R Z6493 u30 30),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u121 Z2125 121),(R Z7666 u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3386,(R (R Z4791 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R (R (R Z5030 u15 15) u79 79) u109 109) u114 114),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u57 Z1242 57),(R Z6778 u64 64),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2646,Z3763⟩,⟨⟨(R u68 Z371 68),Z5974,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u91 Z1590 91),(R Z7053 u74 74),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u53 Z2821 53),(R (R Z4076 u15 15) u79 79)⟩,⟨⟨(R u65 Z845 65),Z6306,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1942,Z7323,Z1942,Z1942⟩,(R (R Z3180 u30 30) u64 64),(R Z4482 u109 109)⟩,⟨⟨(R Z1098 u30 30),(R Z6556 u30 30),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2230,(R (R (R Z7758 u30 30) u64 64) u104 104),Z2230,Z2230⟩,Z3488,(R Z4857 u78 78)⟩⟩,⟨⟨⟨(R u1 Z188 1),Z5072,(R u1 Z188 1),(R u1 Z188 1)⟩,⟨Z1319,(R Z6824 u108 108),Z1319,Z1319⟩,(R Z2715 u114 114),Z3826⟩,⟨⟨(R Z466 u42 42),(R Z6061 u30 30),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨(R u65 Z1700 65),(R (R Z7081 u64 64) u74 74),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R Z2881 u64 64),(R (R Z4104 u15 15) u79 79)⟩,⟨⟨(R Z943 u27 27),Z6354,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1981,(R Z7388 u108 108),Z1981,Z1981⟩,(R Z3258 u123 123),(R (R Z4625 u109 109) u114 114)⟩,⟨⟨Z1123,(R Z6626 u64 64),Z1123,Z1123⟩,⟨Z2348,(R (R Z7818 u104 104) u108 108),Z2348,Z2348⟩,Z3550,(R (R Z4916 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4926 u15 15) u79 79),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1128,Z6646,Z1128,Z1128⟩,⟨(R u112 (R u106 Z2385 106) 112),(R Z7831 u64 64),(R u112 (R u106 Z2385 106) 112),(R u112 (R u106 Z2385 106) 112)⟩,Z3586⟩,⟨⟨(R u65 Z212 65),Z5161,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R (R Z1340 u74 74) u122 122),(R Z6844 u30 30),(R (R Z1340 u74 74) u122 122),(R (R Z1340 u74 74) u122 122)⟩,(R u53 Z2728 53),Z3832⟩,⟨⟨(R Z541 u79 79),Z6094,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R Z1738 u42 42),(R (R Z7108 u30 30) u74 74),(R Z1738 u42 42),(R Z1738 u42 42)⟩,Z2907,(R (R Z4116 u15 15) u79 79)⟩,⟨⟨Z966,Z6374,Z966,Z966⟩,⟨Z1995,Z7399,Z1995,Z1995⟩,(R u124 Z3295 124),(R Z4674 u114 114)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4968 u15 15) u79 79),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1164,Z6702,Z1164,Z1164⟩,(R u112 Z2484 112),Z3639⟩,⟨⟨(R Z279 u78 78),(R (R Z5560 u109 109) u114 114),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u124 (R u91 Z1430 91) 124),(R Z6897 u74 74),(R u124 (R u91 Z1430 91) 124),(R u124 (R u91 Z1430 91) 124)⟩,(R u117 Z2749 117),Z3882⟩,⟨⟨Z607,(R Z6158 u74 74),Z607,Z607⟩,⟨(R u4 Z1825 4),(R (R (R Z7162 u64 64) u74 74) u104 104),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u57 Z2929 57),Z4190⟩,⟨⟨(R u68 Z1008 68),(R Z6453 u30 30),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z2052 u48 48),(R Z7511 u64 64),(R Z2052 u48 48),(R Z2052 u48 48)⟩,Z3355,(R (R (R Z4739 u15 15) u78 78) u79 79)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R (R Z5006 u15 15) u79 79) u114 114),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1205,(R (R Z6747 u64 64) u74 74),Z1205,Z1205⟩,Z2579,Z3727⟩,⟨⟨(R u4 Z339 4),(R Z5805 u114 114),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1544,(R Z7017 u108 108),Z1544,Z1544⟩,(R u117 Z2787 117),(R (R Z4026 u78 78) u114 114)⟩,⟨⟨Z665,Z6262,Z665,Z665⟩,⟨(R u117 Z1900 117),(R Z7291 u64 64),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u124 (R (R (R Z3101 u108 108) u122 122) u123 123) 124),(R Z4290 u114 114)⟩,⟨⟨(R u117 Z1059 117),(R Z6510 u104 104),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R (R u106 (R Z2187 u74 74) 106) u122 122),Z7682,(R (R u106 (R Z2187 u74 74) 106) u122 122),(R (R u106 (R Z2187 u74 74) 106) u122 122)⟩,Z3420,(R Z4825 u78 78)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R (R Z5042 u15 15) u79 79) u114 114),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z6788 u108 108),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,Z2666,Z3782⟩,⟨⟨(R u1 Z392 1),Z5998,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u32 Z1611 32),(R (R Z7063 u74 74) u108 108),(R u32 Z1611 32),(R u32 Z1611 32)⟩,(R u117 Z2836 117),(R (R Z4087 u15 15) u79 79)⟩,⟨⟨Z882,Z6318,Z882,Z882⟩,⟨Z1959,(R (R Z7356 u30 30) u104 104),Z1959,Z1959⟩,(R Z3205 u122 122),Z4498⟩,⟨⟨Z1103,(R (R Z6566 u30 30) u64 64),Z1103,Z1103⟩,⟨(R (R Z2240 u108 108) u123 123),(R (R Z7767 u30 30) u64 64),(R (R Z2240 u108 108) u123 123),(R (R Z2240 u108 108) u123 123)⟩,Z3505,(R Z4875 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4932 u15 15) u79 79),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1134,(R Z6660 u104 104),Z1134,Z1134⟩,⟨Z2401,(R (R Z7841 u64 64) u104 104),Z2401,Z2401⟩,Z3593⟩,⟨⟨(R u65 Z219 65),(R Z5252 u114 114),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u91 Z1373 91),Z6865,(R u91 Z1373 91),(R u91 Z1373 91)⟩,(R u53 Z2736 53),Z3861⟩,⟨⟨(R u4 Z554 4),(R Z6114 u74 74),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1765,(R (R Z7123 u74 74) u108 108),Z1765,Z1765⟩,(R Z2911 u104 104),(R (R Z4120 u15 15) u79 79)⟩,⟨⟨(R u4 Z978 4),Z6390,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2014,(R Z7433 u64 64),Z2014,Z2014⟩,(R u124 (R u112 Z3302 112) 124),(R Z4690 u114 114)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4974 u15 15) u79 79),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1177,Z6727,Z1177,Z1177⟩,(R u112 (R (R Z2502 u104 104) u108 108) 112),Z3651⟩,⟨⟨(R Z303 u15 15),Z5720,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R Z1470 u30 30),Z6919,(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R u53 Z2755 53),Z3886⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),Z6178,(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨(R u4 Z1833 4),(R (R Z7169 u64 64) u74 74),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u121 Z2943 121),Z4218⟩,⟨⟨(R u68 Z1015 68),(R Z6474 u108 108),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u57 Z2095 57),(R Z7587 u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3375,(R (R (R (R Z4745 u15 15) u78 78) u79 79) u114 114)⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z5011 u15 15) u79 79),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1221,Z6767,Z1221,Z1221⟩,Z2585,Z3735⟩,⟨⟨(R u4 Z347 4),(R Z5830 u109 109),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z7026 u64 64) u104 104),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,(R u53 Z2808 53),(R (R Z4049 u15 15) u79 79)⟩,⟨⟨(R Z678 u30 30),(R Z6274 u108 108),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u117 Z1913 117),(R Z7301 u104 104),(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u57 (R u53 Z3122 53) 57),Z4310⟩,⟨⟨(R u117 Z1067 117),(R Z6533 u30 30),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2194,(R Z7738 u30 30),Z2194,Z2194⟩,Z3427,(R Z4845 u78 78)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z5047 u15 15) u79 79),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u121 Z1280 121),Z6794,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2673,Z3794⟩,⟨⟨(R u65 Z428 65),Z6018,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R Z7070 u74 74),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,(R u117 Z2846 117),(R (R (R Z4091 u15 15) u79 79) u109 109)⟩,⟨⟨Z911,Z6334,Z911,Z911⟩,⟨(R Z1971 u104 104),(R (R Z7361 u30 30) u64 64),(R Z1971 u104 104),(R Z1971 u104 104)⟩,Z3211,Z4534⟩,⟨⟨Z1113,Z6588,Z1113,Z1113⟩,⟨(R (R Z2267 u48 48) u60 60),(R Z7788 u108 108),(R (R Z2267 u48 48) u60 60),(R (R Z2267 u48 48) u60 60)⟩,Z3530,(R (R Z4893 u78 78) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4938 u15 15) u79 79),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1151,(R (R Z6672 u64 64) u104 104),Z1151,Z1151⟩,Z2418,Z3613⟩,⟨⟨Z248,(R Z5302 u114 114),Z248,Z248⟩,⟨(R (R u91 Z1389 91) u123 123),(R (R Z6877 u64 64) u108 108),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,(R u117 Z2740 117),Z3874⟩,⟨⟨(R u4 Z561 4),(R (R Z6129 u30 30) u74 74),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1790,(R (R Z7133 u30 30) u74 74),Z1790,Z1790⟩,(R u57 Z2918 57),Z4154⟩,⟨⟨(R u4 Z986 4),(R Z6409 u30 30),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z2024 u104 104),(R Z7449 u30 30),(R Z2024 u104 104),(R Z2024 u104 104)⟩,Z3327,Z4703⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4991 u15 15) u79 79),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1181,(R Z6733 u74 74),Z1181,Z1181⟩,(R u57 (R u53 Z2512 53) 57),Z3684⟩,⟨⟨Z323,(R Z5730 u109 109),Z323,Z323⟩,⟨Z1479,(R Z6931 u64 64),Z1479,Z1479⟩,(R u53 Z2759 53),(R (R (R Z3974 u15 15) u78 78) u79 79)⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R Z6210 u104 104),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R u4 Z1838 4),(R Z7197 u108 108),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u57 Z2953 57),Z4238⟩,⟨⟨(R u53 Z1030 53),(R Z6489 u64 64),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R Z7646 u30 30) u104 104),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3382,(R (R (R Z4750 u15 15) u78 78) u79 79)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z5025 u15 15) u79 79),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R Z1232 u96 96),(R Z6774 u108 108),(R Z1232 u96 96),(R Z1232 u96 96)⟩,Z2636,Z3741⟩,⟨⟨(R u68 Z361 68),Z5868,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u32 Z1557 32),(R Z7038 u74 74),(R u32 Z1557 32),(R u32 Z1557 32)⟩,(R u53 Z2818 53),(R (R Z4056 u15 15) u79 79)⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),Z6294,(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨Z1935,(R Z7306 u64 64),Z1935,Z1935⟩,(R u121 (R u117 Z3149 117) 121),Z4406⟩,⟨⟨Z1088,(R (R Z6545 u30 30) u104 104),Z1088,Z1088⟩,⟨Z2210,(R Z7751 u30 30),Z2210,Z2210⟩,Z3470,(R (R Z4853 u78 78) u114 114)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z5053 u15 15) u79 79),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R Z1311 u30 30),Z6818,(R Z1311 u30 30),(R Z1311 u30 30)⟩,(R u124 Z2697 124),Z3806⟩,⟨⟨Z461,(R Z6030 u74 74),Z461,Z461⟩,⟨(R u65 Z1689 65),(R (R Z7077 u74 74) u108 108),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2871,(R (R (R Z4100 u15 15) u79 79) u114 114)⟩,⟨⟨Z917,(R Z6346 u64 64),Z917,Z917⟩,⟨(R Z1976 u104 104),(R Z7382 u64 64),(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R Z3234 u64 64),Z4602⟩,⟨⟨Z1117,(R Z6606 u104 104),Z1117,Z1117⟩,⟨Z2319,(R Z7806 u104 104),Z2319,Z2319⟩,Z3536,(R (R Z4907 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4947 u15 15) u79 79),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1160,(R (R Z6688 u64 64) u108 108),Z1160,Z1160⟩,(R u112 Z2435 112),Z3619⟩,⟨⟨Z264,Z5411,Z264,Z264⟩,⟨Z1394,(R Z6883 u64 64),Z1394,Z1394⟩,(R u117 Z2744 117),Z3878⟩,⟨⟨(R u68 Z577 68),(R (R Z6145 u74 74) u104 104),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1814,(R Z7142 u74 74),Z1814,Z1814⟩,(R u57 Z2922 57),Z4175⟩,⟨⟨(R u68 Z999 68),(R Z6426 u104 104),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z2028 u104 104),Z7458,(R Z2028 u104 104),(R Z2028 u104 104)⟩,Z3341,(R (R (R Z4733 u15 15) u78 78) u79 79)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z5000 u15 15) u79 79),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u32 Z1191 32),(R (R Z6742 u74 74) u104 104),(R u32 Z1191 32),(R u32 Z1191 32)⟩,(R u121 (R u117 Z2544 117) 121),Z3696⟩,⟨⟨(R Z332 u79 79),Z5746,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1499,(R Z6970 u64 64),Z1499,Z1499⟩,(R u53 Z2763 53),(R Z3986 u78 78)⟩,⟨⟨Z657,(R Z6232 u64 64),Z657,Z657⟩,⟨Z1871,(R (R Z7252 u30 30) u108 108),Z1871,Z1871⟩,(R u57 Z3013 57),Z4258⟩,⟨⟨(R u53 Z1043 53),(R Z6494 u30 30),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u106 Z2167 106),(R Z7672 u64 64),(R u106 Z2167 106),(R u106 Z2167 106)⟩,Z3412,(R Z4797 u78 78)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R (R Z5031 u15 15) u79 79) u109 109),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z6781,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,Z2649,Z3775⟩,⟨⟨(R u68 Z372 68),Z5978,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u91 Z1592 91),(R Z7056 u74 74),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u53 Z2822 53),(R (R Z4077 u15 15) u79 79)⟩,⟨⟨Z859,(R Z6309 u30 30),Z859,Z859⟩,⟨Z1945,(R Z7333 u30 30),Z1945,Z1945⟩,(R (R Z3181 u30 30) u64 64),(R Z4489 u114 114)⟩,⟨⟨Z1099,(R Z6557 u30 30),Z1099,Z1099⟩,⟨Z2233,(R (R Z7760 u30 30) u108 108),Z2233,Z2233⟩,Z3489,(R Z4858 u78 78)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z5082 u114 114),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1325,Z6825,Z1325,Z1325⟩,(R u53 Z2721 53),Z3827⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z6070,(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨(R u65 Z1703 65),(R (R Z7085 u30 30) u74 74),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R Z2883 u64 64),(R (R Z4106 u15 15) u79 79)⟩,⟨⟨(R u91 Z954 91),Z6358,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1982,Z7392,Z1982,Z1982⟩,(R Z3259 u123 123),(R Z4630 u109 109)⟩,⟨⟨Z1124,(R Z6628 u64 64),Z1124,Z1124⟩,⟨Z2356,(R Z7819 u104 104),Z2356,Z2356⟩,Z3563,(R (R Z4919 u15 15) u79 79)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18576 ok18576)
