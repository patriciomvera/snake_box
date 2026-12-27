import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def s27630 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3195229) (lf 155653) (lf 155653)) (node (lf 56628540203047) (lf 139653278580836) (lf 56628540203047) (lf 56628540203047)) (node (lf 1026930679425286276) (lf 1022439173015715888) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 614443) (lf 1153030368606601272) (lf 614443) (lf 614443))) (node (node (lf 1812045835) (lf 786437) (lf 1812045835) (lf 1812045835)) (node (lf 130304812884133) (lf 9372080992216517935150) (lf 130304812884133) (lf 130304812884133)) (node (lf 122609573945543) (lf 7674674273965792755724) (lf 122609573945543) (lf 122609573945543)) (lf 1085498367919390896)) (node (node (lf 10134659219) (lf 1035953267547095140) (lf 10134659219) (lf 10134659219)) (node (lf 1482805) (lf 1144027563506221134) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215151174) (lf 7010591491709087449108) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 140754468946108)) (node (node (lf 1302559) (lf 786486) (lf 1302559) (lf 1302559)) (node (lf 68723570860085) (lf 1022439170734014478) (lf 68723570860085) (lf 68723570860085)) (node (lf 69825364418639) (lf 1153024869706203172) (lf 69825364418639) (lf 69825364418639)) (lf 3178789))) (node (node (node (lf 1204363) (lf 3309929) (lf 1204363) (lf 1204363)) (node (lf 7046766631) (lf 7822347315643144585246) (lf 7046766631) (lf 7046766631)) (node (lf 7896134315035445444742) (lf 1022421581634715708) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1941613) (lf 1153040264479834172) (lf 1941613) (lf 1941613))) (node (node (lf 9887797121270329483268) (lf 837764097616855084) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 91277957943850287122169870) (lf 1035953265466703926) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8781650092566125297806) (lf 5682272792713718054926) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 2023635)) (node (node (lf 954846693886673028) (lf 116558836432926) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 103915996881045) (lf 1080981565830021206) (lf 103915996881045) (lf 103915996881045)) (node (lf 9076798002144061571222) (lf 7010456384819777716246) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 17249067261)) (node (node (lf 87421577519247) (lf 139650460008506) (lf 87421577519247) (lf 87421577519247)) (node (lf 4228341807) (lf 1022420479572934678) (lf 4228341807) (lf 4228341807)) (node (lf 6510338137) (lf 7231979452087373643814) (lf 6510338137) (lf 6510338137)) (lf 3309873))) (node (node (node (lf 188423) (lf 3187075) (lf 188423) (lf 188423)) (node (lf 3959791659) (lf 783720899202629676) (lf 3959791659) (lf 3959791659)) (node (lf 13490512069) (lf 124807723941956) (lf 13490512069) (lf 13490512069)) (node (lf 1957999) (lf 891820485338775620) (lf 1957999) (lf 1957999))) (node (node (lf 96217938911371) (lf 1144009971790233646) (lf 96217938911371) (lf 96217938911371)) (node (lf 8781505959783715618958) (lf 1080966172667232314) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 114912791167120) (lf 6789149494732342476814) (lf 114912791167120) (lf 114912791167120)) (lf 8523800663)) (node (node (lf 963853893275631750) (lf 11543461932) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 3825655861) (lf 9372081023002843512934) (lf 3825655861) (lf 3825655861)) (node (lf 977398781112287384) (lf 7674701301061115166742) (lf 977398781112287384) (lf 977398781112287384)) (lf 3326217)) (node (node (lf 253969) (lf 131955220676686) (lf 253969) (lf 253969)) (node (lf 140200551866543) (lf 124804905369626) (lf 140200551866543) (lf 140200551866543)) (node (lf 107598678076773038304280644) (lf 855780693203468336) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3350935))) (node (node (node (lf 1253511) (lf 11543085061) (lf 1253511) (lf 1253511)) (node (lf 26941055082509) (lf 9372026947921477763116) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436448781) (lf 17181925480) (lf 5436448781) (lf 5436448781)) (lf 16040911055)) (node (node (lf 5435957261) (lf 1026922978682372154) (lf 5435957261) (lf 5435957261)) (node (lf 132503030833297) (lf 125351037190220) (lf 132503030833297) (lf 132503030833297)) (node (lf 5973385285) (lf 7969930266636251168782) (lf 5973385285) (lf 5973385285)) (lf 17181884600)) (node (node (lf 12416393365) (lf 113261777895476) (lf 12416393365) (lf 12416393365)) (node (lf 105016045559987) (lf 1022435872064864268) (lf 105016045559987) (lf 105016045559987)) (node (lf 1826911) (lf 8191210137324945391642) (lf 1826911) (lf 1826911)) (lf 3326229)) (node (node (lf 88255274414891845003001860) (lf 138552827412566) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1597507) (lf 1130506871703568422) (lf 1597507) (lf 1597507)) (node (lf 1108012517094375590) (lf 1153040263674527792) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3440975)))) (node (node (node (node (lf 286739) (lf 3342687) (lf 286739) (lf 286739)) (node (lf 88859811120685952419553286) (lf 139654083887216) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1630279) (lf 140749300523056) (lf 1630279) (lf 1630279)) (node (lf 2056429) (lf 8191327247407931654200) (lf 2056429) (lf 2056429))) (node (node (lf 10403029131) (lf 15301910628) (lf 10403029131) (lf 10403029131)) (node (lf 8707655931444491223180) (lf 9371972909123995729972) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 122609573945487) (lf 7231979437793722482700) (lf 122609573945487) (lf 122609573945487)) (lf 974965)) (node (node (lf 10403111059) (lf 1144039658604183652) (lf 10403111059) (lf 10403111059)) (node (lf 33538661720085) (lf 9371981930616901648462) (lf 33538661720085) (lf 33538661720085)) (node (lf 119311441748119) (lf 7231970434992514236436) (lf 119311441748119) (lf 119311441748119)) (lf 14093884496544902529086)) (node (node (lf 6375596059) (lf 16912449590) (lf 6375596059) (lf 6375596059)) (node (lf 8389107757) (lf 1022413882368851988) (lf 8389107757) (lf 8389107757)) (node (lf 140202699579599) (lf 8191291207615796346916) (lf 140202699579599) (lf 140202699579599)) (lf 3309861))) (node (node (node (lf 1597587) (lf 3285391) (lf 1597587) (lf 1597587)) (node (lf 3825606697) (lf 954849988461625374) (lf 3825606697) (lf 3825606697)) (node (lf 8486466157489704943750) (lf 1022435875286089788) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584194605) (lf 1153029269497610302) (lf 7584194605) (lf 7584194605))) (node (node (lf 94567664820356) (lf 1135001673158066220) (lf 94567664820356) (lf 94567664820356)) (node (lf 105015240155303) (lf 1144040757645852726) (lf 105015240155303) (lf 105015240155303)) (node (lf 53331750412365) (lf 7231799294908138962958) (lf 53331750412365) (lf 53331750412365)) (lf 2056371)) (node (node (lf 1237015) (lf 126454441230366) (lf 1237015) (lf 1237015)) (node (lf 846776247694688404) (lf 131948912312410) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 53332287348821) (lf 693636812966674454) (lf 53332287348821) (lf 53332287348821)) (lf 141304291885296)) (node (node (lf 122606218076303) (lf 737356) (lf 122606218076303) (lf 122606218076303)) (node (lf 4228309023) (lf 1022435872735952918) (lf 4228309023) (lf 4228309023)) (node (lf 6510288977) (lf 7010591507102250238000) (lf 6510288977) (lf 6510288977)) (lf 3408183))) (node (node (node (lf 1237127) (lf 3416479) (lf 1237127) (lf 1237127)) (node (lf 11745468587) (lf 9371756731943835041836) (lf 11745468587) (lf 11745468587)) (node (lf 14564270277) (lf 1022435875957178438) (lf 14564270277) (lf 14564270277)) (node (lf 7584210991) (lf 140750642544708) (lf 7584210991) (lf 7584210991))) (node (node (lf 6420178585566483398790) (lf 1026919680013271092) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 62125695688749) (lf 1144016568389992506) (lf 62125695688749) (lf 62125695688749)) (node (lf 1728595) (lf 7674638246268285353998) (lf 1728595) (lf 1728595)) (lf 7986667575)) (node (node (lf 1677910037) (lf 131952938975276) (lf 1677910037) (lf 1677910037)) (node (lf 11511025036863824265240) (lf 1022398488668962828) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 6510305365) (lf 8191291199919214952470) (lf 6510305365) (lf 6510305365)) (lf 3260685)) (node (node (lf 1297089471254298640) (lf 14227816532) (lf 1297089471254298640) (lf 1297089471254298640)) (node (lf 139650796044462) (lf 1022420480512458788) (lf 139650796044462) (lf 139650796044462)) (node (lf 129757741858980) (lf 8191237171017337569328) (lf 129757741858980) (lf 129757741858980)) (lf 3547567))) (node (node (node (lf 1253509) (lf 12080021511) (lf 1253509) (lf 1253509)) (node (lf 90673421238059478307651620) (lf 1144009971319881774) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 52232238784587) (lf 7674512144379207122956) (lf 52232238784587) (lf 52232238784587)) (lf 16040714415)) (node (node (lf 9731956877) (lf 1144016568860000314) (lf 9731956877) (lf 9731956877)) (node (lf 1080961229026295952) (lf 126450683084876) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 119311307530437) (lf 5682272796012252938260) (lf 119311307530437) (lf 119311307530437)) (lf 1024123)) (node (node (lf 50031738740763) (lf 12080382004) (lf 50031738740763) (lf 50031738740763)) (node (lf 103916399648923) (lf 1022398488803180558) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332690034719) (lf 140747823972378) (lf 53332690034719) (lf 53332690034719)) (lf 3277079)) (node (node (lf 99517413531813) (lf 15435874394) (lf 99517413531813) (lf 99517413531813)) (node (lf 14161584323) (lf 1022431475763118118) (lf 14161584323) (lf 14161584323)) (node (lf 62129454243881) (lf 7010609525898806263864) (lf 62129454243881) (lf 62129454243881)) (lf 3260753)))) (node (node (node (node (lf 1138821) (lf 3457381) (lf 1138821) (lf 1138821)) (node (lf 8486285992611741450374) (lf 9371729702649489375262) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 98531217785703672605851654) (lf 1022424879901212728) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2056431) (lf 1153025970828460092) (lf 2056431) (lf 2056431))) (node (node (lf 11476787339) (lf 16912523388) (lf 11476787339) (lf 11476787339)) (node (lf 1433647) (lf 102261024309302) (lf 1433647) (lf 1433647)) (node (lf 122609439694991) (lf 7969930265536739541004) (lf 122609439694991) (lf 122609439694991)) (lf 974947)) (node (node (lf 14161240211) (lf 1144040758115811430) (lf 14161240211) (lf 14161240211)) (node (lf 103916265447603) (lf 1080980466318442580) (lf 103916265447603) (lf 103916265447603)) (node (lf 119311441649815) (lf 8191210134026410508308) (lf 119311441649815) (lf 119311441649815)) (lf 141304358756543)) (node (node (lf 4228112399) (lf 116560715481146) (lf 4228112399) (lf 4228112399)) (node (lf 139100905971885) (lf 1022424877485293588) (lf 139100905971885) (lf 139100905971885)) (node (lf 139652943757518) (lf 6789194543922755797030) (lf 139652943757518) (lf 139652943757518)) (lf 3309863))) (node (node (node (lf 172037) (lf 3457393) (lf 172037) (lf 172037)) (node (lf 11879653543) (lf 963857187716382750) (lf 11879653543) (lf 11879653543)) (node (lf 5973286983) (lf 1022424880303865918) (lf 5973286983) (lf 5973286983)) (node (lf 8389500973) (lf 936853183077679166) (lf 8389500973) (lf 8389500973))) (node (node (lf 81604190059559036492267526) (lf 95666437537838) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 131403519221903) (lf 102261024456762) (lf 131403519221903) (lf 131403519221903)) (node (lf 62128917192781) (lf 1153003977508569102) (lf 62128917192781) (lf 62128917192781)) (lf 1126035161941164210)) (node (node (lf 84023517438318590189256710) (lf 95669054717996) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 34638441930775) (lf 1080989262411497568) (lf 34638441930775) (lf 34638441930775)) (node (lf 12691792317210438467608) (lf 8191147084731138834454) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3416479)) (node (node (lf 122608365592727) (lf 16107044940) (lf 122608365592727) (lf 122608365592727)) (node (lf 8523341855) (lf 1022413882771505178) (lf 8523341855) (lf 8523341855)) (node (lf 1876195) (lf 1153022671488221232) (lf 1876195) (lf 1876195)) (lf 3178809))) (node (node (node (lf 204817) (lf 3383707) (lf 204817) (lf 204817)) (node (lf 11745452195) (lf 1144008871808434220) (lf 11745452195) (lf 11745452195)) (node (lf 6107537483) (lf 1022435876628267088) (lf 6107537483) (lf 6107537483)) (node (lf 8523735119) (lf 140750776762438) (lf 8523735119) (lf 8523735119))) (node (node (lf 7600842271574514024582) (lf 1144013269854748679) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 7583703057) (lf 9372080998813587701818) (lf 7583703057) (lf 7583703057)) (node (lf 14430150867) (lf 7674674275065304383502) (lf 14430150867) (lf 14430150867)) (lf 17114783975)) (node (node (lf 204821) (lf 116559910174766) (lf 204821) (lf 204821)) (node (lf 1531963) (lf 1022408384273760268) (lf 1531963) (lf 1531963)) (node (lf 8389353557) (lf 6789149501329412243482) (lf 8389353557) (lf 8389353557)) (lf 3211535)) (node (node (lf 11476983971) (lf 131955623329876) (lf 11476983971) (lf 11476983971)) (node (lf 516157) (lf 1022431475628900388) (lf 516157) (lf 516157)) (node (lf 108203214782563847118798918) (lf 8191246178216592326704) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3342661))) (node (node (node (lf 1384593) (lf 1089612) (lf 1384593) (lf 1384593)) (node (lf 103915728511147) (lf 9371900848231422787630) (lf 103915728511147) (lf 103915728511147)) (node (lf 52232238784527) (lf 1153011673955860492) (lf 52232238784527) (lf 52232238784527)) (lf 13577312605488510992464)) (node (node (lf 14026940557) (lf 1026937269984591879) (lf 14026940557) (lf 14026940557)) (node (lf 3959857203) (lf 1144040757645852748) (lf 3959857203) (lf 3959857203)) (node (lf 118761551708308) (lf 7010501419716539875348) (lf 118761551708308) (lf 118761551708308)) (lf 2072827)) (node (node (lf 10404369013426501148682) (lf 138550545711156) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 9224227824150619963546) (lf 1022408384407977998) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 69825498701903) (lf 7010555471708161441828) (lf 69825498701903) (lf 69825498701903)) (lf 3195163)) (node (node (lf 8412490009117514285188) (lf 15301640288) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1613893) (lf 140754334040102) (lf 1613893) (lf 1613893)) (node (lf 893003) (lf 7674701319752812838968) (lf 893003) (lf 893003)) (lf 3178841)))) (node (node (node (node (lf 1138823) (lf 3539303) (lf 1138823) (lf 1138823)) (node (lf 1384489) (lf 7822257243650597011486) (lf 1384489) (lf 1384489)) (node (lf 118211393151171) (lf 1022439173552586808) (lf 118211393151171) (lf 118211393151171)) (node (lf 1859755) (lf 7969930291925018607676) (lf 1859755) (lf 1859755))) (node (node (lf 7453250302387237781643) (lf 837756401035460638) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 61026184060967) (lf 1144030862041055286) (lf 61026184060967) (lf 61026184060967)) (node (lf 131406606491791) (lf 5534689832924518449166) (lf 131406606491791) (lf 131406606491791)) (lf 679987)) (node (node (lf 10182981044251920580612) (lf 10603642910) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 103915996995733) (lf 9371981933915436531796) (lf 103915996995733) (lf 103915996995733)) (node (lf 122609976533143) (lf 1153035863748902932) (lf 122609976533143) (lf 122609976533143)) (lf 9445881521099734106302)) (node (node (lf 34636696870935) (lf 125356808634426) (lf 34636696870935) (lf 34636696870935)) (node (lf 138551150198956) (lf 140752723279892) (lf 138551150198956) (lf 138551150198956)) (node (lf 6510338137) (lf 7010591501604692099110) (lf 6510338137) (lf 6510338137)) (lf 3359023))) (node (node (node (lf 1220741) (lf 3424627) (lf 1220741) (lf 1220741)) (node (lf 12416589993) (lf 1144001175227203614) (lf 12416589993) (lf 12416589993)) (node (lf 7047028805) (lf 1022425980218163268) (lf 7047028805) (lf 7047028805)) (node (lf 16175177901) (lf 1153043563148984382) (lf 16175177901) (lf 16175177901))) (node (node (lf 113809185431691) (lf 95666437832750) (lf 113809185431691) (lf 113809185431691)) (node (lf 7010555477762724118670) (lf 9371900854828492554298) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 101553901350691461298454544) (lf 7674539167076483022862) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 7852564565)) (node (node (lf 118208171548823) (lf 11543347244) (lf 118208171548823) (lf 118208171548823)) (node (lf 93696104730989123407855654) (lf 1144052852273938528) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14564384969) (lf 7969822184643240591382) (lf 14564384969) (lf 14564384969)) (lf 3211529)) (node (node (lf 999903581552459926) (lf 13825163342) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 69823216705567) (lf 1022424877887946778) (lf 69823216705567) (lf 69823216705567)) (node (lf 1876069) (lf 7231979457584931782704) (lf 1876069) (lf 1876069)) (lf 3391803))) (node (node (node (lf 598057) (lf 3506559) (lf 598057) (lf 598057)) (node (lf 12550758539) (lf 1144008871808598060) (lf 12550758539) (lf 12550758539)) (node (lf 113263322349706) (lf 124809066119256) (lf 113263322349706) (lf 113263322349706)) (node (lf 17114734831) (lf 1153043564356943952) (lf 17114734831) (lf 17114734831))) (node (node (lf 3288473615) (lf 126452763508790) (lf 3288473615) (lf 3288473615)) (node (lf 132503030849709) (lf 1135023662652096588) (lf 132503030849709) (lf 132503030849709)) (node (lf 14430134419) (lf 1153025967741452302) (lf 14430134419) (lf 14430134419)) (lf 17249001657)) (node (node (lf 729113) (lf 139649654702126) (lf 729113) (lf 729113)) (node (lf 32439015923739) (lf 1022421578413490188) (lf 32439015923739) (lf 32439015923739)) (node (lf 8389402701) (lf 1153018271965249562) (lf 8389402701) (lf 8389402701)) (lf 3195157)) (node (node (lf 1351717) (lf 14362083414) (lf 1351717) (lf 1351717)) (node (lf 499769) (lf 140754334023716) (lf 499769) (lf 499769)) (node (lf 135805189808295) (lf 8191291214212866113584) (lf 135805189808295) (lf 135805189808295)) (lf 3293511))) (node (node (node (lf 1646761) (lf 13825064967) (lf 1646761) (lf 1646761)) (node (lf 103915728511117) (lf 8486529190285791756334) (lf 103915728511117) (lf 103915728511117)) (node (lf 100949364644900102929465358) (lf 8191147079233580695564) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 13577312604388730732592)) (node (node (lf 1543675923) (lf 126452763508826) (lf 1543675923) (lf 1543675923)) (node (lf 12148170899) (lf 8855401038958056620110) (lf 12148170899) (lf 12148170899)) (node (lf 52232775721031) (lf 7010555462912068419604) (lf 52232775721031) (lf 52232775721031)) (lf 14020088513050675347516)) (node (node (lf 86871821664394) (lf 13825065014) (lf 86871821664394) (lf 86871821664394)) (node (lf 4094124085) (lf 1022424877082640398) (lf 4094124085) (lf 4094124085)) (node (lf 52232909938719) (lf 7010591500505180471332) (lf 52232909938719) (lf 52232909938719)) (lf 3211553)) (node (node (lf 1368103) (lf 17046683744) (lf 1368103) (lf 1368103)) (node (lf 97926681115941660810297348) (lf 1022424879364341808) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 909355) (lf 7674728341350577111096) (lf 909355) (lf 909355)) (lf 3342681))))) (node (node (node (node (node (lf 155655) (lf 3244381) (lf 155655) (lf 155655)) (node (lf 88858040197222780681601030) (lf 131956831289446) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8412670170696942895236) (lf 124806381764656) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 109412288176133264657432618) (lf 8191291218610912624696) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 5033271307) (lf 1089632) (lf 5033271307) (lf 5033271307)) (node (lf 130304812884109) (lf 9371783757939645825076) (lf 130304812884109) (lf 130304812884109)) (node (lf 131405666967751) (lf 8191183108030599725068) (lf 131405666967751) (lf 131405666967751)) (lf 9445818464107209818288)) (node (node (lf 10403094675) (lf 1035953267681312868) (lf 10403094675) (lf 10403094675)) (node (lf 33538930286629) (lf 1026933971449806926) (lf 33538930286629) (lf 33538930286629)) (node (lf 103367511432038939215151126) (lf 7674674278363839266836) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 139105000063164)) (node (node (lf 2080595991) (lf 15301640246) (lf 2080595991) (lf 2080595991)) (node (lf 68723570860077) (lf 124804100063246) (lf 68723570860077) (lf 68723570860077)) (node (lf 69825364418591) (lf 7674701308757696561188) (lf 69825364418591) (lf 69825364418591)) (lf 3195173))) (node (node (node (lf 1335435) (lf 3359083) (lf 1335435) (lf 1335435)) (node (lf 3288670245) (lf 927828390697353246) (lf 3288670245) (lf 3288670245)) (node (lf 8486430125394151096454) (lf 1022424880169648188) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7584194661) (lf 1153043563014766652) (lf 7584194661) (lf 7584194661))) (node (node (lf 774698310208405636) (lf 837764097751072812) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 97318524510375) (lf 1080989262411497526) (lf 97318524510375) (lf 97318524510375)) (node (lf 8781650092566125265038) (lf 6493929531958414721038) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 2023603)) (node (node (lf 7822230218758660702340) (lf 10603937822) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 846777897163571364) (lf 1144031961552732246) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 9076770979996205891734) (lf 7231817313704694988822) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 141304359002353)) (node (node (lf 105014032031895) (lf 13825065036) (lf 105014032031895) (lf 105014032031895)) (node (lf 4228341791) (lf 1022424877619511318) (lf 4228341791) (lf 4228341791)) (node (lf 6510338129) (lf 1153025969352065062) (lf 6510338129) (lf 6510338129)) (lf 3424565))) (node (node (node (lf 319495) (lf 3219847) (lf 319495) (lf 319495)) (node (lf 3959808043) (lf 783720899605282860) (lf 3959808043) (lf 3959808043)) (node (lf 14027399367) (lf 140752723673156) (lf 14027399367) (lf 14027399367)) (node (lf 7584211047) (lf 8191291225207982391364) (lf 7584211047) (lf 7584211047))) (node (node (lf 113810124955787) (lf 1144009971924451374) (lf 113810124955787) (lf 113810124955787)) (node (lf 8781505959233624260750) (lf 1135009369000984634) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 131955422773392) (lf 7305658328797149446158) (lf 131955422773392) (lf 131955422773392)) (lf 8523800631)) (node (node (lf 963857191877664902) (lf 11543511084) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 3825655849) (lf 124807724097604) (lf 3825655849) (lf 3825655849)) (node (lf 6376087579) (lf 8191210135125922136086) (lf 6376087579) (lf 6376087579)) (lf 3178765)) (node (node (lf 794655) (lf 138552290541646) (lf 794655) (lf 794655)) (node (lf 140200551866527) (lf 1022408385884373028) (lf 140200551866527) (lf 140200551866527)) (node (lf 107598678076773038304280612) (lf 1153025970023153712) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3375425))) (node (node (node (lf 1384583) (lf 11543814188) (lf 1384583) (lf 1384583)) (node (lf 33538393350157) (lf 9372080991117006307372) (lf 33538393350157) (lf 33538393350157)) (node (lf 5167947789) (lf 6493893502061884063756) (lf 5167947789) (lf 5167947789)) (lf 16040911023)) (node (node (lf 401425) (lf 1035930177802911802) (lf 401425) (lf 401425)) (node (lf 797232803100295312) (lf 138546787336268) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 5973385237) (lf 8191291195521168441358) (lf 5973385237) (lf 5973385237)) (lf 140753998905528)) (node (node (lf 14563877013) (lf 116560312827956) (lf 14563877013) (lf 14563877013)) (node (lf 105016045559979) (lf 1022439170599796748) (lf 105016045559979) (lf 105016045559979)) (node (lf 53332690034775) (lf 8191291202118238208026) (lf 53332690034775) (lf 53332690034775)) (lf 3162391)) (node (node (lf 88255274414894044227608580) (lf 139652339056726) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 4765294659) (lf 1022421580158320678) (lf 4765294659) (lf 4765294659)) (node (lf 9076870067985174806694) (lf 999895881279586352) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3457359)))) (node (node (node (node (lf 548883) (lf 3514795) (lf 548883) (lf 548883)) (node (lf 127005338443943) (lf 139654889193596) (lf 127005338443943) (lf 127005338443943)) (node (lf 47834058006599) (lf 140754334122032) (lf 47834058006599) (lf 47834058006599)) (node (lf 1941707) (lf 999900279326097464) (lf 1941707) (lf 1941707))) (node (node (lf 11476770955) (lf 15436128358) (lf 11476770955) (lf 11476770955)) (node (lf 8707709976289488486540) (lf 9371981916323250487348) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 131405666967695) (lf 7674701295563557027852) (lf 131405666967695) (lf 131405666967695)) (lf 958563)) (node (node (lf 12013723795) (lf 1144039658134208519) (lf 12013723795) (lf 12013723795)) (node (lf 93089501971846011145191444) (lf 1026937269984641108) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 122610110881991) (lf 7969840197942238478356) (lf 122610110881991) (lf 122610110881991)) (lf 14093884496544902398014)) (node (node (lf 2080563215) (lf 17046683702) (lf 2080563215) (lf 2080563215)) (node (lf 103916399665325) (lf 1022418280415428628) (lf 103916399665325) (lf 103916399665325)) (node (lf 122609976598687) (lf 936838889426518052) (lf 122609976598687) (lf 122609976598687)) (lf 3162407))) (node (node (node (lf 1597603) (lf 3375473) (lf 1597603) (lf 1597603)) (node (lf 7046832169) (lf 954849988864278558) (lf 7046832169) (lf 7046832169)) (node (lf 1646665) (lf 124807187071036) (lf 1646665) (lf 1646665)) (node (lf 8389501029) (lf 7674737351848366751806) (lf 8389501029) (lf 8389501029))) (node (node (lf 1171471) (lf 1144008872278605868) (lf 1171471) (lf 1171471)) (node (lf 97318524477583) (lf 1135039055815114806) (lf 97318524477583) (lf 97318524477583)) (node (lf 62127843434573) (lf 7305586271203111387150) (lf 62127843434573) (lf 62127843434573)) (lf 1859795)) (node (node (lf 47832447000599) (lf 131951999451166) (lf 47832447000599) (lf 47832447000599)) (node (lf 846777897163456660) (lf 138546787385434) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 53332287348809) (lf 1153006177068728342) (lf 53332287348809) (lf 53332287348809)) (lf 3227907)) (node (node (lf 122608365592731) (lf 786508) (lf 122608365592731) (lf 122608365592731)) (node (lf 8523341879) (lf 124804636934166) (lf 8523341879) (lf 8523341879)) (node (lf 1859683) (lf 7674674293757002055728) (lf 1859683) (lf 1859683)) (lf 3424567))) (node (node (node (lf 1368199) (lf 3473789) (lf 1368199) (lf 1368199)) (node (lf 11611234467) (lf 837764094731173932) (lf 11611234467) (lf 11611234467)) (node (lf 14564335817) (lf 124807858159686) (lf 14564335817) (lf 14564335817)) (node (lf 8523735143) (lf 8191291226307494019142) (lf 8523735143) (lf 8523735143))) (node (node (lf 7600770206283894702214) (lf 1035926879268028468) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 7583703087) (lf 9298185936127558189114) (lf 7583703087) (lf 7583703087)) (node (lf 5839167571) (lf 792711606722494478) (lf 5839167571) (lf 5839167571)) (lf 2089207)) (node (node (lf 204823) (lf 139649520484396) (lf 204823) (lf 204823)) (node (lf 12416622761) (lf 1022399588180606988) (lf 12416622761) (lf 12416622761)) (node (lf 6510305357) (lf 1153035863883120662) (lf 6510305357) (lf 6510305357)) (lf 3293453)) (node (node (lf 2617548835) (lf 14227865684) (lf 2617548835) (lf 2617548835)) (node (lf 139650796044446) (lf 1022421580024102948) (lf 139650796044446) (lf 139650796044446)) (node (lf 125909249589412) (lf 882802290967740464) (lf 125909249589412) (lf 125909249589412)) (lf 3178821))) (node (node (node (lf 1384581) (lf 1089590) (lf 1384581) (lf 1384581)) (node (lf 90673421184014633310388236) (lf 837765194645454894) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 52232238784583) (lf 8191020978444014092300) (lf 52232238784583) (lf 52232238784583)) (lf 9372026984762097385646)) (node (node (lf 11879456911) (lf 1144016568994218042) (lf 11879456911) (lf 11879456911)) (node (lf 1080961228892078224) (lf 131948912312396) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 119311307530389) (lf 6789077440436839301140) (lf 119311307530389) (lf 119311307530389)) (lf 1040507)) (node (node (lf 10404224882845061103626) (lf 125356405981236) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 105015911276699) (lf 1022399588314824718) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332690001999) (lf 7010510435711887654948) (lf 53332690001999) (lf 53332690001999)) (lf 3293463)) (node (node (lf 125905692598437) (lf 16107044954) (lf 125905692598437) (lf 125905692598437)) (node (lf 13624729795) (lf 1022435873809694758) (lf 13624729795) (lf 13624729795)) (node (lf 62129454227497) (lf 7674692312553558081592) (lf 62129454227497) (lf 62129454227497)) (lf 3342673)))) (node (node (node (node (lf 1204357) (lf 3408231) (lf 1204357) (lf 1204357)) (node (lf 1035920284480454790) (lf 8412526032412612132894) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 98531217821732469624815622) (lf 1022425979412856888) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1958091) (lf 7969876248729490063420) (lf 1958091) (lf 1958091))) (node (node (lf 13624270987) (lf 17046741118) (lf 13624270987) (lf 13624270987)) (node (lf 26941189349415) (lf 1144016568389681206) (lf 26941189349415) (lf 26941189349415)) (node (lf 131406606491847) (lf 8191291194421656813580) (lf 131406606491847) (lf 131406606491847)) (lf 974931)) (node (node (lf 7748434236364146507923) (lf 1144040758250029158) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716973740197) (lf 1135023662652194900) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804250415255) (lf 7674728321559367811092) (lf 135804250415255) (lf 135804250415255)) (lf 140204310257855)) (node (node (lf 6375596047) (lf 117660227125306) (lf 6375596047) (lf 6375596047)) (node (lf 103916332548268) (lf 1022431474555158548) (lf 103916332548268) (lf 103916332548268)) (node (lf 122609909481630) (lf 792724800862027814) (lf 122609909481630) (lf 122609909481630)) (lf 3326247))) (node (node (node (lf 303109) (lf 3482023) (lf 303109) (lf 303109)) (node (lf 12416524455) (lf 9371909846634584522782) (lf 12416524455) (lf 12416524455)) (node (lf 7047028807) (lf 1022431477373730878) (lf 7047028807) (lf 7047028807)) (node (lf 7315497005) (lf 1153035866567475262) (lf 7315497005) (lf 7315497005))) (node (node (lf 81605370651179753903570950) (lf 837765197128482862) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 105015105904783) (lf 1080966172667117626) (lf 105015105904783) (lf 105015105904783)) (node (lf 62128917192777) (lf 6493947546356924235790) (lf 62128917192777) (lf 62128917192777)) (lf 8389566565)) (node (node (lf 84023517546404981246148614) (lf 98967589650476) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 31339772698647) (lf 1144039658134208608) (lf 31339772698647) (lf 31339772698647)) (node (lf 12691792317210304249880) (lf 1153018271696814102) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3547567)) (node (node (lf 122608365592719) (lf 16912449612) (lf 122608365592719) (lf 122608365592719)) (node (lf 34638576148527) (lf 1022418280818081818) (lf 34638576148527) (lf 34638576148527)) (node (lf 1892579) (lf 7969840213335401267248) (lf 1892579) (lf 1892579)) (lf 3277113))) (node (node (node (lf 335889) (lf 3408255) (lf 335889) (lf 335889)) (node (lf 12550791339) (lf 9371900847131911159852) (lf 12550791339) (lf 12550791339)) (node (lf 6107553867) (lf 1022439175163199568) (lf 6107553867) (lf 6107553867)) (node (lf 8523735087) (lf 8191327260602071187536) (lf 8523735087) (lf 8523735087))) (node (node (lf 1187857) (lf 1144013270459334708) (lf 1187857) (lf 1187857)) (node (lf 91882494582086001678942224) (lf 113256140750924) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14295916739) (lf 8191183109130111352846) (lf 14295916739) (lf 14295916739)) (lf 17114783959)) (node (node (lf 3825410069) (lf 11677679662) (lf 3825410069) (lf 3825410069)) (node (lf 34638710399003) (lf 1022413881831981068) (lf 34638710399003) (lf 34638710399003)) (node (lf 8389353549) (lf 7010555466210603302938) (lf 8389353549) (lf 8389353549)) (lf 3244303)) (node (node (lf 12013854883) (lf 138552693194836) (lf 12013854883) (lf 12013854883)) (node (lf 516153) (lf 1022435873675477028) (lf 516153) (lf 516153)) (node (lf 108203214782563847118798886) (lf 891809490222497840) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3162439))) (node (node (node (lf 1646737) (lf 1105996) (lf 1646737) (lf 1646737)) (node (lf 103915460059301) (lf 95663954804782) (lf 103915460059301) (lf 103915460059301)) (node (lf 52232104534031) (lf 7010555458514021908492) (lf 52232104534031) (lf 52232104534031)) (lf 13577312605488510992432)) (node (node (lf 14027202705) (lf 1144030862511161428) (lf 14027202705) (lf 14027202705)) (node (lf 3959873587) (lf 1135039055815114828) (lf 3959873587) (lf 3959873587)) (node (lf 972894631594852500) (lf 7674584206371291693076) (lf 972894631594852500) (lf 972894631594852500)) (lf 2089211)) (node (node (lf 102815008776339) (lf 139650057355316) (lf 102815008776339) (lf 102815008776339)) (node (lf 9224218816401005428890) (lf 1022413881966198798) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 69825498701855) (lf 7674638258362913259556) (lf 69825498701855) (lf 69825498701855)) (lf 3244315)) (node (node (lf 8412526037914533249156) (lf 15435874400) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 55531042086981) (lf 1022418282294476848) (lf 55531042086981) (lf 55531042086981)) (node (lf 892971) (lf 8191210153817619808312) (lf 892971) (lf 892971)) (lf 3211609)))) (node (node (node (node (lf 1204359) (lf 3211625) (lf 1204359) (lf 1204359)) (node (lf 2751782949) (lf 837756398149779486) (lf 2751782949) (lf 2751782949)) (node (lf 127007486173379) (lf 124806918635576) (lf 127007486173379) (lf 127007486173379)) (node (lf 2056395) (lf 8191291220809935880252) (lf 2056395) (lf 2056395))) (node (node (lf 1155085) (lf 1026907585385365534) (lf 1155085) (lf 1155085)) (node (lf 34637904994319) (lf 1135024762163740726) (lf 34637904994319) (lf 34637904994319)) (node (lf 8781650092566125297862) (lf 5682263785514463297550) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 111830139851395718072385586)) (node (node (lf 10182981059645284720644) (lf 102265185058846) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 103916265447589) (lf 9298239993616737894484) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804653068439) (lf 999880488116797460) (lf 135804653068439) (lf 135804653068439)) (lf 9445881521099733975230)) (node (node (lf 52228882915351) (lf 126456320278586) (lf 52228882915351) (lf 52228882915351)) (node (lf 138551150149804) (lf 1022401787874983958) (lf 138551150149804) (lf 138551150149804)) (node (lf 6510338129) (lf 828753597881057318) (lf 6510338129) (lf 6510338129)) (lf 3408175))) (node (node (node (lf 1351813) (lf 3539315) (lf 1351813) (lf 1351813)) (node (lf 828759099802173604) (lf 8486529181489698734110) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 5973352521) (lf 1022431477776384068) (lf 5973352521) (lf 5973352521)) (node (lf 16980484325) (lf 140750239891518) (lf 16980484325) (lf 16980484325))) (node (node (lf 96217938927759) (lf 95666437881902) (lf 96217938927759) (lf 96217938927759)) (node (lf 8781505959783715651750) (lf 963872580879171642) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 101553901350691461164236816) (lf 8191048001141289992206) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 7852564533)) (node (node (lf 118208171532435) (lf 113261241024556) (lf 118208171532435) (lf 118208171532435)) (node (lf 93696104730989123407855638) (lf 9371981942711529554020) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14564384921) (lf 8191183113528157863958) (lf 14564384921) (lf 14564384921)) (lf 3227913)) (node (node (lf 999903581552459918) (lf 13825212494) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 69823216672815) (lf 1022425977399590938) (lf 69823216672815) (lf 69823216672815)) (node (lf 64328477483045) (lf 7305766433879904206896) (lf 64328477483045) (lf 64328477483045)) (lf 3440955))) (node (node (node (lf 79791760605869320014184452) (lf 3539327) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1417261) (lf 9298185928430976794668) (lf 1417261) (lf 1417261)) (node (lf 44535388921869) (lf 140752723837016) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175194319) (lf 140751447851088) (lf 16175194319) (lf 16175194319))) (node (node (lf 5435957263) (lf 139646903238710) (lf 5435957263) (lf 5435957263)) (node (lf 132503030849705) (lf 1144030862041055308) (lf 132503030849705) (lf 132503030849705)) (node (lf 963886882651390098) (lf 7305793436785970806798) (lf 963886882651390098) (lf 963886882651390098)) (lf 16577667257)) (node (node (lf 10268893333) (lf 12080037940) (lf 10268893333) (lf 10268893333)) (node (lf 94905178124558541550665770) (lf 1022424876948422668) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8389304397) (lf 7674674281662374150170) (lf 8389304397) (lf 8389304397)) (lf 3227925)) (node (node (lf 55528894341157) (lf 125358687682646) (lf 55528894341157) (lf 55528894341157)) (node (lf 499761) (lf 1022413883576811558) (lf 499761) (lf 499761)) (node (lf 1108016365720846534) (lf 936845486496284720) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3342663))) (node (node (node (lf 7379454317793767374980) (lf 14362386518) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 130304812916909) (lf 9371972905825460846638) (lf 130304812916909) (lf 130304812916909)) (node (lf 114912858300615) (lf 792710507210866700) (lf 114912858300615) (lf 114912858300615)) (lf 141303419117745)) (node (node (lf 1812111379) (lf 125353251864672) (lf 1812111379) (lf 1812111379)) (node (lf 12550824099) (lf 9371909873022863589454) (lf 12550824099) (lf 12550824099)) (node (lf 52232775720983) (lf 7674638249566820237332) (lf 52232775720983) (lf 52232775720983)) (lf 141304224653501)) (node (node (lf 102265185853586) (lf 14227767350) (lf 102265185853586) (lf 102265185853586)) (node (lf 4094124077) (lf 1022425976594284558) (lf 4094124077) (lf 4094124077)) (node (lf 69825364451407) (lf 7674674287159932289060) (lf 69825364451407) (lf 69825364451407)) (lf 3244321)) (node (node (lf 30239724216359) (lf 126459138850916) (lf 30239724216359) (lf 30239724216359)) (node (lf 97926681115943860034904068) (lf 1022425978875985968) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 811083) (lf 7674737348549831868472) (lf 811083) (lf 811083)) (lf 3359067))))) (node (node (node (node (node (lf 155659) (lf 3342685) (lf 155659) (lf 155659)) (node (lf 88859811084653856798556166) (lf 138553901154406) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1026937276495052932) (lf 140749300326448) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1958125) (lf 936849884542795832) (lf 1958125) (lf 1958125))) (node (node (lf 1812062219) (lf 786439) (lf 1812062219) (lf 1812062219)) (node (lf 6936768500368374268044) (lf 8412670159695316156468) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912858267791) (lf 7969840193544191967244) (lf 114912858267791) (lf 114912858267791)) (lf 1153054011731607728)) (node (node (lf 12013707411) (lf 1135032459349426276) (lf 12013707411) (lf 12013707411)) (node (lf 33538930286613) (lf 1080977167783559246) (lf 33538930286613) (lf 33538930286613)) (node (lf 122610110882003) (lf 828743702276407316) (lf 122610110882003) (lf 122610110882003)) (lf 2089087)) (node (node (lf 2080595983) (lf 15435874358) (lf 2080595983) (lf 2080595983)) (node (lf 4094074925) (lf 1022401787740766228) (lf 4094074925) (lf 4094074925)) (node (lf 69825364353055) (lf 8191210142822503530532) (lf 69825364353055) (lf 69825364353055)) (lf 3227941))) (node (node (node (lf 1597579) (lf 3391851) (lf 1597579) (lf 1597579)) (node (lf 3825541157) (lf 927828391100006430) (lf 3825541157) (lf 3825541157)) (node (lf 8486466154191170060422) (lf 1130512370738184252) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8389533805) (lf 140750105673788) (lf 8389533805) (lf 8389533805))) (node (node (lf 79174300680324) (lf 1026915281966759980) (lf 79174300680324) (lf 79174300680324)) (node (lf 105015240155307) (lf 1144039658134208566) (lf 105015240155307) (lf 105015240155307)) (node (lf 8781650092016033906830) (lf 6789077437138304417806) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 2056419)) (node (node (lf 954862087049461892) (lf 10603986974) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 846777897163571348) (lf 1144031961552781398) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 9076798001593970114710) (lf 7674539171474529533974) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 17249067249)) (node (node (lf 122606218076311) (lf 14227767372) (lf 122606218076311) (lf 122606218076311)) (node (lf 8523341883) (lf 1022425977131155478) (lf 8523341883) (lf 8523341883)) (node (lf 794713) (lf 1153029267886997542) (lf 794713) (lf 794713)) (lf 3473717))) (node (node (node (lf 581639) (lf 3375485) (lf 581639) (lf 581639)) (node (lf 3959775267) (lf 9371729710346070769708) (lf 3959775267) (lf 3959775267)) (node (lf 14564270279) (lf 140754334285892) (lf 14564270279) (lf 14564270279)) (node (lf 8523751535) (lf 936856481612562500) (lf 8523751535) (lf 8523751535))) (node (node (lf 113811198697611) (lf 98964972421172) (lf 113811198697611) (lf 113811198697611)) (node (lf 1450033) (lf 1080966172667281466) (lf 1450033) (lf 1450033)) (node (lf 1080978823360086160) (lf 1153012773601722382) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 7986798679)) (node (node (lf 963857191810515078) (lf 125355869110316) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 3825655833) (lf 15234719848) (lf 3825655833) (lf 3825655833)) (node (lf 6107586587) (lf 7674728322658879438870) (lf 6107586587) (lf 6107586587)) (lf 3195149)) (node (node (lf 794649) (lf 139651802185806) (lf 794649) (lf 794649)) (node (lf 140200551768223) (lf 1022413883442593828) (lf 140200551768223) (lf 140200551768223)) (node (lf 107598382910851810972958756) (lf 7305793455477668479024) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 3408193))) (node (node (node (lf 1646727) (lf 11678031918) (lf 1646727) (lf 1646727)) (node (lf 33538124849165) (lf 9371756733043346669614) (lf 33538124849165) (lf 33538124849165)) (node (lf 100344827885064449117683724) (lf 1152999579327774732) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 17114718415)) (node (node (lf 663569) (lf 1035930177937129530) (lf 663569) (lf 663569)) (node (lf 1080961229026328744) (lf 139646433181772) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 48933972254741) (lf 1153035863346249742) (lf 48933972254741) (lf 48933972254741)) (lf 16510550200)) (node (node (lf 14564139161) (lf 117659824472116) (lf 14564139161) (lf 14564139161)) (node (lf 105016045559963) (lf 124803965845516) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332690034767) (lf 1153035864151556122) (lf 53332690034767) (lf 53332690034767)) (lf 3211543)) (node (node (lf 99517413499043) (lf 786522) (lf 99517413499043) (lf 99517413499043)) (node (lf 13356277955) (lf 1022424878693253158) (lf 13356277955) (lf 13356277955)) (node (lf 62129454243941) (lf 1153043562209460272) (lf 62129454243941) (lf 62129454243941)) (lf 3211601)))) (node (node (node (node (lf 548899) (lf 3391845) (lf 548899) (lf 548899)) (node (lf 127005338427555) (lf 7822194193255813709854) (lf 127005338427555) (lf 127005338427555)) (node (lf 56630687948871) (lf 1022420481854636088) (lf 56630687948871) (lf 56630687948871)) (node (lf 1941675) (lf 1153043562746331192) (lf 1941675) (lf 1941675))) (node (node (lf 13624254603) (lf 15435874311) (lf 13624254603) (lf 13624254603)) (node (lf 8707709974640019669132) (lf 9372026952319524274228) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 122609439695047) (lf 8191237151226128269324) (lf 122609439695047) (lf 122609439695047)) (lf 958547)) (node (node (lf 14161207443) (lf 1144039658738401380) (lf 14161207443) (lf 14161207443)) (node (lf 93091568025198314593337380) (lf 1080980466318393428) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804653084887) (lf 1153024868632461332) (lf 135804653084887) (lf 135804653084887)) (lf 14093884496544365527102)) (node (node (lf 4228112407) (lf 12482871354) (lf 4228112407) (lf 4228112407)) (node (lf 139100906021045) (lf 1022420479438716948) (lf 139100906021045) (lf 139100906021045)) (node (lf 140202699579551) (lf 1153035864822644772) (lf 140202699579551) (lf 140202699579551)) (lf 3211559))) (node (node (node (lf 7158066364012550996100) (lf 3408241) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7046897705) (lf 8855392005370522796062) (lf 7046897705) (lf 7046897705)) (node (lf 4899528773) (lf 138001326604348) (lf 4899528773) (lf 4899528773)) (node (lf 7315693645) (lf 7969930293024530235454) (lf 7315693645) (lf 7315693645))) (node (node (lf 25840603766799) (lf 1144008872412823596) (lf 25840603766799) (lf 25840603766799)) (node (lf 105015240155279) (lf 927843783054819386) (lf 105015240155279) (lf 105015240155279)) (node (lf 62128917192783) (lf 7674521152677973508110) (lf 62128917192783) (lf 62128917192783)) (lf 1859763)) (node (node (lf 47832447049751) (lf 138549069316126) (lf 47832447049751) (lf 47832447049751)) (node (lf 31339772796951) (lf 139646433230938) (lf 31339772796951) (lf 31339772796951)) (node (lf 103971162662587912732344344) (lf 7010555464011580047382) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3260675)) (node (node (lf 105014031999119) (lf 15301640268) (lf 105014031999119) (lf 105014031999119)) (node (lf 4228243487) (lf 1022407285701640218) (lf 4228243487) (lf 4228243487)) (node (lf 827491) (lf 8191183127821809025072) (lf 827491) (lf 827491)) (lf 3473719))) (node (node (node (lf 1630343) (lf 3539325) (lf 1630343) (lf 1630343)) (node (lf 12550774955) (lf 8412553061706957799468) (lf 12550774955) (lf 12550774955)) (node (lf 1663051) (lf 140752723689542) (lf 1663051) (lf 1663051)) (node (lf 7449927759) (lf 936857581124190278) (lf 7449927759) (lf 7449927759))) (node (node (lf 7600842263877932630150) (lf 1135006071204577332) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 7583703085) (lf 9371972912422530613306) (lf 7583703085) (lf 7583703085)) (node (lf 6107603027) (lf 1153018271159943182) (lf 6107603027) (lf 6107603027)) (lf 2023655)) (node (node (lf 3825410071) (lf 11677384750) (lf 3825410071) (lf 3825410071)) (node (lf 12416622745) (lf 1022401787203895308) (lf 12416622745) (lf 12416622745)) (node (lf 8389402715) (lf 999881587628425238) (lf 8389402715) (lf 8389402715)) (lf 3326221)) (node (node (lf 11208532131) (lf 125358553464916) (lf 11208532131) (lf 11208532131)) (node (lf 1144019321196232862) (lf 1022424878559035428) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1892455) (lf 1153029268558086192) (lf 1892455) (lf 1892455)) (lf 3195205))) (node (node (node (lf 1646725) (lf 442375) (lf 1646725) (lf 1646725)) (node (lf 90673421238059478307651596) (lf 9371783754641110941742) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 44535523106831) (lf 1153006176397639692) (lf 44535523106831) (lf 44535523106831)) (lf 1974385)) (node (node (lf 14026940559) (lf 116553870311431) (lf 14026940559) (lf 14026940559)) (node (lf 1466419) (lf 138546787385420) (lf 1466419) (lf 1466419)) (node (lf 119311307415701) (lf 7674521155976508391444) (lf 119311307415701) (lf 119311307415701)) (lf 1007707)) (node (node (lf 10404368998033136959498) (lf 126455917625396) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 9224227824150620029098) (lf 1022401787338113038) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 69825498701911) (lf 1153012775078117412) (lf 69825498701911) (lf 69825498701911)) (lf 3326231)) (node (node (lf 125906229502117) (lf 16912449626) (lf 125906229502117) (lf 125906229502117)) (node (lf 14161600707) (lf 124805710676006) (lf 14161600707) (lf 14161600707)) (node (lf 13282128667113555558440) (lf 8191201146618365050936) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3424599)))) (node (node (node (node (lf 1335429) (lf 3424615) (lf 1335429) (lf 1335429)) (node (lf 1035923583082487942) (lf 9371756724247253647390) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 98531217821735768226848774) (lf 1022431476971077688) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1958059) (lf 1153029269363392572) (lf 1958059) (lf 1958059))) (node (node (lf 11476885643) (lf 17046757502) (lf 11476885643) (lf 11476885643)) (node (lf 34637904994343) (lf 1135020364117164086) (lf 34637904994343) (lf 34637904994343)) (node (lf 122609439662223) (lf 1153035863212032012) (lf 122609439662223) (lf 122609439662223)) (lf 974899)) (node (node (lf 1220629) (lf 94568603549726) (lf 1220629) (lf 1220629)) (node (lf 101716973740181) (lf 1144030862041153620) (lf 101716973740181) (lf 101716973740181)) (node (lf 122609976631447) (lf 8191291198819703324692) (lf 122609976631447) (lf 122609976631447)) (lf 140203773386943)) (node (node (lf 6375858207) (lf 12482986042) (lf 6375858207) (lf 6375858207)) (node (lf 1135011022429913260) (lf 1022435872601735188) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 139652943757470) (lf 1153018272770555942) (lf 139652943757470) (lf 139652943757470)) (lf 3375405))) (node (node (node (lf 565253) (lf 3539313) (lf 565253) (lf 565253)) (node (lf 11879653541) (lf 86867861782558) (lf 11879653541) (lf 11879653541)) (node (lf 5436416069) (lf 1022435875420307518) (lf 5436416069) (lf 5436416069)) (node (lf 16175177957) (lf 8191327250706466537534) (lf 16175177957) (lf 16175177957))) (node (node (lf 81605370723237347941498886) (lf 927837189676056622) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 105015105872015) (lf 927843784262795322) (lf 105015105872015) (lf 105015105872015)) (node (lf 62128917192721) (lf 7010456380421731205134) (lf 62128917192721) (lf 62128917192721)) (lf 8389566549)) (node (node (lf 84023517546408279848181766) (lf 11543167020) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 34638307581975) (lf 1144040757645852768) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311441764553) (lf 7305739397988488773654) (lf 119311441764553) (lf 119311441764553)) (lf 3383707)) (node (node (lf 855771350710796430) (lf 17046683724) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 69823216705591) (lf 1022420479841370138) (lf 69823216705591) (lf 69823216705591)) (node (lf 1859779) (lf 8191201142220318539824) (lf 1859779) (lf 1859779)) (lf 3309881))) (node (node (node (lf 598033) (lf 3441023) (lf 598033) (lf 598033)) (node (lf 11745452171) (lf 963864884297777196) (lf 11745452171) (lf 11745452171)) (node (lf 13893198019) (lf 124808529248336) (lf 13893198019) (lf 13893198019)) (node (lf 7449731119) (lf 1153040265822011472) (lf 7449731119) (lf 7449731119))) (node (node (lf 1140973581) (lf 102263507337270) (lf 1140973581) (lf 1140973581)) (node (lf 97318524526761) (lf 1026933971449659468) (lf 97318524526761) (lf 97318524526761)) (node (lf 14295916691) (lf 1153024868229808142) (lf 14295916691) (lf 14295916691)) (lf 16577781975)) (node (node (lf 5972893717) (lf 11677728814) (lf 5972893717) (lf 5972893717)) (node (lf 33539064487963) (lf 1022418279878557708) (lf 33539064487963) (lf 33539064487963)) (node (lf 6510256205) (lf 7674638252865355120666) (lf 6510256205) (lf 6510256205)) (lf 3260687)) (node (node (lf 12013887651) (lf 139652204838996) (lf 12013887651) (lf 12013887651)) (node (lf 516145) (lf 124805576458276) (lf 516145) (lf 516145)) (node (lf 108203214782563297027211302) (lf 1153030368069730352) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3211591))) (node (node (node (lf 1384601) (lf 13825064965) (lf 1384601) (lf 1384601)) (node (lf 103915728511141) (lf 1080959575597465646) (lf 103915728511141) (lf 103915728511141)) (node (lf 52232104501263) (lf 7231916387398939181068) (lf 52232104501263) (lf 52232104501263)) (lf 13577312605488510795824)) (node (node (lf 936845489248256140) (lf 1144030862645379156) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 12550840499) (lf 963883575995449422) (lf 12550840499) (lf 12550840499)) (node (lf 117112082825364) (lf 7674593213570546450452) (lf 117112082825364) (lf 117112082825364)) (lf 2056379)) (node (node (lf 102815008776331) (lf 12482723894) (lf 102815008776331) (lf 102815008776331)) (node (lf 9224227823600260169882) (lf 1022418280012775438) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 52232909938767) (lf 792723701350400036) (lf 52232909938767) (lf 52232909938767)) (lf 3277083)) (node (node (lf 8412526040113556504708) (lf 16107044960) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926090784102505085681668) (lf 1022420481317765168) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 909411) (lf 855785091249979448) (lf 909411) (lf 909411)) (lf 3227993)))) (node (node (node (node (lf 1335431) (lf 3228009) (lf 1335431) (lf 1335431)) (node (lf 3288670247) (lf 9371783745845017919518) (lf 3288670247) (lf 3288670247)) (node (lf 127008023044291) (lf 140752723574840) (lf 127008023044291) (lf 127008023044291)) (node (lf 1663147) (lf 1153035866433257532) (lf 1663147) (lf 1663147))) (node (node (lf 9887652990688889487364) (lf 783720902222528556) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 34637770711055) (lf 1144031961552699446) (lf 34637770711055) (lf 34637770711055)) (node (lf 8191291231262545068174) (lf 7674512145478718750734) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 2056439)) (node (node (lf 117110136283283) (lf 10603823134) (lf 117110136283283) (lf 117110136283283)) (node (lf 103916265447573) (lf 9372081013107238862932) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804116066455) (lf 140747421319188) (lf 135804116066455) (lf 135804116066455)) (lf 9445881521099197104318)) (node (node (lf 52231030431771) (lf 131953878499386) (lf 52231030431771) (lf 52231030431771)) (node (lf 1564735) (lf 1022413882503069718) (lf 1564735) (lf 1564735)) (node (lf 794719) (lf 1153022670817132582) (lf 794719) (lf 794719)) (lf 3457327))) (node (node (node (lf 1613957) (lf 3252619) (lf 1613957) (lf 1613957)) (node (lf 1400875) (lf 9371972897029367824414) (lf 1400875) (lf 1400875)) (node (lf 7047094345) (lf 1022435875822960708) (lf 7047094345) (lf 7047094345)) (node (lf 15906676909) (lf 7674737355146901635140) (lf 15906676909) (lf 15906676909))) (node (node (lf 113810124972175) (lf 1026916381478387758) (lf 113810124972175) (lf 113810124972175)) (node (lf 8781442908838841073806) (lf 963872581281824826) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 132505178595529) (lf 1153006176531857422) (lf 132505178595529) (lf 132505178595529)) (lf 7852433461)) (node (node (lf 711652314142883974) (lf 116559775957036) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 93696104730988573316399126) (lf 9372026978707803340900) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14564368585) (lf 7674692293861860409366) (lf 14564368585) (lf 14564368585)) (lf 3260681)) (node (node (lf 999903581552427150) (lf 125358150811726) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 69823216672799) (lf 1022431474957811738) (lf 69823216672799) (lf 69823216672799)) (node (lf 57731139018789) (lf 7674701315354766327856) (lf 57731139018789) (lf 57731139018789)) (lf 3473723))) (node (node (node (lf 1106053) (lf 10604290078) (lf 1106053) (lf 1106053)) (node (lf 33538124898341) (lf 9371972904725949218860) (lf 33538124898341) (lf 33538124898341)) (node (lf 5436448837) (lf 124809468772446) (lf 5436448837) (lf 5436448837)) (node (lf 16175194287) (lf 1153043564893814872) (lf 16175194287) (lf 16175194287))) (node (node (lf 139277) (lf 139647037456438) (lf 139277) (lf 139277)) (node (lf 132503030849681) (lf 117653784674380) (lf 132503030849681) (lf 132503030849681)) (node (lf 1744981) (lf 7674728318260832927758) (lf 1744981) (lf 1744981)) (lf 17248755897)) (node (node (lf 12416393367) (lf 102266661453876) (lf 12416393367) (lf 12416393367)) (node (lf 94905178124558541550665754) (lf 1022425976460066828) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1567320846489043020) (lf 1153024869035114522) (lf 1567320846489043020) (lf 1567320846489043020)) (lf 3277077)) (node (node (lf 88253503491431971867082756) (lf 126458199326806) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 466993) (lf 1022418281623388198) (lf 466993) (lf 466993)) (node (lf 1108016365720846502) (lf 1153035865627951152) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3457357))) (node (node (node (lf 1138699) (lf 1089626) (lf 1138699) (lf 1138699)) (node (lf 130304007577741) (lf 9371981913024715604014) (lf 130304007577741) (lf 130304007577741)) (node (lf 122609573945547) (lf 1153018271025725452) (lf 122609573945547) (lf 122609573945547)) (lf 1153054011731837136)) (node (node (lf 5570207763) (lf 125353386082400) (lf 5570207763) (lf 5570207763)) (node (lf 12550824083) (lf 113256140849230) (lf 12550824083) (lf 12550824083)) (node (lf 48934106488855) (lf 8191147083631627206676) (lf 48934106488855) (lf 48934106488855)) (lf 140754468946156)) (node (node (lf 102265185853578) (lf 14362001462) (lf 102265185853578) (lf 102265185853578)) (node (lf 8389107771) (lf 1022431474152505358) (lf 8389107771) (lf 8389107771)) (node (lf 52232909873183) (lf 828752498369429540) (lf 52232909873183) (lf 52232909873183)) (lf 3277089)) (node (node (lf 56628540153895) (lf 131956697071716) (lf 56628540153895) (lf 56628540153895)) (node (lf 125908377182403) (lf 1022431476434206768) (lf 125908377182403) (lf 125908377182403)) (node (lf 811051) (lf 7969885253729721565240) (lf 811051) (lf 811051)) (lf 3391835))))) (node (node (node (node (node (lf 548875) (lf 3318163) (lf 548875) (lf 548875)) (node (lf 88859811120682653817520134) (lf 139653412798566) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1026937276696404100) (lf 140752723509296) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1941731) (lf 1153035866164822072) (lf 1941731) (lf 1941731))) (node (node (lf 9597722763) (lf 1106016) (lf 9597722763) (lf 9597722763)) (node (lf 8707709976289488486564) (lf 9371900851529957670964) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 131406606508239) (lf 1153024868095590412) (lf 131406606508239) (lf 131406606508239)) (lf 1153054011597390000)) (node (node (lf 14161191059) (lf 1135032459483644004) (lf 14161191059) (lf 14161191059)) (node (lf 31339638464533) (lf 1144027563506270286) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311441748167) (lf 7010609506107596963860) (lf 119311441748167) (lf 119311441748167)) (lf 14093884496544902529118)) (node (node (lf 4228112411) (lf 16107044918) (lf 4228112411) (lf 4228112411)) (node (lf 8389107765) (lf 1022407285298987028) (lf 8389107765) (lf 8389107765)) (node (lf 105784551419033653416149022) (lf 1153025969217847332) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3260709))) (node (node (node (lf 1335443) (lf 3457387) (lf 1335443) (lf 1335443)) (node (lf 7046766629) (lf 9371873817837565493278) (lf 7046766629) (lf 7046766629)) (node (lf 8486466157489772093574) (lf 1022431477239513148) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 7584194637) (lf 7674728344649111994430) (lf 7584194637) (lf 7584194637))) (node (node (lf 94567463469188) (lf 1035922481221517356) (lf 94567463469188) (lf 94567463469188)) (node (lf 97318524510351) (lf 1135033558256894006) (lf 97318524510351) (lf 97318524510351)) (node (lf 1712209) (lf 7010438366023221690382) (lf 1712209) (lf 1712209)) (lf 2056403)) (node (node (lf 954862087250813060) (lf 125354929586206) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 828761849185206420) (lf 8486529212276024311894) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1777753) (lf 8191048005539336503318) (lf 1777753) (lf 1777753)) (lf 17249050865)) (node (node (lf 105014032031887) (lf 14362001484) (lf 105014032031887) (lf 105014032031887)) (node (lf 4228309039) (lf 1022431474689376278) (lf 4228309039) (lf 4228309039)) (node (lf 794705) (lf 1153030367398641702) (lf 794705) (lf 794705)) (lf 3522869))) (node (node (node (lf 1171591) (lf 3391869) (lf 1171591) (lf 1171591)) (node (lf 3959775243) (lf 6862999537914772619308) (lf 3959775243) (lf 3959775243)) (node (lf 14027399365) (lf 1022431477910601798) (lf 14027399365) (lf 14027399365)) (node (lf 7584211023) (lf 1153035866970128452) (lf 7584211023) (lf 7584211023))) (node (node (lf 113811198828687) (lf 837768495797583924) (lf 113811198828687) (lf 113811198828687)) (node (lf 3288719405) (lf 1135009369001033786) (lf 3288719405) (lf 3288719405)) (node (lf 131955422724240) (lf 7010555459613533536270) (lf 131955422724240) (lf 131955422724240)) (lf 7986798647)) (node (node (lf 1253401) (lf 126455380754476) (lf 1253401) (lf 1253401)) (node (lf 3825639465) (lf 1022395190134030348) (lf 3825639465) (lf 3825639465)) (node (lf 104576584825607806998102042) (lf 7674737329858134196246) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3244301)) (node (node (lf 794641) (lf 117661971955796) (lf 794641) (lf 794641)) (node (lf 105015844126878) (lf 1022418281489170468) (lf 105015844126878) (lf 105015844126878)) (node (lf 129757741859012) (lf 7674728336952530599984) (lf 129757741859012) (lf 129757741859012)) (lf 3522881))) (node (node (node (lf 1187973) (lf 12080685108) (lf 1187973) (lf 1187973)) (node (lf 90671650296583557193433100) (lf 95663954509870) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1695823) (lf 7231790286609372577804) (lf 1695823) (lf 1695823)) (lf 17114718383)) (node (node (lf 5436219409) (lf 1135009369739460666) (lf 5436219409) (lf 5436219409)) (node (lf 1080961229026328720) (lf 125351037239372) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 5704818709) (lf 999877189581914126) (lf 5704818709) (lf 5704818709)) (lf 2056315)) (node (node (lf 1269787) (lf 12080332852) (lf 1269787) (lf 1269787)) (node (lf 103916399648939) (lf 140754333827084) (lf 103916399648939) (lf 103916399648939)) (node (lf 69825498701915) (lf 999883786651680794) (lf 69825498701915) (lf 69825498701915)) (lf 3227927)) (node (node (lf 125905692565667) (lf 15301640282) (lf 125905692565667) (lf 125905692565667)) (node (lf 13624713411) (lf 1022425978204897318) (lf 13624713411) (lf 13624713411)) (node (lf 62129454243913) (lf 140749300367408) (lf 62129454243913) (lf 62129454243913)) (lf 3244369)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424613) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 783718705347707014) (lf 9371720695450234617886) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 98530627489893313900199942) (lf 1022421581366280248) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1958115) (lf 7969849227131725791292) (lf 1958115) (lf 1958115))) (node (node (lf 10403045515) (lf 16107233392) (lf 10403045515) (lf 10403045515)) (node (lf 8707709976289488437388) (lf 9372080995515052818484) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 113813078204559) (lf 1153029266142167052) (lf 113813078204559) (lf 113813078204559)) (lf 958515)) (node (node (lf 12013756563) (lf 1135033558995271782) (lf 12013756563) (lf 12013756563)) (node (lf 93091568025198314593337364) (lf 1135023662652145748) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 122610110881943) (lf 7674701299961603538964) (lf 122610110881943) (lf 122610110881943)) (lf 115457101795695841518534718)) (node (node (lf 6375596055) (lf 113262180548666) (lf 6375596055) (lf 6375596055)) (node (lf 139100906021037) (lf 1022421578950361108) (lf 139100906021037) (lf 139100906021037)) (node (lf 140202699514015) (lf 140748495061028) (lf 140202699514015) (lf 140202699514015)) (lf 3227943))) (node (node (node (lf 106501) (lf 3441009) (lf 106501) (lf 106501)) (node (lf 11342766245) (lf 9371900839435329765406) (lf 11342766245) (lf 11342766245)) (node (lf 5436416071) (lf 140754334220348) (lf 5436416071) (lf 5436416071)) (node (lf 7315693613) (lf 8191291221909447508030) (lf 7315693613) (lf 7315693613))) (node (node (lf 43433863667727) (lf 810743599364210734) (lf 43433863667727) (lf 43433863667727)) (node (lf 131404458762415) (lf 102260621803578) (lf 131404458762415) (lf 131404458762415)) (node (lf 62127843418185) (lf 8191029986742780477454) (lf 62127843418185) (lf 62127843418185)) (lf 1728691)) (node (node (lf 84022336846697872777953286) (lf 139648580960286) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 34638441930791) (lf 1035953265466703968) (lf 34638441930791) (lf 34638441930791)) (node (lf 12691760790363645214744) (lf 7674638250666331865110) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3326211)) (node (node (lf 122606218043535) (lf 15435874380) (lf 122606218043535) (lf 122606218043535)) (node (lf 8523341871) (lf 1022408385213284378) (lf 8523341871) (lf 8523341871)) (node (lf 843875) (lf 828759095439196208) (lf 843875) (lf 843875)) (lf 3522871))) (node (node (node (lf 139271) (lf 3359103) (lf 139271) (lf 139271)) (node (lf 11611234443) (lf 9371783753541599313964) (lf 11611234443) (lf 11611234443)) (node (lf 5302231115) (lf 140754334302278) (lf 5302231115) (lf 5302231115)) (node (lf 7449927727) (lf 1153035867104346182) (lf 7449927727) (lf 7449927727))) (node (node (lf 7600842271574581174406) (lf 1144013270325116980) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 7583703081) (lf 9372026955618059157562) (lf 7583703081) (lf 7583703081)) (node (lf 6107619411) (lf 7010591488410552565774) (lf 6107619411) (lf 6107619411)) (lf 2023639)) (node (node (lf 5972893719) (lf 11677564974) (lf 5972893719) (lf 5972893719)) (node (lf 101716906541208) (lf 1022407284762116108) (lf 101716906541208) (lf 101716906541208)) (node (lf 6107603021) (lf 1153043560464629782) (lf 6107603021) (lf 6107603021)) (lf 3162383)) (node (node (lf 12013838499) (lf 126458065109076) (lf 12013838499) (lf 12013838499)) (node (lf 139650795946142) (lf 1022425978070679588) (lf 139650795946142) (lf 139650795946142)) (node (lf 57731273252903) (lf 7674737344151785357360) (lf 57731273252903) (lf 57731273252903)) (lf 3227973))) (node (node (node (lf 1253521) (lf 12483338298) (lf 1253521) (lf 1253521)) (node (lf 90673421238059478307602444) (lf 1080959575597350958) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 61029271347279) (lf 8191093036038052151308) (lf 61029271347279) (lf 61029271347279)) (lf 62129454063665)) (node (node (lf 11879456909) (lf 1026933973664432206) (lf 11879456909) (lf 11879456909)) (node (lf 3691421747) (lf 139646433230924) (lf 3691421747) (lf 3691421747)) (node (lf 118761551708356) (lf 7674539170375017906196) (lf 118761551708356) (lf 118761551708356)) (lf 1007675)) (node (node (lf 10404369013426501148690) (lf 131953475846196) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 9224227824150620029082) (lf 1022407284896333838) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332690001951) (lf 6789194542823244169252) (lf 53332690001951) (lf 53332690001951)) (lf 3162395)) (node (node (lf 6641602578041397330052) (lf 17046683738) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8338874188302428700867) (lf 140752723427366) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13282160193960214593576) (lf 1153024871048380472) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3490135)))) (node (node (node (node (lf 1597573) (lf 3457383) (lf 1597573) (lf 1597573)) (node (lf 1035923583015338118) (lf 954849988058726430) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 127008023060679) (lf 1022435875017654328) (lf 127008023060679) (lf 127008023060679)) (node (lf 1859787) (lf 1153030368875036732) (lf 1859787) (lf 1859787))) (node (node (lf 13624369291) (lf 86870344515614) (lf 13624369291) (lf 13624369291)) (node (lf 26941189316623) (lf 116554273030198) (lf 26941189316623) (lf 26941189316623)) (node (lf 131405532684431) (lf 140746884448268) (lf 131405532684431) (lf 131405532684431)) (lf 811059)) (node (node (lf 10182836929063844724740) (lf 98966650126366) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 103915996995749) (lf 9371972926716181774420) (lf 103915996995749) (lf 103915996995749)) (node (lf 118211661586583) (lf 936830093333495828) (lf 118211661586583) (lf 118211661586583)) (lf 9445881521099734106334)) (node (node (lf 17044242358287) (lf 12483035194) (lf 17044242358287) (lf 17044242358287)) (node (lf 138551150198964) (lf 124804502716436) (lf 138551150198964) (lf 138551150198964)) (node (lf 139652943691934) (lf 6936804525309719674918) (lf 139652943691934) (lf 139652943691934)) (lf 3457325))) (node (node (node (lf 1155205) (lf 3391859) (lf 1155205) (lf 1155205)) (node (lf 12416524453) (lf 1144001175227154462) (lf 12416524453) (lf 12416524453)) (node (lf 5973286981) (lf 124807321288766) (lf 5973286981) (lf 5973286981)) (node (lf 16980517101) (lf 1153040264614051902) (lf 16980517101) (lf 16980517101))) (node (node (lf 81605370723245044590043142) (lf 963865986695086126) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 131404458745999) (lf 8855364999165921312826) (lf 131404458745999) (lf 131404458745999)) (node (lf 101553310987325458780586000) (lf 7231817309306648477710) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 8389566517)) (node (node (lf 118207768879251) (lf 102266124582956) (lf 118207768879251) (lf 118207768879251)) (node (lf 65424633159703) (lf 1144046255204073568) (lf 65424633159703) (lf 65424633159703)) (node (lf 14564384981) (lf 7674674279463350894614) (lf 14564384981) (lf 14564384981)) (lf 3178761)) (node (node (lf 999886538786652302) (lf 116562057658446) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 69823216705583) (lf 1022421579353014298) (lf 69823216705583) (lf 69823216705583)) (node (lf 1859747) (lf 1153024870511509552) (lf 1859747) (lf 1859747)) (lf 3359035))) (node (node (node (lf 598041) (lf 3473791) (lf 598041) (lf 598041)) (node (lf 12550758563) (lf 1080958476085837868) (lf 12550758563) (lf 12550758563)) (node (lf 13893197963) (lf 140752723771472) (lf 13893197963) (lf 13893197963)) (node (lf 16175194343) (lf 999913473465630800) (lf 16175194343) (lf 16175194343))) (node (node (lf 139279) (lf 125353251864630) (lf 139279) (lf 139279)) (node (lf 97318524526737) (lf 116554675683404) (lf 97318524526737) (lf 97318524526737)) (node (lf 14430134467) (lf 7674701296663068655630) (lf 14430134467) (lf 14430134467)) (lf 17249001689)) (node (node (lf 466969) (lf 131953073193006) (lf 466969) (lf 466969)) (node (lf 34638576050203) (lf 1022420478901846028) (lf 34638576050203) (lf 34638576050203)) (node (lf 8389402709) (lf 8191147086930162090010) (lf 8389402709) (lf 8389402709)) (lf 3178773)) (node (node (lf 8338730055520019054755) (lf 14362034262) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4094107697) (lf 140752723410980) (lf 4094107697) (lf 4094107697)) (node (lf 131407143297191) (lf 7969930285327948841008) (lf 131407143297191) (lf 131407143297191)) (lf 3260743))) (node (node (node (lf 1646745) (lf 13825515598) (lf 1646745) (lf 1646745)) (node (lf 97318390243469) (lf 1144009971320225838) (lf 97318390243469) (lf 97318390243469)) (node (lf 100949364644900102929465414) (lf 7674638245168773726220) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 13577312605488242360368)) (node (node (lf 1204243) (lf 117656804606038) (lf 1204243) (lf 1204243)) (node (lf 12148170915) (lf 963883576398102606) (lf 12148170915) (lf 12148170915)) (node (lf 1761367) (lf 6789194534027151147028) (lf 1761367) (lf 1761367)) (lf 2072701)) (node (node (lf 837756402512576650) (lf 622646) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1548349) (lf 1022420479036063758) (lf 1548349) (lf 1548349)) (node (lf 69825364451415) (lf 1153018272636338212) (lf 69825364451415) (lf 69825364451415)) (lf 3178785)) (node (node (lf 8412526040113757855876) (lf 16912449632) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 97926681079912863791333380) (lf 1022421580829409328) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 909387) (lf 1153025970560024632) (lf 909387) (lf 909387)) (lf 3277145)))) (node (node (node (node (lf 1597575) (lf 3260777) (lf 1597575) (lf 1597575)) (node (lf 3825541159) (lf 1080950779504328734) (lf 3825541159) (lf 3825541159)) (node (lf 127008023109831) (lf 140754334187576) (lf 127008023109831) (lf 127008023109831)) (node (lf 9224444023323630321834) (lf 8191327249606954909756) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 9887797105876965343236) (lf 810742499852582956) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 91277957943850287122169894) (lf 125351037239350) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8781587041621250719886) (lf 8191020979543525720078) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 2023651)) (node (node (lf 810731505810817156) (lf 113260301500446) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 101716973625493) (lf 117654187360342) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798002144061571270) (lf 6493947550754970746902) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 9408965512754617893054)) (node (node (lf 52228882882575) (lf 138550948364346) (lf 52228882882575) (lf 52228882882575)) (node (lf 4228341815) (lf 1022418280549646358) (lf 4228341815) (lf 4228341815)) (node (lf 53332690018385) (lf 1153024869840420902) (lf 53332690018385) (lf 53332690018385)) (lf 3522863))) (node (node (node (lf 122887) (lf 3449251) (lf 122887) (lf 122887)) (node (lf 3154485291) (lf 783720898263105580) (lf 3154485291) (lf 3154485291)) (node (lf 7047159881) (lf 1022439174357893188) (lf 7047159881) (lf 7047159881)) (node (lf 16980484269) (lf 8191246189211708604484) (lf 16980484269) (lf 16980484269))) (node (node (lf 113811198713999) (lf 1035923580733145134) (lf 113811198713999) (lf 113811198713999)) (node (lf 8781505959783715651726) (lf 102261024571450) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 131955422773448) (lf 8191093037137563779086) (lf 131955422773448) (lf 131955422773448)) (lf 8523800679)) (node (node (lf 7895918115861830975622) (lf 117659287601196) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1515577) (lf 9372081021903331885156) (lf 1515577) (lf 1515577)) (node (lf 14564368537) (lf 1153024868766679062) (lf 14564368537) (lf 14564368537)) (lf 3293449)) (node (node (lf 253977) (lf 126457662455886) (lf 253977) (lf 253977)) (node (lf 105015911243935) (lf 1022435873004388378) (lf 105015911243935) (lf 105015911243935)) (node (lf 64328208785445) (lf 8191210149419573297200) (lf 64328208785445) (lf 64328208785445)) (lf 3522875))) (node (node (node (lf 1187975) (lf 10604306462) (lf 1187975) (lf 1187975)) (node (lf 33538393350181) (lf 9371981911925203976236) (lf 33538393350181) (lf 33538393350181)) (node (lf 44535388872717) (lf 17181728872) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114718439) (lf 140752387375198) (lf 17114718439) (lf 17114718439))) (node (node (lf 3288473613) (lf 1026922978548154426) (lf 3288473613) (lf 3288473613)) (node (lf 132503030833321) (lf 6443188300) (lf 132503030833321) (lf 132503030833321)) (node (lf 5704933397) (lf 8191237152325639897102) (lf 5704933397) (lf 5704933397)) (lf 17181884632)) (node (node (lf 14563877015) (lf 12080218164) (lf 14563877015) (lf 14563877015)) (node (lf 94905178124558541550600218) (lf 1022431474018287628) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1567320846488993868) (lf 7674701303260138422298) (lf 1567320846488993868) (lf 1567320846488993868)) (lf 3293461)) (node (node (lf 88255274378863047984037892) (lf 131955757547606) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1441185969646010416) (lf 1022420480646676518) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 1071983720075411622) (lf 8191327243009885143088) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3408207))) (node (node (node (lf 1006739467) (lf 1106010) (lf 1006739467) (lf 1006739467)) (node (lf 103915460010125) (lf 9372026949020989390894) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912858300559) (lf 7231952416195958210572) (lf 114912858300559) (lf 114912858300559)) (lf 1153054011731837104)) (node (node (lf 1812127763) (lf 126452763508832) (lf 1812127763) (lf 1812127763)) (node (lf 837768498751226002) (lf 1080977167783510094) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 52232641372183) (lf 1153018271562596372) (lf 52232641372183) (lf 52232641372183)) (lf 1153060609606910140)) (node (node (lf 102264984453258) (lf 737334) (lf 102264984453258) (lf 102264984453258)) (node (lf 33539064504365) (lf 1022435872199081998) (lf 33539064504365) (lf 33539064504365)) (node (lf 69825364451359) (lf 7010609514903689986084) (lf 69825364451359) (lf 69825364451359)) (lf 3326241)) (node (node (lf 30239724199971) (lf 138553766936676) (lf 30239724199971) (lf 30239724199971)) (node (lf 954873085387358340) (lf 1022435874480783408) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1007659) (lf 8191246182614638837816) (lf 1007659) (lf 1007659)) (lf 3539291))))))
set_option maxRecDepth 524288 in
private def p27630 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xdc01d82d904920a22589c2c71625313e1778341067131163ce87bc985b3a1434d479990a21e62612c21b17d9296e52d805a983f0a9c156837497e3016c52d80a097c3196438c4bd98cae17725b3c58d1e2d2cae26187c2964b16b401d803d1ada174c2de8da4962708fc14f4b0f90662042580c6f30dea0ab41e64afb8c96174239dc83d0e76016a3bfc7eb03921f043bf44b989723d2c02d4af780b63d3c0ee4af582ba01ea108c2a904212bbe285851103792bb645185308fe31fc43b1c8410ec520de42488370d351d6602d873910861d6408c478383921e0c3b34acb95960464571c7f315b3210c3ac4ad78aa62bba565c4370a65296e34e8738949b1534487c5530aa22b5a483c0f9026123f647e85630aca159c57d48fd91fa2c1c2ba8b2491fb15dc2bd8af691cf2bf42c08b1e8ad72c8c2b58b0091cb15b42b88af48e8b1d144728aed0a9e2c4a472c5490a962b623a2cb2b15c61554587417182e21d12470c33b10aa1eae41f87aa919b1aec41cc83f10721a6a463c7530feb20f43fa48a98eee1d3e420874e91471fd43c1c83d0ef51b9e79a87bc8d3b210c3a245c78b8e241c352869d0c2219fc33e86e111fa08e407986e7114601ec752804d0bba1e0c48746e78dce228e01d803d18c22f642de8c448dcf03cc34e86e104720b1447e807b1d4a1844352869d0bba0134359862b0dc20cfc37986e70dea1e0c472891306fa0e941ef8f070df11e0e6308bf10b9e313a2e3c9070d4a1a74308878311fa238433f867d0b8e1b842e4823901e600f403d8ea511521bd46178389070e0df445181ed118d22a630886a50d3a177402686f5121e239c526837b06f222a40f688cc949b30b45f085cf184923864838611183e238411c867e920f1a74308867d120b112c36f48e18f06238461783db1815238647e87830dea2414617838906fa293447088df16cd241647e87830dea2b2c482890700f60b8452d837b185d307e3c18c2f07b2307a47ec69d0dbe059437047838d3a1e0c37048fb91f623f403d4f4f9d161ce27a6c5330e7b016c39e87f69e971cec41e87e696cf0b8403d47838d3a1844336867f0cfa1b7c11c80f3089605946308f4b04b609e413a8b6717b200bc1138f4d0bde206c421878303c60c041a74f4d886610e46278c45009a00f403d4f4b8dea0e627a4c04705853d1e3a98785907a1e127a2c909121a01ea7a1c0ed00f5399673283de82fb059403d417b82fa00840bd47ff86be1ffc2a34f418446077279fc3ed07ca13ba77ac6f30cce3bd23ffc7bf0f921ffa79ec6f30da2197c38c4f3b8dde0ed47824245848209140ee47ed907e1fb279cc165047203cc03d4f378f921efa79ac833102d3b1e37783b51d8d3cce16382a09e63107c2ed4f2f909e1edc796c6eb0e121a541ad4f2b89862112794c6ef073e3b1a793c0f3098e3c9603c82ea9e4718a476b4ec98b5e3b22790c6bf0c961c1a78fc0eb01953c762f286728edf21043b74f1b8e7a016a3dac8070f693c6626785028e6b1cd43ca48278c8a1c1a301c8270c053c5e32c87169e2b1b4c38b47318e62211a789c4ab0ce93c463598f0f8e6a211437c4f0d818e128277fceff0fd93c2e35784f08ff721443fd470d8dd61c32784c6510e1939ce37a8e729e0f211c42487c49e0b1b0c3854f0389a6135401642e78dea0f0c38f42e585ce01c41724f018ca61bac36183bb0e113bfe41f88549dfb115c22a802c9df71e7c77cc6eb0d7e192c38445d58b5e175277bc5b30cc2107c36a85e29deb0f0438c4ef38b6616dc10848238e6a208c30148258c060a7c41288490f353bc6301884510a2208a777c5b11d121722776c8490ff93bae01481789dd30b343394ee7902a2152772c5b50b6e00b2771c6c10b021c1a3eec8330fb93b860b9817500593b7e423884910593b76731882a9d9718a476586730f3221444154edb8c8a3b6637587089daf0b3433a4ed58b6218ec2e44ed383a6085a768c0c704a60efc15f4ecf84a60afa3cfcec3109d1cce399879e87af0f5c19c4815907e2052766c243053d3b2e11f82c9053d39a673486029d9310342ea4ec785e60d6a383c6eb0e0d3b1612182cb053d3b0e42888448f3b20cc3ce4ec1841e198c1094ebf80b61ecc39ec8290e793af61f284229d7700ec11781cd03e5028e01b827901453ae63ac817190861de20b7c171000a05ba75bc107020a1ac275ac2f506d93ace35186af0a3d3ac6282850d0d613abe01c816100f5175e2d985d70c3d3ab60e681f09d5716c42da84009d5308c411782869d4f1bd4126861e9d33092474c4ea5809608cc03d4ea38206047a750c3c70cce0f2a74fc10302c2047a74ec07300e2017c109802b08493a6e221848109893a6633182bc9d2f09e41754e9584fe3a32749c329069d3a4618d834e9d1f040c18f811e9d1b00dc0514e8b90861e0a744c22f0096073410947d390821f4a743c6eb0d860ef43874e85907220fc3dd4e8382020492740c06f0a8139fe33484a49cfb1b3c29c851e898721443db44bf897e01cc2614e7b8dd60edc32982430e1a39b41af4e7985ea0ca273bc1b9055a06da73ac5b10b8d39ce1b8860d0e0539c63b3883d0ea51f1e39987c69cdf112436f4e6d90a61ee642487b89cd70bc41ad4e6990922092733c2c70ca60ebc1ef87091ccb1f0c731c851109d3986037807505d5) (q (ReplayFast.packedGroup 6 0x3af245ac6691da122ce3288ee291631bd475a48af845e3ab2453c0391d3d229601c8ea29143022474a420f8096083a109c04b0425085e0258216884b01342124429809a10a2211c04d084510860268420884f0134213471b8de61c6a38cc6f30e311c76379871c8e2f1bcc38b471f8de61c7a10ac04b042907c601d81f086eb1bd41ba47018de21c02053c037014d029601b80a483af16dc0eb43ef8b6a0fba092c0390249048601c8120823f00e408f40cd808e0332068c04701a1178e2d985e2913f00e4741413f809204fa0a0c049028105160248144828701240a140cf808e033a064c0470191032e02380ca815300dc05441238072048a09ec0490279049e01c81268b9316c42e445cb8b62172a2f0c5b30bc1177e2d985de8bbb16cc2ee45db8b66176a0f7c03b03dd07de01d81f683e700ec0f941f5807607d2200c03d08010ffe01e83fe880b00f42024403807a100a203c03d080d0db637a836c86df1bd41b743718dea0dc21b9c6f506e51c0e37887028dff1bc437f46fd8de21bf2428c04710a1007601d801c9137012c7794263807a3aaa12fc26304be31c244cc0c90122024e049861e912f10942da83ed0d61224e358811310ed224630c825904ae1ac4445c4d709b200b2444ce1d0b52388243bc61910ed21ee0aa8035159521de30b80991dc921ae6f783dd1b6d2146076847f10a1219e12480ed01e2218e15e8e8905110fae1f5842290bb1a7c36f48518126032a427c04700960af2423c6cf0cb621162d98f30902f0f7470647b799b20a5c6d147358d9e1b8a384c6df0dc205941a7401d80c600740f946f98032006c0bc46e7925a070c4fb46c78dd238ea151c7350f6d01ae359862b00cf1ba437c405d8b662f6200bc6cb17c1005600a8c610cba2244374803d1cea171c00b881700ba019c46f88a504820e9446b86c31d8e1efc3e4885b1df21c2448086510b661b342ee8f2f11de19f42ed82a308f6175a033c89100ba005400b862b0d66019c42783ab074a2352033cc61102e1ba437c884510a21edc01e8e75073a3bec03385b30d9a1b9a033c8170d8e229c6b688e280bb224400a8c61002e00f473a806900ce01ac03685c700ba1b2c5f083c5108e226c0e188fa908f00544488c61002e171c02e86cb17c20f1440b86e90c561acc44186f9108a21443db884710c635b40e18898908f070c44b481787120df4450405d8dd200f473a88e9121222ac46d837d0c561acc7838d6c802f017400a8891007a39d412980171022224c40b88471112213c1d5886a909f00ec01e8e291b0d211e01d82f500720c9c19f803d1cea0e7444486e90c561acc37c8efb108e21243e283df058a3cbc44548179122005402e88111126094c00b803d1cea232431586b3102e1b3446588b71189205e034806b069e1b82408c6cb1de91e5e419879680bb0054034830100d60d3c448838718c20e6c02e46e78cba17741548f2e80bb00e401d8d811a1a0c1c6f740159122005402e806b1de616cc5f786e710d6080443b4017806e00ec1bb838910ce0a3444f4015912200f473a85c71022005c40b870500ba00540358f4b041e0f245ec8da3109e22f445988bf0c561acc1be8efa909f213c1be88e304022352427c6530dd21b1c36182010e122404427862b1e21205e00b803d1cea017400a806b041e2f6440b83ab075e22c240bc05d00d600541078817117a22fc457862b0d66219c1bb8efa902f1ba401c803b102e232c46c82f510ce1b0c193837707160cfc73388a6902f194c35f8ef910ae20cc40b887b10ce0ddc42e487b919223141008b2490cf00e401d8e7890bb3be442b8833102e1afc32986c704022c9444446c791ae1acc42e401790ce01740358015041e2f6401e8e750d8e1b2c78b8be1078e2d9c2c780170dcf22e42a688ba802f01740368017084a01ac00a820f10d61b9c43bc8f90a9a23fa373c2011b4e21ec20688768d8f01740358015041e00ec01e88db1182242448883c911d20e9c2d6864f0d8e08046d08d6b06fa090c2de8f290dce174a433c8930cb201ac03380390076219c17a832907160b8c33f4811912200f473a805d002a01ac1078bd9102201a4180806b069e01740358015041e1adc1c388b5117a22c445f862b116f0eac77d48b5870e1adc1d7885d068235446ce485d91ae23643158efa902301740358015041e2f640348301069e22442e3885d116a236c1e488c112220e9c40848b58d963c5c5f083c716ce163c02e806d002e1094034830100d60d3c00a820f1b2e22c445f88b7116a0d042068e009b2f0e1c034830100d60d3c1cb886b0682365c6a8c201111533061218f2890cb090c735485d80ba01ac00a820f17b201a4180834f007a39d403385c710ba0b8c43286590cfd2196761890890bb01740358015041e019c01b80110076093414688930d962f841e1836501922194435888b068208046a8885d19812f663668bd89e9f09c430f4f2f8cae19fa761c06700d60b8c01d88c111560b1c0ed8d769c771be47618f2e9c5338ec2de8e288fc720cc3f14f4b875e0e944594f0f8aee1c1a783cf0f0f6d213642687c707bd21760c2885c9df71ba477d86f8959713945654e858a0e1ac23d2c1db0f49369617f86b0902308041a08d988f4b18bc2d686bb070a0bbc1a085c3061a204441987a49adb09041bd8f2898c3) (ReplayFast.packedGroup 6 0x127425142d38e721e841694ff7875e2a4e1d083a715253fd62d48e5c9fe716743368899097e169c72c4ff187ea1f443a64fef81e6131a7f6c12f0012080a7f5c37902d53fa635084f09fcf199c1e2871c9fcb1f443b04e5f8cde397a7f1c07900e213127f0c5e507ed3f7e2ce8de49fbb3adc0904fdb88661cea7ecc0f3098a01e41744fd78c4a1adc1c380669fab18fc3814fd3844a00cc020814d1e353f460aa80f909fa04ca7e7c6cd0d613f3627486b0821f043c044836902fd3f2e08786b09f9303e408c4fc7845e083a3afc4ed0241016602b805500b207743c4875f0e963f1608b800501393f0e28881409f8313dc2a04fbf820604827dec0fb02313eee04480a49f730ccc0e582069f6f01fc059809f1f6b1a743a84fb3822e3dbc09840b580fe02d27d8c0ff02da04c43b387729f5f020404e8fad82da1dbc3a14f2d810e03a406544c39cc6130c7964fab8f8a1f0c3dc8e631e593ea63778fa70c061ef442b8f2c9f4f1a4434b8fa59db23e8e736835a9f4308d40f94f9f846e07c27cec2ef06820c327cdc55313553e660c5814b1f2203fc3a98767026112e621d85a901ca12e27cbc3c9018e0f2a7cace1f0b463862616cc2d10751a5634a835a9f2703fc0974f91810a02ca7c7c2b5079d3e3621d8c5497d731245f585cf18b13e2e2718118960303ac1568b0110853e263c487388f9b1ce43e685ee8f831f043b64ee791161482418c6bf1df23b9c4184f878d461abc2904f85822600b27c1c2430541219622088649f03072c0ee4f7f84ee07c27bec379070a24da7bdc2ad01d60b8a523c38906fa0e1c5234f7985ea3a8e1b98ea306dd3dde0b181269eeb09341b84f7385fa0dca7b8c2c505793dbe56c87649edb03a40544f6b871a0bd437f860d06e53d8e1d48f629ed3089c78d4f678e921d721aec2f106f20d727b2c377133a3d941ae839105e225ba7b2c99d1d6a25227b1c12d0d923d727b0c63f071e1bfa7afc109027d3d761a082ef06753c1e1d6823f1e0d2ade55b84a915653d6e31f86fe9eb301bc09048458cc21b544224f5783b61aec2e143bd877a207a7aac6530e193d4e124828a9ea3092415f4f4b8492187a7a0c2f5112222c2798c3690d613bfe77f8f189e3f22441b94f1782b604f278ac1ed0b913c46100829e9e1309641b84f07815e19541504f058e761d4a77dc2f306b93bce0af81428f4f1e9c34d4ee389a213c2769c06f098d3b4617a83249d970d940bd4e958b0a3a52761c2810c3d3b0656c87369d7b0e343814eb586f609041af4ead8cd2187a755c2f50d613a8e12983ce9d3f09344584e9784b23c0a74ac3b111913a3e1f483fe9d071b4432f87169cd718c41c480669ccf3bfc2814e3b80460bfa714c4090bb51e7e3cf80669c1b198c2ed4e01839e07ba6d3c3e50841368e36886df1b43197c36884450bb5365e26884ee9b0f0d841e54d6b880213ba6a8c161069d336618a811e98e30fd43e8805a98c3111436f4c1f84a60b0a5f8c63b1ce92f8604780c897b30e341e34b6782122c960ae813c95f708e41a74acb8e721e441014251857e0b0412882129223058408f490784a60db2068c08f01a123fe75b811e902f205c6f248fb8ee20fd2462c08f118923e604780ca91df199c474c6cb0e2d238e33388bc91bf03b406748db8cca22f246cc63b0df907de11a81f691af042409e48d58c7e0b9244cc6cb10cf199438b47e18fc21fb4280461381d6033a24ec613093921961f28424909300bc5f847ff8dde1ffa421c0471131210616b8866907f0b24765483d8dea307a41dc6ef10c920ce0208906906316bc57d421180960842122c033048920a60198f40904305741a7481f8dd63c1240ec1611d1d203e11b8e90901b03bc74b435f8dde0d7a2e0c5ad0b81045e01881168ba316bc2e841df8066077a0f0c03303c1077601981dc87ef00d41fb43f5806a0fd21fcc03507f10276017809c813f00bc04f40a1805e0282099c041026504c60208130826b010409a412f808204ba058c03f016102d601f80b4816700fc05940b7807e02da102c0430409081e02182068407010c101411b8062046a1fdc03507f5078e01981e28413010c104411980620462208c0450821104e0228412881f01142074415808a1052385c6eb0e15174e2d785d290172124406472d90521cb23c3c8290f0d1d264148748901320a440f475590521d523f4c8290fd11f5e41487d68e5720f439547cf907a20723e4c83d0f9d1e3e41e878e8ecf20f43b3475b907a1d6a3d7c7c90f5d1e9e3e487a68fdf202c3f746039066180a403c83310611e8e41f87a2900b20fc40747c18f822022400c7c110091f463e087d08ff31f043fc47eb8f821faa3edc7c10fb51f3640388208f43201c3d04791900e1e423c4c8070f111e2e42188008ee3210c3e6474190861dc239fc8410f151a6e41d869a80b71d0402d47398e7e016a39bc73900b51cbe39b805a801f1cbc007472d8e5a003a395c72b001d1efe3df87c910b61c3a465c57f077205a41ae86990dd60d7c30086950bf21c3c3fec85310921ff42a348c98dd63c221adc6ef06b50d76377835c8e1f1bac38745478dda151a2e1c5ad0b8517162d685c487d701341f540178de6005a462c0471e3d171e37885c6917f1bcc78b48bd8de63c5245dc04b1da522e60258ec0814703bc05148b7809a))) (q (q (ReplayFast.packedGroup 6 0x125e24784970c3d438615382b10c3d3f9607d84e71fc9437e0d28f5ea1bb13f4098426f81f60c1c08b426784ce17cc13748a38392228c29650db8066053c020843f1ed143660a580ff03061e0c0974ae382322b8c2964e8180e63a020f0c21b0396078286bc4d10a6e13ca86acf6f0231024604882a701993ae60e48eb90231434e22084951b4d434601a84371e35433e04280b081fb18fc07e8702a19b0a1c14680ef0149432e27e8baaa1930f541e88bf4a18f0374050507da18624a683e81c3125143160478ee4a18741bc4f84f9981ae3e62418c9f913e227cc8378830a15b42b45e38c0d06122e2a5bec0d716f943061828153022d42fe0a490bd81f204ba854c5bd17913e268548c41086a3152612cf89184a2f5285dc3091f0142e60ac8151172942de01d8037051942d606e90b381020272858d0b1181a0f6c5f950b187b20f745fa4fa18b6216dc7d050af82b6040409050ada15a2e341818b86a15b0c141838bc89f13089c1108bc283c73e240f150ab806a00cc5e650a9887a10e461d4af783962bda853c0dd01ca2d7a852c73b0e6e1d1c7e2cad91f89428e01880351721428607582ad05d1427e00c805f0149427618f9066a137021c0664f218cde3c825edcbdb180608745f64bdb845608845ed4f65888a3d9284cc7690261425e07d887aa12b052c0a88ba920a62e523f8c1310fe214b2849c1030249424634f86e0a0a7056c829508f81ba02040c1809d02e305c40e450678b6216dc8334b8597662eb41838b84a11b1214211508b87ba3002844c14b02612e9602280411749421e1ee8bf8a10b0f745c45083814a008408f508182ba41fe34f86ab0b6616d429185210902108a83ec1c3125541ee2d985b7042541de2d385a518a141d662184e518b5417e2448f2c9ecb16cc2da850b08493c8614b82d292df1ee41ad47d1888e100233bc2df0cfd03f631f86fd0e4e03f2185c03920bd03f618580fc8b83058409345458b6216cc83e89d0861718fc1c886fd0e421704185907a87f7016c3e883fa86171bac31f86fd071e0e441bb85ab0b6216cc0e181c70b4a16742d381c50616280c4ce896f13fa1afc79083a505e21aec42a885310721ee47b2854513d50c2e35586190b62191433b9075125241dc1d282f10e1a41fc42a8853058a0f7411582cb0f461ee41ae835b048e420427784f118a2404408a828903b20c2a840c4dd0b6616d436e853d0a6e109460c8c0f182606c40d9804508662e7c5ba80b101fe1d4c3ad873b023200cc18550778b6216cc83b507f8c8a1c3442b8853100e1ee433a85f30c462664178835a8cef191462c86dd18360f4c1ee870d1dba19da83dc5a50b4e41e483d8c5918aa1b742258fef20e541ee2d885b320f6152483ec9cf0bca273283dc5b10b6627a42f289e6925316c42d989290bca249a83cc9d10a9227aa83bc99b0bca266283ac5b10b6625bc4b685e512d517062d885b3140e25cc5008a090c861aec2f285c113aa41862a489ee8b83188c35585a70ce220bc40285c107e213bc36e853d20e63fbc62a5011888e0c3e07884c681fb0e3c1c8906120ca1c9c07e85b10b660c3c83982c513e627c44cb89f50d7e192c1d2862320223b62839cc1b07ba300a838cbc70b7a3042837c9f30bca27d207ec377067e1b741878c59132e0e9407e430fa0de0c3c4fa506f8b6227c2187c5b30bca27ca07ec6eb0b5616c42d989f313e225a44fa86bf1df20bc435d862310ae215458787a31072170418780fd10f541b60b2807b047208dc144506b81e21302834c69f18c1419e11b81f291cf1c1447e88e6a0cb18fc37e5063983a0f7460350618c7e407c4fc505f82060224772505d8e4622fa82dc0f309891cf639e852ca0b3074c17f50579d76412c82ac63d1ce93f0e0af8fc2a0a7040408f451d8a2e147435850518ef22b6408b504f8466084a826c10102b605022ecc5d90dbd412e0e681eea09303bc746504784621782822c2fb04ae0db2821c6cb05cd41063618ed8917b1c8c45e503f8c6e40f639386fca077009c0f950398cae19f24a9c7550ee925464a88952a06f0e3437f503589a21ac200bc725002d1a1e3cf87068d0b1a1c3028684a06719942c782e6a04b39ac76f8ee892a340944a8503182ba050a787c6c11e1d40be2278476a05b3cdc42d8ed8a0571c8c37f502987563b62813c5e50c863ba2812c54912a9408e76c85f906b509a616682689f3b1b542ed4ee98c523ba21acc5fd06b220da45ec65911791e9e7ce82ef0f4d39be7378406a03b40744aa46a18d421b7a810c645074a3ea2459c40d1166160442b87e308ed407e39086fc96572cac1ef501d929e152c4a9501b8c8a189c2588670a0330e9480bc24106b540561d5894c9d2f1abc8018e9706e540468088856a0270bd473c832302c20482405c80b105940464038672a01f1adc1c08066a01b3b743834f158c7a3c527a0c6f51e813b9e25f84c701da129209bc027004204dc773500b853a080a804c141200f043408586b0a00b021c07480a48eff03943bf84b6a0070bec12b83729fcb10b41f181191fca0fd2800c5cf04093ffe31e85c88f27173c10284150fb61e4a7fec7630e7e04bc1018181052203227fdc0dd005e010407c87589ff32b6408c4a85804e008c0bf47a1863e048a39cc7db0ed9128e08a830709ca13cc1938a84893b) (ReplayFast.packedGroup 6 0x3c4e3238f12a3b3022c05250cda19a0224146480b901619ca8ebc0ef0151455e8ab8372a3ab192433951d38d9a1772775c0251dd50f9e1f383fea3a30efc8d951c792e60e144a54a7f80b61fac25b4a6194fe471c53051cf81e2453a8e6c8af05760b0c8e1c235238537f631185e5204e202c7ab4a7f859a0b1c53f4d399c1234e427f8dfc9e4b01cc79251cb8092011c0de51c981e60baa8e3c2cb14894716314826ca38703ac1754f0d8cd23c328e0c3ab208146fe12983bf06e946f61d8857f0e1946ee04480a690473ba4411882aa3730bd48dc81031cf23e7c19251b985ea404c0f88075046e048419247ad86720a7c3ce87aca36f057409f51b58cc617728d9c253116146c605e849ca35f040409f51ada062050c0ad8324a35718ac35985c2a3530fb48d05003a206400a8bdc3790c4645ec1519016a34f19141c282cd21c546961c2893ca2fb1b2c38c517b83b6090413451418cba092416c863905763aec14347ff8afe05a4386870b0bf217dc34987fe9e3b0b2c78e51038046009c0bc479f8f3e3b6280bc2f106fe405a78fc6f51e3d44060a8917c8a5f055429750d5885a440a0a6c14d21a93f3e0b091009d7316cc7e746a182a23ae2274c4e90d411e4e21987928973056425c48918dea224244bc04d112d3b1e3618ec696570de4595511f81aa45ea160c1970581130e1bd84c2a1eb03fc88f4ffb81fe45027edc0dd1fb53f2e04290f49f4f052c7e5413780d204da78bc14b1ff522ce0808f168bff194445943598bfe0d622fac5f51f4d20fe324883ea343197c8d050418c8a41028c9c15f232509be0a9826ea1ef036c87b50f981b643e2208c439082143fe22090fea1bb053c86e50bb843642ea84ac1592129423e0a5908e8cef18e433b4fb781aa3eda800c22120010ef62b983bca34715347cd519982be466246fc48911bd45661c69158a223056c888475f82c61d7a7c0c21b1f011e860b087a0816b035405a4f7f846a3dfa419c149106508461188210903b00e440e480d8472203284dc0e92135369e2208da68b8f18242e348b7888222da457c03b115d40b633480c705853b1e1da902d1d8d468636885daa33f0de41658b2aa2db062c0c78cd285f30be48b64ae382aa2b8a595c3a11656439a8cec2d91ea522fe36588bea3370e4437f417d847205f28ccc5130281465e801837304a6083a8cac8370f520ce28c9c509028146460b08fdca31f03c4054518d8886120421348df835e237a8c5ce7503e1024e11085bd0396077a048c0eb019a0244049518981da122447cc1a911f1461e30584a0a30b19a424f4f8b81f605547c551838c721a028c0c0ef229d45fe30a861d094945f62738eb8a2f7118c7db51758a8645d28bcc185219d007e00f83fea2ef007c20051758b3a27928b9c1631fb9025e04b80950c3d45c604b8458a2df03c4052516d85ee00b27e3c1cd1f8d45ae244916981da130245fc725117d3aae37a8eaaa2cf199c1e28718a2cb0bdc17c8efca2c743848b0c0eb10851d862218422858343c407f876085730b0430a82b8a2bf1924150515d8b5e190c411515b8c761c0a8acc8b122af1834381515590b61c3277dc8530f723bea0f3c1e703ad454e77283e50d620bec01651518b6a16c4201514f81123a32487c90f0a9215344e9514d876a26028a5c16d0ede1d5a85ec0f92179243e48789f6a22710d41f1846b22253f260a48fc8a1ab0d2486a812ea293108487e8424a28f01fc06a809e82e303740408171013d4516222807aa28716a40e450f7810a43da8a0c081005e03940a5818300821cbc78d87370ede1df434e816d0392152c04f513f8db63ada82fc1af20bd44f678d87f70a6114be2978118a2771d9456c8f8aa2731b342ed513789c61d6289acf1b0efa0722899c66d097d44c622584c0a25f169c0e44fcb83060722147c4dd1f810a16142860d051d04460888fcaa25b1ce420947619ce204ba297c7610ff214ba895c6cd0425414682881c8a25307bc82a81f2a24f0f9422083fea24b11242a051238102027a2c4c6d30b1243a2890c5431469447e0a581830f0604c286ac7b50ed542f60a490d521794476119834ea23701fc88cc0d5016518d631a867ea22f1114210511582120502889c4ff081d444608081ad027d3f6e34e87711fb5443e08081408e3b199438e4fdb88c60fd4003809e839f01147ed40138026006c03d4019839e0bfa008c011003201ea189c3130d613d7e0d28f5e9f8b1a747e24ff1801600142318ff1013d4436231809ea21701bc0388311069d44261f38400a20f112c240850b0841441636786cd0849440e02283e318e1440609183150d6143fe1f28865084243f633085dc9f7b05447de408d863a229a045c08b011a187a7afc50f1ebd43ee225815f0a1e150287cc471032602ca825c29d016108be117904aa1ef11b405950f5832e0a5c05850f380e201e4746802507fd43c60cb8f908eb300c43ac49ff8062055421d875892d726644b5838113fd10461f185cf08212f860d38be0a1df09ec172475f82061d7a7afc15f1ebd11fe23f848b0c3d43b622584c6a1d710b41f1840f07ea1dc43ea50e98cca1c7a873c379074220ea872c3c5041d130e1d282410985236e2c488daa1c71b0c1d583411cca3b62526c3911fa90fa61f484048e8b1d1452690e30ab626a2871ca4d1391)) (q (ReplayFast.packedGroup 6 0x4b0660783dd17ed4afe22584c4a57b070c4974f4388963d0a95dc54913f136366ee8d8d04c232528c3c605230d4ae62d385a51ca94ade29b86dea28b0c741a745ff889e17fa799c4451f86144401484209d9308fc7994c4f8d860eac627481980920134292433d8d7e080478083bb10ae215479a87ab067a175231cd0e11085022e05280a90c72022a3d7c3db07aa3842399c04d22890f5e32a82f3073e1b241008ec9102620643dc87330f5e33041eb8ecca02f0e9480b519585de1af41a09194853f193c14f47a38f4617f295ac44308491c3e36085830e1d3b263628ec8a567132c36085f4a4871afc38746618b661b5420f866124861ac42f1900720b14ac622b80c3094949ae1d08dc2a3ab18a441150418c5249ac1344ef18b5a18ac778806a9f47439c3f891d48d8f0e9436390410d1e3e8a820ced90d121b1a1d9c3b52081019e3128066853f0ecc6608201188a0a7a12bc2fb04ae0dd23fdcd3f031633522d7c23f058e16ba2fbce630ff6133c2bb85f71e1d3b263268ec8a1271bec2e44f73824a424c7b952af811200b2956c653075e1c3a955c1b9011e06f2954d26113414a9e01d8039064d15ae47e856aa54b168c71652a39a16139c70952a180862bda8cec63923394a7e6e685bd1aed488607582ab244147ae1d883ab12313d561d5881e8d2b0ebc7aa45f98e1a1c2c2fc8694891f187424782c28e9703740e2874a919315ec464433d867a10248f5529d8c8a1c32933c5e524cd219e2c78866a537011402185d4a53310240fc85d4a52f19442bd8706a3b7059c8ed52958e42236a949c44508493c4e1658f12a5231b3c3724f399e721b82947cf671f914a36365872110cd22662c78898a51715b4944c6c1104d4a1e17786bd106d40a63619028a50b134429b8520a5071c847f952818936127c0638594a4ff0ec44d04af784362bda7f6c7670f1e3fb293ec07f0161460613c9180a4f7050c09e86cf200d49e628486b0a4ef378467f84e51b9949d61c78fd4942b0ea450a4df787aa37da939d20d151d49c6037811e9d5b094c7564a5b94b642d23f8c8070f7900063f880010e7949be1bd894aa45303e43ac4f2b9e5635b290fc4510c051ffe12d82d28bbb3b5411785dc87730ee43ff4fcb8d5a48a206cc0d91f9504de03081368bab1afc2ea4f578da6487a7a5c6f11e9518be3178f56a32704348c944a3867e128a8a9c04d22a549b60a887589d4315544d3471b8e2e3a8438d526b85460d6a934c0c71cfd499e3218670a4cb401c09e4fb381f23eca931c24306b53c4e3138f12a4c30df4505525f9296466c4b952438daa490a92ec2d90579496e3d585fc861b0de4186525986f2259a92bc3e5080149562568674a4a712c43138674a4a31914338502f895240ba3f8c14f0fe11ed60218041067911963da8464a49f3a2c40d462d8b5a18b437786530486180a926c6ef048218a43014ad5895a12c456a523b8de248ea925c44909e949261f884f4a33718fc8cd52458cd249127b8c669018e07e47b84f518cd23d42465c43f0e751ffe4658e6d0ffd17de2fb8546a48f187415e5245818e0af2921c41f0a4948fe120923ea48319442bd870ea47f191476351b58daa46d291ec2a304d9177e32b85dea47719a47a54f9d8cc63e7291cc10b028948de17a83290206404a91ac41907dd2c163228651160940de1208ec69c53113c7148476828305740a048b1871a22c430690369e830e347a052338c8a3c3a918c66923d948be04b817e9f4b0edc32982431f4947fe22991fea45b1c6438d86650b2509ae0ec826aa4570bc42fa45d58c961752914c5b1115e0c8a3e0c37d13ed161e3e08586a44f1b4c358521b89861e5290cc9ab07e627c2811c6332045482618b86b0a35f1ee49048e689e2308fc1638f10a04719442278fa89e0f056c8d74b07875e20e251aca35128520961638f068b5f16bc3278201104929ae90d89f6946b0e244fb45f58dd617d2512c6ef0f72486241cc6531db11e7e32286250f3d1a6e176870306ee0d6a2fec7bb0bf917d62fa869b10723cdc2fec855204517d62fe85f48b0b0ebc535457d944a15f42c2857f15f915f6596857d160d289651c8a350af62892912ce211c2a1394686522389ba1d1253bc3a114ed488611882e2a43f163438d521d86f225a290dc38712d1486690488369baf169c6eb4a43859a0b2c5215217878a43a62c790e8a3db025c8f6490786f6250a1e0c3c1120d3d2e31f80fd1e95475616591d4a42b112420352138596192433a5211839a0a22907c161024548361c38972a4170384852455b8ab6154457252098bfa1a5c1ad474b86921d2c04f437186ea0dc417a839aa40f0e9c80e5205887a1cea3dac3f11ce91d2e3da874aa407094c1df8370a4031a8c3724f2b9e5639aa8ffc6550c053afe75f834894eb012c02685e294af295c1638a74a3fb038c16951fb915207228fcc0fb022d414607d815120a147de3f387c907ed47d621e877e9b4b00a40158da4a3e73edc13640bb817603d22e9c1f90ba547c6044817e8243008409051ef81ca43d28f6c11102fd47ae0948524a3d31e7414f81f90bb9479e32f86d10bb9479622483fea3c71dec0e451e18f8a0f7a8b6c45b0ce9331e0c98cc6994b45b469d81931949477e0b08fbea3bb093417a838b06e53a7e1c58e9ea3b713342be84530a8d) (ReplayFast.packedGroup 6 0x8e4340867f00f200542d985b50dba07a4212831d20a641fa279c5b30b6e413a0f4c1e911ba1aac0f486dd09e6156e4ea855b141516fe2118c3883fb30e42de8bce83d30054303825d0c1e19fc964867d01e608e434f89050b6221740b2890d1e89005634f80150dbe01b412e866d0c321ab42d886070e4e07a40b0909d0b7e0d3c10c82390466229c1438373148e298c6118bc903fa1adc2de8aa514ba3cac56645bf83d2427412e872700da19b42d985b706020d2c1098c2503fa4b545e18a0b0c32181c1c4894b051a230c97541fd98462f245ef84390b7a078492785ee83d30974393801500da1aac35685b109e607a419481fd25ee16fc1a68bcd17220c24939434d8b7a0d322dfcb3f070e2a221a6cbd309ca2e1a0fec5b1163a2c5c54383872152308a0f4c6ab002a13cc12e806d0b6216cc2db8e8920ce08dc18081f103d219ec7bf82d91f1207f458c8a9914e22b6c10092f517d107f60fe85bf069a2e422dfc25b21460d345f28c3d1876010c110815524150d3635584f30b624bca0fecb5b16c213945a441e9802a097439385b70b6208dc0f89067069a00ec35584f30c1e186435686070d020a2c07881e925ee2254954807b06e6022497641e9a1022c7200ac25d0c1e181c36e8015089619f200ac16500da097430786070b6616dc2da86dd0cfa19fc37f823901e6084c0098011002a00b43998913028f2fbc2e78c4c80db317c36e8c41006a097435586ad0b6216cc2db8c59086e07a41099069028e2fb4032806d00ee0d3c0fe914506362e5c2798bd502aa139458b8a991dc22c5458e85bf14e2070c51788f314a63cac55c88f5a5f246fa479c31b17aa0c04021825b05b22bdc0718c0283fb07a40a38077069e01948348c59188207f460388f3063e425a479cc2b0c321ab43038e9325d60a320fecc2b03d2051c03b806520d2186435685b10b6e07c45ea8e931296099483a8b6483d308e460181e907b630aa0f4c23317da08e4601823717aa310462c860f0c3216cc0f48b3b167a2e5c2728a531dc209845288a7083d3097462c8c410d5613bc0f48b3d172d07a612d823317da010c11c8c03043210dc01a866d0b6605542728ee123f9051e6208c59086e00d412e866d0b6616dc1098bed008641a447a825b180e230c0f48377028e0d3c8a2830106362e5c5ea815509ca2bdc47980d300f5051e0218437006a0cfc2d885b3028e05840ae8b971756139458b8b1915322c7477081fd066a47f442641e98b6616dc1098bed118607a40b09097972e13944ea41e983d20d3a461c60f0c3216cc023925d118507a63038619216e183c03d82e1230607a41434c07a0d21aac30c86ad0c0e13cc0b09145069e30ac18f92a9112a0a34185837291eb41a435588f502c245141a784ef18564aa430c86ad0b6216dc60348f58b6e16c40f88bd50b66084c5f68c59188209743558b9709e6139458b88f511e6294c77081db14e22a1c1a6807b05ba4b4a834cc5f11bb1c9c12e48c391ba244c10088c297af1a7c384425d8b6e16c412e823703e203f45a2c72918be2bc65788a0890832f0484b8b96904708e48e4425d94122bc412e45ab8dba13ba12ec84118822f5c5ea86ab0b62275412e872901fa4b4427a831d12e509764208bd5168a282461587290b62280431185b3140e190c2d580fd129626d44f7825d08a2208a5ebcbd50c321ab42d885b709ba2f5c615872901fa4b4493789731342301e8dc837297af137459e8b9709ca1b7462c4b3d863a170259dc6ab09dd243662f8c430b7a2f5a420c8410b6616dc11c82130c2e16c42da8c5f18862f5c5f785bd10ba2cec5528b330402173c0e18a7b189a28f4834890d08463d9478648418d3e183c30c85b10c0e16cc2da8c5f18862f5c60385bd12122cf459d866f059a0b2c42e8c5714ba29ec0b2890510823a945f782bd0b9e423462652f982e605d47724a4786ee291c53152f79852308c2728b8ca5eb2f9422f8b509dc32c641008a9894d305740098b24942329a41d48a109183186435685b70b6a230453488c3073e29b47708374a5e728044ea83f313694b1e2d885b7258d4bc65ad846118754b4e30786070d02300c2d885b700e203c40f892d2a5df1cc403552ed80e60292975c6190d5a41d6185837325512e6683a8b98a5d307c418d828aa5cf2ec41ee8bb2966b2e6c0c58b6c94c716c45318a8f15a20dec59a8bc8a5cb2fcc5e3826116a94b8e112822917892e3e5e58c0f060e2e3a970cb7507b22dda96fcbdd0b9e304a0f4c03b0c32181c14581e901e201ea96ecbc50b7a2fe296dc5a7188d4b662d985b50a2210925e1cbc30b7a2f9296bc4ed22a1420635584ef0ab62752486c5b1121a242407982390d3e1ab435285b308863d140be9081112d4b562d88a00909b213403552d397aa09845b252d19296076c5004b35967e076c5314b098b6216cc5844ad7966a153456b4b35965a15645724b09951217945454af18b6216cc50385e51401297e3218647161129465b28f6d057919e62d98a510c462bc459a8a5f09620b3433c4af18c46190c813867109622962528caf1204e2942812c6b30c8640928a8c44922a14b3e3378c06a59b1ca437052cb820221da964c5b10b6e09d4963c23503e1296e5ad8bb901ba054452d52c581fa0e5a067c467019d431608490c4a5872e0c61b829b1805)))) (q (q (q (ReplayFast.packedGroup 6 0x1f3474f839f0f4a23ac31582bf018200b408e855a8c5716c4566836d15a21acc31585b313360b1416c8acf0bca190c3398edf00cd1f3600a86ad064e0c8c1b681e3073a183c30c87cd00960e5415f8a4506ea0e623e6c0150d5a0c9c191836d03c60e74307861905760b0c023880a8f4b0ea41cf8a1c86db03f44c581e3073a005435685b10b6622541b687a5254e0e344cd8acd149e0ea41d38a1d14da1f343ff92c9109d1ffe30c85b30ffe0e548168c1b25be22dc83847ff8c1e186446882be8f4b03f43ff898b03c60e9c3d247ff912a262c0f180150d5a22ac3ff8a83068a2852455c5b701fa16c40fa889511a6186435681e3073a0dd44c58015075223cc51788ad141e22ac97c48f38b6224241a28a3c91a7262c00a85b1159a28bc527436d9316078c1ce80150c321ab42d885b706da2b3452783a714da234c0fa8a2f1505234e30786190d5a3f2c19192c7057522560f1884d873e262a405ca45107a0e623e6c3d303c519e61e98bf28b7742145c541e39316078c40543958b6616dc1188212868b1f3402585ba83c723cc33c81e3072a256400a86ad0b6616dc39482db042621341a2834111a622521a2c8f3072a256400a8345181d213600a86ad254e291c2ddc60f0c320efc7a487cc872b16ec0f192c90cf223cc00a869f0d5a16c439486e5072a0c9c96b884d0b76078c96488f30b6229ec1e48c37179616f4618484d85b20e621cac2c506ee0e5416c8a7b150229941a0884c83c700540f1907291a33db497248958ffe291c3e6c6ad11e9078e0f1890514160d161df8a4683c723cc2dd8679120a225435680150ffe0e5c4278a530f9a078c1a28c0f14920f2a3e6c0150d3e234485541e38d5a00543ff839714a6213c405869f0b62078c5f9822d0dca4b5c96e8bf908721ca4485866d0f9a071c59948d1a5ae1b923ffd2a7119d078e1ee80e3045600540f18b8b14a2304421c8a5311a20e5458487fe94a70054356884f064d294634f86e50d5a1a942d9844922a2137429b88971826046c02284331d81078e34f80150dca4b5c00a8c11087216c41cb8399109e096c5e390711216078a524c0150c2e05640a58151182e2e7c5c58101036206b47e18c1916ea49a460984751389282e00a92c0909f1864307884f0d561ab42d985b70b6a3a2419082bd05760f2c06081ad034e3e1244ac3010cf216ec48288951416291e95e89f8912b22540b383010cf216ec30c86ad06ea0e5a505c3bf072d225618086190c1e241442780150b6616dc5059053112a0af41098075114a0d045d94895948a2edc15a8894948b00e42db85b5011e040c0164a0b8602241433c85bb0c1e18642d98a0b1d120aec00a839706ca4b9a505c3010cf216ec00a8b8f170a25ce1b28396920b23cc4ac47a5948a16c453d80150b6e07d45178a648cf316ec3d28905071a03f42d8894b15e228244d08a010cf21fc46b649138c0e1bf2482c6072079202e00a90908f4b16c407e80150b6e07d433e8bc710161e9246ec1ad0225202e07e85b125a11e9633e80150f4a1c9c60e47a58b62005454485b315162a342f28c1a8cfb0d044b945bb91e619f44058c210b761e9450586070dfe03f400a86ad0b622374489832291bb2a0c5248a891ada1c9c3de8a8d100e409a3d2c60711e6202c61085bb0dfe03f400a88dd0f4916ee00a8c0d0b760d0400a897311bb1ab430c8373181a23742d992a706460c9497c8e89120916ee50585bb1742005460688dd0b6216cc2db83cb0302068c0d68bb521624b84042821101ae2f7c05887530f0a291c5448a8f15063e843598bc91e563e02523c6ad0b6216dc9538323064a3dfc96545bb9416005460686190d5a16c430385b30b6e0ccc5ef82131d123aa41918bc9185629245448a8f150616ec7954a0b802a0d0460648dd8092012c46e480b9016282c07e91c6941748345054895975e2e6c1998bb290172254356867d11e618644058373148e1bdc9544a478d5a1864479867d10160dcc00a8323148e2b4407e8913a58e42c2405c80b1226291e93780fd24c1244e00a86ad254e18644898a6d06da4be41e74913802a1ab4953832502063b9404785b306463a243078619057a4b1c07e8a0a9017005435692a7064a040c772808f061616cc1918e8903b2183c30c85b107122564500894b057a18ac8ce82c514122bc4321880b2355241645988dc91e716cc2db8291042e24141e488f317c524164828912945f0d040ed8bc6922716cc2db8291042e00545ee83410d5a1864489837306ee16c45038a0112e6193c1c5838d1296282c58992ef0f35244e2d985b70522085c00a890517ba2f8c1b283d917bd24162d988f38402281a46ecba106662f7a0a3c07700f20d3a00ac015028e110446e414791e603f400a84f30d3e16c42d988dd00e601e422384490dbe1c9c1758a07028e2fac2d48b3314b22cdc2f282cd18051e96393898b0b622bc44a589730f4a2802479c01509e616cc56b8b411672230c46e844708822fac2d48147828e311a46ec5b10b6a100400a48c38b6216d4224840090bb217421f843d18a121767c68c588d6f10cc2188c58828f31542e78be880db051c62f4015802a01b412ec31b20cd01b603692d483d310e421f8c3c80db005403681e903fb05848a2406d80da13cc5e1825d03fa173c33ec5b3140d0976307860704ba) (ReplayFast.packedGroup 6 0x16d42798be50086004c0568bf9043a05441ea8c3104120a4414b8b79008e0344161803701d2021c01688dd01910b0e06884f317ca02b45fc821d00863e240188b5b0162296a068c0ad17f213cc5f28031008600347458013043a054461d83d51862082414b8b7905220b0c0d380d108ce12e42dfcc3d05c71b74621420998760b0c7c4873b0ea60b4c12d80b116b63db45bc917923762ee2058c5b10b6e096c1308f9f179902b60568b7901622d6c03f800d1d1613cc5f2801300863e2461d869d006205443e68bcd228e086c39d877b0ea60b8c0c8820918610b8e05984a9039108260c0884f030a2e8c5b38bb8816302b45bc8239001a3a2c2798be50026010c7c480310b6216dc7bf80ef179a086c104827923020b8c5dc8291010a05440c2873b0ea602c2104c5b70b623dfc5e6823909e62f940068e8b15b204543568c2306520c2485d825b209202245dc80fb022e05244108ba2819f03ec3ff40ad801a3a2c2798be500262b6402380ad179a05440678037010e3b9407b80a3184604ce1848116819f13cc5f2800d1d16004c0568f8902a21a745ad80cf04b64bc486340cf979a086c075823905c63dec175829118621ec400b83ab002902b60238239001a1a742d885b70076419c0f88f7f0602096c5ad8fc5216605245dc90c51745004e61d85b10b6e039c06d80e117f22de45ad80a31efe22546118bcd04b642ea006c4f30eca00c45f2804300262e8c0a488eb016a1cdc00680e5187500360068be500262e8c0a488eb0062010c3b280b50e6e03e4099829101a61d943ea844b088630f461c8c4121ba13f42e78181015a10540678b78801b2f940098ba3029223ac01880430eca02d439b80e518761d9400980b517462f943c687d50266112c2218c3d1872310427e90010b9e0034209413397ca004c5d1814911d600c40218765016a1cdc07c869f0d5a1a942d98133187a41fc44b8c391fa2082486e413397ca004c5d1814911d600c40218765016a1cdc08a86ab02ca04cc27b84f50a8104ce07c8149106604cc104c3351862213c0718bf8816b2e8c2d985b508563e2462084331872108c2128481090a13dc61f8b79033e20ca009c75102ba004c618862b0e2e2fe405a85bf16b608245bc81ad055a0324010813c8b7f1d440098c310c561c5c5fc85bf08562f94021878d006216c42db8f7f179a072c10d82051882173c61c8445088630f461d815501ca1cda104c751002630c4315871717f216fc215815d17ca010c01880d524fa06040a18539187a055410445bf816a08e40ae804914d201ec0c081ad006e2de45ad88d124f902d62d985b500e603ac07980ef16f230ec5ad80b508ce11b42df471781c62f940188c4111820544197462b802630c40ae8be5008600c4148862b17f2087414b8b79035a04f401080c901a603b40a88f890e6d18ae148801318621d4411c8821060218ac38b871118851c5e11c8be500621a7c3078717117e233c36e82e9188230f40698155065d18ae1488015079e06040d681b103462de461f8bb911a23e442b8905080272f94009862b052a2de45fc80eb04720a441ce83a7075e0ba400b898a858719bc620401397ca004c5fc821d008600c462088c102a2038c39b4013873a2f9402180310d3e183c30c82390026005438c871f119e310436e82210e4a30f40aa873701a6039417582e91876096c161918920be296a009c013188508264758736802708e41ce815d17ca010c3c680310b66233c620834f0dba088461e81550e6e034c0728c3b0cf6208c17480131d3e30e42e78209076a266a009c6190b6616d42218013084640b409e48eb84423102469c4f70b6616d427d84ff187a4a4c61c484f83162de407582ad17c2060c5dc432f8086088439b420197220e545f286ad0b660cfc05b88ab04022f34193830712d902de0ab884f065e02dc10f80430b6216dc3d88f7f1f422d6c180802f1d7d1ec60218bcd2156072c565432f816e1ec401c821f0086185c30c85b10b6e0ccc1978ba31862012408088b31dca06040d681a301322de45dc8f7f02ae234486790ab1e0902de10f8c43119e2e8c19988cf1746015c02a842b18823e2421980f30cf630e42628e9b08ce121461f8b79033e02dc7f6875291a3035c06e8b7916b606b4156808701a603223d8c33f11561ec41998ba317222f340e581532146087c021869f109e233c397873f040a31042e78c3911a2111437248d18b6616d421292d909ee146461e8c3f0b4244f2467cc41118310ac0f48433115b4b6461c48ab8d5a4b241928fa08f632e440a9821f179a072c18382030e7e1ec41a4484f81c6213c5fc4895810e4122427c3d901ae03746118b7916b6028e04380a2901742748338b9106021ffe0a881168f9b4b1c12d809c8f4b01fc2d985b521f2446461d846708ea1d8461c462b8b6616dc148829d042e2f922adc0d701c62dca1b6c183030a2daa0f1cb9d02022e2200ac98b03c600541d492bd147100560f1898b0c56156c1b68015073e2a0c568838706820e5c606462b8c56078c1ce88c10302156c4c58015068a23cc01e803b119e0d048388c1a8c57262c1d381e28ab7262c0f183a70ab6078c1ce88c11421156e1b681e3073a183c30c85b30ab63a2415d92c705b22d122adc0150d5a4a9c1b6898b03c60e7430786190b6e16d4191832706ee)) (q (ReplayFast.packedGroup 6 0x1aac2d885b5080a100422484f08527268c054855301fa270a108c5531371082662f92cf18ad0806738883283eb16c42da87d083bb0edc00a41db91ca239a056c049021202b20a9cfb50139048627e90f481cf04c43b687f90a61036e33d8fee801b0a241cd400598860014006872100d103460808ee4816f169c4d540b182423a32002cc43000a1c9c0068069a34627dc2a589b2800b310c39480fd0b6216cc2db8c41218600145fc82e5052201a460883d3016e30c41088be480d303f436e8823187a16a461d4005800a2e4435583db07ba308c60885ab167900364f2800d00b327b42ac89a8801b03f42d38c3b001a463c5ad400d8b4a30f42d38c3b0896181c38180fd001a00145c88039013621fc4d4916b0aaa272402c811d071a0c7443b817b182206ac1e98c3080b325042d889e70b6e259c0fa81db1799003661f800d22ea2ee2006c6170d5630fc0028b910d3e183c0818013001a2d6c18580890092013437c881902fe2e8c25282e711a623f447b400d800a2e44009809b001a185c5bc8c3f0c1e30ec25092f10b3611c4569400d800a2e440098b7901aa30fc00680f317f2064c2ce87a50ea21d3c34e8777041207240ab8c10801b00145c8800d0896185c0098b7901aa01fc61f860f0982119c25292d91746067c059874f0eee00762ce814b0391003661f800517221a7c3558c3d09de00342cc90af0a422762009c0471489003627b84f9187200262d985b525690016002800d18220454114822517f222ac5e64005803a30ec0068c1102a600145d180f900b22d6c03481170eba00243c3801280d3003460885b10b6e0c041838305179a308c13f81f480b300145d180f90082007461d800d1822054c08a80311686183c2d886070b6e0384004811706020c1c1828bcd11563aec0fa8bf917ca31047c4868104b603f4199866f10922a8c1698aab08b60a641498ef0801301040068c1102a600c43ae8f891e35001600e8c3b001a30440a981150062012402c80b10f661d74072806916f200fc39b8e8b000a2f34183826f022e2ee407b800903ba02b45ad826117f208041a440ad8b6e16d401b92ae800b007461d80e5006201640068c1102a601a45bc803f0e6e1a74058875d0092045430786190b62181c2db85b5007622ac5fc80ad0602045c07b800501f600b45dc808916b6027412d88af18821a045f282bd0cde0a5c4ab40ad801a04544558bf9007e30440a980310b6216dc75d81f517ca310412d8f2080d3007461d80e501621d7402c8049001a30440a980310b6216dc0348bf901a22f3401d90c5177203ec08b8301060a3aec0fa8c2317ca310412d827f065e2d6c34e80ac81a302c43ae806917f2007461d80e500b201240068c1102a600c4183826f022e2ee40018009218a1cdc01b8e8b16b609840ee4069809200346088153022a22ac5e6830704de045c5dc80f700d24312058c01d18761e1c058801381ce036c0098bf916f22f9405ac2310556226a058c031003a30ec02c800d1822054c78d804317ca003460885b101623aec5e6830710d102c608a86ad0b663a241934059885610ec21788ad1879007600681150d5a007419388ab17f20f74608401d801a30448438059177203ec0068c1102a6007408b875d0f0e04544558bcd016a2de404280b0816b16cc2db83d3188630c433d8211055a0b945f2825b1f0102c602c8bb901f600346088153003a045c3ab874f01ae45e40c282910166119c621867b1fb102b604080df0139007602c8bb9001a30440568153022a00c434f86ab0d5a1a942d885b30b6e16d41838305179a308c01d88ab03e600740fa8ebb04fe2fe403c8c4104b62f945ad80df008642cc3a3873b039e230461c908d112501660068c1102a6045402c80e301ba035c5fc8b5b16f222ac01b9181008e462486290ad187e2e8c469818f1f6501660068c1102a600c42d985b707b20f4c1ee8c43184630c45fc867b259246041088bcd16b62f9418381cb016e0a44172825b00b24a82056c22d18810036006869d015a03445fc80e30412054405a8e8b15b20f541ed8c3118460d94058914f1142096c07e8bcd072e0c044148009022d02c605a80d117f20f6c61183d518620d940718151001a2b6434e86190c0e2d6c058809d1f8a0014180880b05120e4a104c0f101da2d6c5bc80b100fe0272068c0b5001a2b642d885b701a22d6c01b80891efe46045e68c230612054408b80f701f23b940248ba281a302b4006869d01ba08245bc807f01a20272104c209016a003456c8047011e054408b80f701f23b945d1806980d2068409e420981ba003434e82c3013a0014171830120ce2f346208227041230f40f48155226d0b0e05680d184b6034205acbb9016a2d6c056800d0d3a42d412d80b117f2034611c80f305d619ec62140b5977203ec104800d15b2054408b830120ce2f3405a80d1044e310205ac0ad0b6616d42158055188223042198ba3016a30e43b484230eaa119c24290f116f10826021820881a302b45dc80fb001a2b640a881170602419c5e68309184603445fc8239101a19ec5eb40d182a22ee401880e30e761d4c0688b7922f20a5c104c4f317c90346018815101c61cec3bd8bb9006e02b408a86ab0d5a16dc2da8047010e00b4089905f187e06240e485a10b7d02b60068e8b022a00c435586ad0b6e) (ReplayFast.packedGroup 6 0x96c0c081b31d5e077c62984450f0231443b184fb02610c2e0e380e5019a1be40518532838f03341ca80d7038e0d141858b7b000a03345c185b70b623dfc5b785bd00aa014c34f8b710b9e0b8c2f686df103619ec745882304b6024a1a2c44b20d6001406b81c706162dec1f180cd170616dc2d88f7f16de16f401b805501a6183c30b8467094a0d14024837f089643ec0af84dd00f60fe411887cb16e21f4c208437f806e071c2db80cd0b623dfc06b8b6f06160d14024846716f600145c185bd00aa034c1f886ab0d5a2dfc1bf840516e208c4279807b16ea056c2518b68880b00141f185bd08221f54745877103c20fe418084dd09ca227c5b4437f806e071c2db80cd0b623dfc06b8b6f06160d14056846716f600145c185bd0c321ab42d984bd05c613cc4068b7116ee0dcc20885cf0faa266c74581e106fe024a1a2c46701ae2dec0028b830b7a1a7c35585b116d60d142258b7f0a4613f44ed434581ae2dac00280cd170616f42d885b3068a2dfc83f84fd164e173c1ca8b70868b035c5b580050b7a033402980d30b6216cc1ca8b710822173c3ec89030f2205f47dc8b748617001406680d7038e2e0c2db85b11efe2dbc2de80d30012110c08e84811702013400283f10d5616c42ce830b015a4b645b68b7f09de150c2708b0a861700dc34f86ab0b622dac290817d16ea0e545b88333153d078e242811c838f021c06980a4823b16cc2da8760822b06b415680c8819b038c2ad882901ca2ff40f181c7008e00dc0438ee501ee0144002811509ce2e241858bb1019a119c244848518022fec2ce854309fe161c09840cd81c603945fe8005022a13845ff844b09ce2e24414855b008e0c2c06981e3010e183c30c85b30b6a3cb40668423023a30040d98bf7057613cc33c411d97f61aac5d881290d3e15842ce854309fe149458f411581c620a42ad804701ca2ff401b80871dca00141f886ab022a13d4277830b023a2ec47b6834522ea30021a2c44b006e021c06985b109123cb406684c503660d149629140838f06040c78f2d0912300208ac0e30ab620a40728bfd03c6071c0e08a2b008e00dc0438ee5022a2fdc0d381b3176230042a189c8822b0f4c8648bf3022a2cf45c4411582521aac3568115217a044c1cf81731321078e0238037010e3b9400283f10d56078c5ce8115015a417c5d88c01031210147de87570ede13d42a18a2902de06b454b839f17ed10160238037010e3b940f184e7000902de10c822b045a089c2028bf2807b02dc5a94005800a230c01e475981ba3ef47b391228e7b03ec0c286a08b7f10bc78d4533982a0f6461344058c3216c430385b7178a4ba4833429998b2089c5e9429383022c920fac7370d3a448a0f9c4f30f99048607d8758816f0f745aa40658b4a072201ec00503ea0a4c01e806516c2028623080b680cb00f400285b10b6a0a4c2008441085601e420284dd053241dc0ac80650a5a1fcc3fb869d0f161fa405087e901ca048423085b10b6e2d7402281f3109d04862d885b3135e26b42f284ba8143039400285b10b6a1004215840509ba16cc5b287b1135e26b4050855f204a12ea032c03d000a16c42da829308021104215807900ee101426e82990d3e019437285b30b6e42741098c2480cb13dc09085b10b6e019401787a503e742740f9832116aa0f645ab4121a21e2e92032c15901ca41dc7a6403d800a16c42da829308021104215807700ca101426e829920ee00f46288b5f18aa311c0ac802f01ba011409085bf0e7a13dc27e84f90a662e9c62990df10ed16fe1168227182a42745e8453389ee13f427c8ba718a606bc7834121820604040908bbc852700140fa8293200a1be2149c00505320a4c84f830a852721a400281f510ba41dc171909d05264254093905309ba14cc3c68bc08a6700140fa885d0b7e202c3fa853317522f4c0208033044e1cea405c77b039240141b6478d8b662efc5d68b9b0066089c020873d09ee13f44328bba8527181c171831d0e060c0484e8617000a07d442e9077007a183c44a8681047203bc44d878d02b2202c628804901a23abc043844116fe127c624846d052626e23c6c60f0c0e00140fa86810d5a186418e83730e060c0484e878d114240145b78b71112e2dda450c23920f5226e11c86ad0c320dcc2d985b7177e2eb45da8159112e084c5d748978066225a44ac6ad0c320b8c18e83730c0e1c0c180909d000a07d442e85b30b6e22545df8bad176a0564019834b04262ebc44bc04315ee0e241bd899e912b0b8c84e800503ea41dc2d885b3218616fa068c04901a116fe00281f510ba00f42db85b518b216fc0ac804902021e340168087170516fe00285b3175616fc87a84f710c921a600285b10b6a01dc200412182422e9a427c7a516ca2d845a781590b4a089c39e482981c603745a946b78d6e312421f8c4a901705640a58ba88fff13f439e47cd808a010c5f347b198aa11845b247a5806600bc5a7478d807e00142d981850e2e072414887770efa1d3c7c88467116e1e3478d803317a243dc5e7478d8432226c6124717830a47ec8bc46f981ca2df2315c60f0c2e426c06481b3093516fe5e08c55175647bc2d5cc592196312a2cdc6ab09e112e60be86e088b70ed400a432f82923eca173c4670ae215f2171c69f0dc90b4e0a492288587150c27f8fb08533))) (q (q (ReplayFast.packedGroup 6 0x1f86261879504d119363659166849b160c0968e67049918f69239184849b160c74341ed8c7a09341c591dd03da43320ccc0ff033205aa2bac6c5081a19342ba8453099e1f8423b415382a63d0a508c15325f11cce0a98732941f054c7a04a0b82a6459217cc15305f105f60a9817c9323054c8a9490b82a641b2484c1531d2d24160a98f1e9123054c448489382a6224a43bc15310ed240e0a98efc9203054c78148f782a63b9247ac1531d4900b60a9802c80f7054c03d47ff829e1ffa208c8f508c6104247acc7708ba31d2479d01d058e24e2475cc8704c23602473c6ab2492001241bc6f3244d0bbe2d686bb05de20da472c6cf24f116fe02285be803b037400e434d869a0012374c6e91de1237e01992a09053011441447d3a5ae1f4a2f1c58b0bc513a637a8eac85cf1c14173448f8cd2123a1f4c4e907d122de0a488b691bb03ec86040c588ae0312212c4450849234e06b917891a3135c91a48cf81aa49f2186c2f10619233637691fe84d318a413448c3806a43523c9c2210f25230687c85a311521f6245bc0f9022d1e862af84dd0f4116fe07285be8faf117c3c6419f833e052407c84ff0fae4262456c3d31bdd17ce39887b905e2403c2f9835a91571b3c81a487f871e456a439c87f110e152c439489789a2225a450c4d10a6e13c244dc6050c16127a44bc04d009214dc44ac6cf0a45222e6e883dd1bfd0a06139828111071264248861e827f06c409f4565810a035c0c4875715b21d3c3b787791f2205b42b287d890fb143c779406582b20192438c15d027a050c28d900690df184c24c916090d3119c173857d0aca28da42ec06913c9213e27f90f4905310cc12a403b82c600ec7ee41f5805e07d240dc18302611cf606b873c8e2f035c38b4387870e0e2449947d78eaa1f5c0598007081d203607c90dc901708cc41047f582c233623f4c435006a03940ab87368fb3064c0e447d389da058c22485410db644fc7e784d707fd1f2e24a8f2c8f63031c33483bf183d178e0a986690daa107c2f192692562083477e888b027614923d2c6d90221036e22580da8f1b03748914787886a10f472047818c8e1f8c2558e2889ab13540bc471f8d9e4ada37cc025005205fa33cc3dd1bed18ae7c08f4701b117b60d18b6684ab00cc7b440c584aa031404c45b9896212ac55a44b982a612e22c3c1531e71156e0a9804915e910962888fc300521092299c331217d1486120923d1981139666782971b3112f66db8c7d04ca35da251c6fd0c7e0e4a238c243053d00e601c8cdd19be11ac66d445b8c460ebc3298f1d1dba3be2220caed039110462308dc6880b0bc47d243f98c6e1c9c37f43958cae44e21bfd29b0bd90d4e2888540868b0cfc19140d18c6e0344370432387560b3473291c08617399438641e38c8a19ca0efc6cf0a8107763228ee8838f01041694153910621f42a58870826716b446641238d5e13d208ec22708723c5a08ac7210e89034618886fe819b01fc06a815324f9028e06a820124f901f603c807707ea0fdc26e85b92076048a02ac3e300b643543ed84dd1f82103a029c44124ad01460b982fd237d013e37886f5072d00ee27586b0807300e4721846d1c7d00e623a84711c7900de27290bc80271a7c3558523088641fa007c05501a6001406e80d7019a00dc8538b47016a2d945a881e316ba0f8c2e7800f1696004c5a680ff030600e42098739211100e60f18b5d09fe13f45b18b61091244c2009c00503c62d741f1801323122d245b1818f09fe44b4419400f81ba00dc06690a716ca035c5a380b516a2078c5ae85cf0072011c862800e807300142d885b300760144480400f806e037406680d7168e02d45a890a716ca078c5ae85cf008e001434f86ab0c321ab42d885b3169a003c01c815b009e2d5c1b9899b06a62d6415681ad2222237c28f8b631e86062411a8a3b00a316f45a7404f801e00e4068803701ba033406b8b47016a2d448538b6503c62d742e780050b6216cc9648b4f0b7a013c0d681c11475013e5a6869f0c1e186435685b10b662d641ba8187133628ec0d780c10e3e077453c400f81ba00dc5a680cd01ae2d1c05a8b51214e2d940f18b5d0b9e034c002869f0c1e186435685b10b6601449648b4f0b7a003c08a8b5906ea061c4cd8a3b035e1c7c22d8aa0801f00dc06e80cd01ae2d1c05a8b51169e072c00290a716ca16f45a480fb03c62d742e783e3009e015401a85b10b66008403e805316b2061c007872d14761f6c3ba81af0822104c0b6857516c5014e0028b65169e16f45a486ad0b620ab40d688df164a2d8c5aa832703120c1c5094051969a02d45a88b650c321ab45ab837300a200840298b59055a06b446f8b2516c622ac19190ad0312245a029c5b306a6061c4cd891b0b9e030c08e8b5c80a302d45a88b65008e16cc08a8b5906a6061c437899b12363b942e7813b00122d7201bc0e5038e00142db80cd0b623dfc5e880370b7a315201bc0e50b6e03342d88f7f038e2f4437c80b517d2072c0238037010e3b9407b80a3184e01441858c3303be1e043c3875d00a62e9c06881331725014e028805301a60cd47fe41df8396014c0ef825b20910c2e066830b047203942db85b11efe071c5e886f9016a2fa40e58047006e021c77280f700a2014c06986ab0d5a0ab408a8f7b17c203243158ba70226) (ReplayFast.packedGroup 6 0x60c6a54b4d87ba381a5a5cc9b031633a25a4c3dd1a6d2d1e0c58d2494b703d403d4749992e3474067875d0e92296c6c74b45830a446a51bc03f195509861308a369687369c21083ed09e91ffe02087fe968310e4599489d859a0b2c44e4b3f8b6e181c356918b064d2cee15a8fc69673167468a4b378ada158c4f74b33808200c40e3872f09ba1d8c2a084f710652c3e4198f6f1f9126be01a8c708c131bcc30886090de21a04394499f88ba3f924abc319007512a6070872f0e761d3c3a3911b0952027a10ec957133e08ac10e8d9a933f255c6c882211b5d255e10f822d0452364a4a6cd9d043a36c2182c305061235e249bc22d240924ce0d2851e92633c2401648eb81ba01140fa48af9b5a380c3378e0a849b1b04126488f8daa148a151c939131a0a8c4bb48679efa25741bd893290c334840c58cb49073061c0c28183194d1f860c28183031232ba35cc917038625a2354d28f013918ae6408cd11ab6065c06645d189ce118c4d245c5832e42f22e1ccf519f633cc6348c9d19de33b4130862a8b7316e4230845d191d16e67238463192911b6666846d1ba90bde8b38181127e0bdc4a38935126e0f5c498429fa03a0a7c2ba44bd844a08a46bb425f897a097c475429f952e16e454c8243136226bc165829e81a32934068412b8e4e466a068c6a3025612d406889f4896b40fc259c9b1077b152c4f542f7922a219c49d412b92360ea43938721130e25244fa8a091ada39b41de405592360ea44a6899f149a01544c389491ada3cdc42d83bd13e90156526899f03b2246c3f0883910aa1fb43d58857100e3cd4587899f0c8a29344a686a90d461ab43578313062e076448d83a905ee0bb436187b5111e22bc0f886e500f201d410c8527054621844a289430c4604ac49d90fd00aa251a095c64508ce12b47f1867507b60f746f540558bca1744928901b0b86171435c90eb096a12cc34680550ada04ac281488f862e456a41cca4d133e076448d83b30fc3191449a824106f61f821dec88f0d863cec1de88391df215b42b8892b12ae280c4ef85e313812c9e481923a952b159c4eb499f933e262c54a8b238e42466a54ac94d133e261c0ec891b07520bb449a824106f641024cfc94d0d521a8c35686af0626076448d8a4d133e1c8454a499f9412252c151c24106f635b41518268929b0c5c1fc491b85ea26544cb82f51233152c4c643a985ea24644ba920705ea24644ba83a90d460eac4d09167132a265c2a68721133d246648c894d073e26042a6897e92331a8c1d4891912361c848b3494d873e262248dc39f074225322bac9791302261c4be897f130a12b42ba4919873e0e944c543a987520e8c1cf891887530bd448d83a912e92c7618a88a69633159c7aa86c305de214a58bc1ab078d28ee3668a3a962b152c8a34a2b8cc63d2a136c7970f3a28ac1368fb705410e0e12083831d8d054e0238152962708d413a82ea9617111c7f740e781fe10ec0734b098c2e183c24f4af78062429257ac0f1088e1302451c15911452bc621a91f7096d2bb63ed874c95d304248db4adb829605642814ad79966062c68f4ad18d92262a567c669250109463348250954b008c5524acd83a6084a565c977136a0ed44c64ac99b120c1c7014ac59c62360c2de8e26957301dc08f8a62956f27642bb89e4956b06d40dc80c70b212ac6075807a953f044454f4aad924a265c0b489e495572a9c5558aad060e118468a4aad88c2380a555c4611b112a9e6358c83060e31ba552c02105fd2a8e2f28ae884a3031c1284aa182221ac454fce3b02fd2a6e7fa8e58953312c425489c0952f27d44d584ab13751ae635c85c2952b1a8c370426584ca28de2de894494671b3c94245b98b722adc56245b98b722ac42568aac946335646b2866f1ad115be51885730ade15a45914a31946228dc2b18a32946315b42b38a3094ef33944678c9494cf168c2d08e548b0b161453b8ac88b0b16141db83b514cd2a3e10a88f50d9a31842ed43398d860ce22eec6cd0bb923f61168ffa83b723f40ed4a23805200ac17f42e785ce159c2b98a2290a3349c0c58cba8ad701e403a854083b7076c2b58b2c85670acc428861e951b0bd41c69156951735fc6f483071a0d2a262669194950f0bc41bc835a95071ac427783f100092a0677d83b294f701bc1a7436f85fa05cc1b74a7993f2282425889b494eb083c11986e094e3191412082cd074a0dec261884b1f5220ac8b64a6f8d7a0bc495946c7871209043634a6d80ee3b4a534c6331dad2996178813294c7492c2784a5d874a3b64736835c83df0c6c0f741e78496079a52dc261216929660d888b294a702040b545f381e24762073c14f01cd0e061c085f294a303fc0cb816c949f0b341638a6e949316c43584a4782c613b489240d581aa47ec467485983723e5c0db481f8ace216440f870a948b1b34370481f8ace216494e854d103e1b0c4c34a3d888612148b448478a16164240fc8590ace1c3451e903f10b2159c328870b103e1b044234a3da07e159c42c8a39103e2a9a51dcf2f207229d436f85878896161a423ca9b108e2a5251cc64b2485212e1208645059a486c8e247bd84860df432482cb23d21ef44259263145f1a3c0334a2b8dda487a514c0a7015200847ac4a1d8dae45ca50ac6cb0dc5099e0178033059a099a509c237069d)) (q (ReplayFast.packedGroup 6 0x17440918dc6947f30c436586218e321814161c6fd0e890a8e0c281831961065e56b81850306328a091c66d148629042a58a3e817f31dc0cb84111f6e332204dc53d0d9630c40918047013602e607584b88137048c3108489186208243108123092a122404d8c431de63db402386cb186248b429f853d01723bd405f839300f60d2c62480a10b4e2ab463640b981720e645ec8392817314fc29e86cb0de60d847e686b11eda2ed41b183610d9601a47b582a30eb202e453a8023019201c41a786b917ea290c2a588f281733db45c0804709ba075c48080b900220864161475998362a6c2dc88f28547203c37041238d96026c6188621245a310c29e866d0eb23fbc8eb82e5189a3bd415480c5054a1bf446c889b009a014c27a81231202075c0ec85b905451d66618809b1de6310c26e8759231e31841668b548eb331841668b4b18fa33fc6ac8a4f0eb2152c4914c619282250c62fc54b127131361728ef507310b0e6a58d190586071a624cb4d1bb92a6e54d8d58988730c48328058913b10444d546218136164a2bac6cb186248b2290cc451d99026e621809b0a410a7e336829e8a4302a43368c31113212fc36591670a7e14f426e83770de6149c37088f523ce14841e182e507320e4c518820906220d2c7e6807b113a0bdc208875919fd148661886cb0e32181430a86fd1899026e6218c3100e2026c0d986cb0e32181429086fd0731148636587190c2a0dc47b58708813701c4621866d1862226425f86cb22ce0ddc2938c4907860b94573839901ea026c17bc66d22ce1bf43108575203a0bdc166852118a3265448c8996989b0dc41cc4c438d9630c48b388990a7a310c023909b03661c643028615189a242c3704c4d9862226436587190c2a18148b3909b0a7e01c407582891d221b82621cc311886313461883c318a1310e29f8c310d96310a628d065072d31368cd805898931b2c29f8c438de61c640da860f2011310618b8e00987f03b42634b7796ee169c8fa4bdf8cda0b945ef81c3148530f603884c6928f17944a34c0f93462df2315c2cb16920b341ee862a96fb303c5be4c3ba55605fc0dc4c39859a2452498c6ad153d0dbe822836f126130de1b2839898631c8402cc06900b227925daca41082226a2089c6ad0d56044a5d9c1631f7d28de0208a3687cf16fc6019134850b11241f3419f976a0a145d940399c7a351401c8e4319ba3914219819e95cf368457391a0984f2484492855712592ece5d9818f0306355a5d6c27b1e9d2e965d28bad1ade089c6d74c238c0a185430792090511308601d831917ad307e0e288c2929f253c2588954983b2474491854b12492c267b28b08983724742588924982f248c492854d12592c0e165901c959b08c4566428d8c0e1864146495792ae23fa573d1e7084200ac1074ad595aa2c0c56a84ab15cd0a2e30386190515304e044810302fd268e3368a97153212b44d14427888a109a608c2731d852f5e0b188fe96ef2f5c5bb4c0f87ba0f546f84c0da22a06f2603c3dd07a636fa52fc64514bd065e6aa81971991300e21c84331c792e760a8815717392fee0a881571a052fe60af911497ef38146c583071a2d2ebe5d78b5a97eb33ec6d583071ae504860a8812097df24dc8f14bed808a010c01f8cc297d33e8411a82751c021ac25f3c59d19252f9613a82e497c700c401a802f18cd2f86726842d1c8928de0228a3697bf2f7c0c381831a592f7e6a9818d1a3d2f7602280411a8d2f5e1ea83dd1be92f567f191c883232f340c881931c5d2f4610c821504392e965d68ba49703038c5c04bcd8b3a338a5e5c5a70b3a395a5e2c3dd1c052f0e1b586b09753372c5d48c7a976b2ed40c181891a992ed6694818f1acd0a163378bb484cb00141428b5317ea300c1328bc4977b00c401a8d128227044c47b4bbb8b6a36925dacbb5030606246a44bb9845e415475d4bb7996e062c6914b6d994a0f745b64787832632822dfc0e503921dec3be873b0b7e1e1a5dacd63031e34925b4c0e316d12ece68f81891a612ec60c1818d031e35825d7c3dd07aa34025b9c15116e500760c7801c975b08ac1118229174635f2003c0350e761d1c231910d000e31c25d4d11f19952e9e5d38dcb085a374a5d3c439086637125d2cb9f1747086482b821c973f08941168d74973b33dc3378d04973734dc7028df91af632046ad8041029610e411380dd08c607d208ecd371a0638146fc8d7b023a32021fdc0330b7a10e41fd4b9788662cca551caa315cd2e4e22e8ae697230394897404b809608c403d4b4b999a062c6994a9b830634ca533ca67153524ce499852290c321845a54ab1808e2ac23ebcd5918fa1f5c6e647e9845a1fa2430c1850306326241cc83910c206440c68ca0970f0cd485e4a6389ea298c8bb807a970b1ca45c1c6cb21d10b0e1618e5b0866393a161c43d085e39420cdc19b0585065e0cb8d2e970303740728c7696ff240c73f4b7d9b560f4c6de4b799a060f4c6874b779b5e0f4c6e04b7599ca062c6a54b7382ae052c6754b718b4e16746ec4b6f808e03a403d4b6d8fc22b5a5b5c5a71c652da606b80e519912d9e2d28dd696c308d411c832696bb037406b8c6296b733dc1e98cf896b3169c6ee4b559bba169c527cccd19fe1cf46ac4a41859a0b2c5204a3f949e0b2c51f4b51858a0f6c4354b4f9aca) (ReplayFast.packedGroup 6 0xb341614483905a20ac3dc8e630bf21a6c120894a87cf06d428781ba872f1b3c37040118d9e004437041238cf22ed46e140118a6e004208ac0ed257d004608a80110cda1ca436b8539011e069c0d4866d187e00e47b68c6f08ce048a01cc6f1071e00e2091cbb317021bc40d08b73011e069c0d4804703020e5c2f48e8f02450e5e5d9817f01ee04440028c01175e1674880412396fa31245bb4095893a03d47424011802214dc5d940118a6e1b3c24181230c1206ac008849d0a0e03d4358810f0356127420f8419012903d630b860f0941025633681ab093a1024233839d030247943a2872117e220c45e58b710cde2f341ee8c228023048c241860906ca0044087808923760e5c01cc57502fd004629d85390246120c30481a316e60d940d58b69030203d437c89a323ca2ef404a84d90a0e05fc51b801104320f9c5f38b390ba200e204ac3650df2068c0d588190a4a01ec21183650b6604440bf80950d621be48b88a9f241208ec2eb86fb0e8918465d18ba48907048c57784830b0b162c24e4483981e048e29b812284a31bd47984123889619b461e91330dae09441b285850cda18442838483224e1a9c1e281228d4f0d9439486f10df647b407e8b3f07251846899858b04a20d940d186d70a4a1a9c35584d90c221994958817e8c2319b436b87290df60d9491883c884a31614899858b089619b48e58589037a2bbc2898509108a131c187807104a217a637a8a1084a309440de810902fe4ac4308860f0d6218545218c0682471d14378812301fa29345504585822a19b42258c3d0cda44cc2c28729108a14ec0d18b730b16119c22581810bd21ccc06980f1224e2fc45a08ba90b3a430a2f4c8450dae14ec29286ab0bd203c463445e988ce28dc5b9844b01c63a3c5f18bf1174e2d045d4859d226a17a42f58b2e8b0b162c2258589037a2bbc2898509108a131c038825117a2085418791cb03021d142c286f114230da450886b08b0b038c5f68b5b00620544603859d0b0a44d46e084331b75290e3368a4314c2159c5204b419b5a34c46f18cfd1b9208b45a04c6f980e31b62ce89f9137615ec4f24c6b859625425dbce49176e3732528c08514a131a637881110112453c1c7817e97df055c5b88dd91bc622145f7461d9cb2397c6f241d78c3a075c4814ae791b2485256bcad70ba22b9a27ac04d005a24041f284f481ab34546498ce302a20352633ca011cf62662631c66d13e2265c861896912aa188c7d14c07980e36b41ea8df29803314c600866f18b92aae4b48aab1355318676d8edd03c531366268c8d08ba324a626c46108c6390a61cd199036d2cde16b82d500f52ade02481b710bd0af6334917f16fe074c15e4a958de203f436b8c20865730e416591bf20390c9619289f9166e278a192cab7166e2a5217fccfd1a3619bc68a40558656015419241d580320bfc0ea8286989311742308c7f07a63222621d2c305920b0a611cdf9223e32025cec99b08b626624cfcb7d0cda29e44a782cb075e36e45ce8baf1aa6267c6dd4c118cda29e44a782cb075e028463941eb83d63ffa5aecabf0aa62b1a52dcfff03d609fc52d4947a01a19d24a2c6230c522512161c94712890a8e51882c3054619bc611439787320e5c13f832690870acc42140e186ca21aa06fc0df01c23772142d215050a30447ff44a389460e5a4d9c6250c4e26ca071c0e316b9308e0c4818519cd2f0e80481b68b7f31147c1409b813630c42df88e88317062c69e449f8892014c884849e831b34cc0c68dc289731c4c5e1401b803612e25f0c6cb0dc12f7674090ec970f118c63e4af79b8634cc6ca8b8719fd185630a86050512308c00c4a3fa352136a25cc111097208222bac0fd0221026e04d8c3115ed026e2ba8a3f1d96026a2baca3f0ae92f66038834e947f1b2c618809b03561c642dfc605147d0f9e2df913507ce2f825dbc66f1c8d173e2e78de6976b0f4c6d84b358d5a1aac449436d86da2cd22e7cd950b9e375210fc21f07ba36525a3cbb5030a2d1a5daccb9030632b2184c3091aed2cae1a08b2a96ab416417f81d505792d4638087448c270ab4309486b96a221ac1ec8db0897303bc25c409b9862026c57bc70100b12b9e63e8c970cde325256bcad719fd18e6248863895af34743378d188137026c3658c310de6058c4ab8a4f8c0e28fe37e805891332edc0c2818319511d66273845d13491cf66648cfb1aaa371c273873c8e9333fc2738dcc8c43248c49085c38a9e247217bc27923ad0b0e518818519c90a8e5188185199902fe1518cbd031634aa04dc09b186219b42b58e81017e0bac13d82c2853f4a7c6f340bf81360a7c3368e8121da1b2c61885c30e8a1bf446c8ef30c7e39bc31080bf092a0bda05fc0a90cda43b423380bf0e130b3463046218dfa18fc054866d21da1b2c3108ef51462169c55646218dfa18fc3ac45c3853e164a188c6b10dc20c4438442f798621bf431f8e8101522e045ee86cb11b239bc2b5866d14621b848d08165069e1504180831b08560bdc3a490c30456346464a8d8d038a2bda17bcc7d19fe17446e3429f81361b2c618866d22ce15ac74082e9013630c4365829f0366188214fc09b147e06c41e18e810ad619b46188899097e1b2c8b383770a4e2b9c10a87450dfa236437087090c7e39bc0b2880f060202a414f82f70b86))))) (q (q (q (ReplayFast.packedGroup 6 0x44c8028197021e21c405f86208227007c36e80c50a6e1b3c08982fe818b1b3c00f86dd0dfa182c30289130de214e433684c700e20c4428285071dcd007e29b86cf003e03143a281138de2244c8b940c58a6e007c06286090d9e45cc33685f8818b19b429b80110a721b3c00f830f098e017c076874517661bc48b9887702020db4310401f818a007c0898197a3760a0c37e8262822714dc3a2801f00220314367853b0de2244c802811324ca02fa089c53700221882087c61d14620a8c027c59d2241007e06286cf0a6e007c8dd8745011200e200fc5370e8a007c062804f021e144408990050939044e08787210022013c00f81131802104400a41138c120da2087c011003e14dc027819f0c41007e1cb85370e8a1c8402786090a7614dc28780c50a7200442cb801f021e40145848eb0803f40140898c1b003e1c240cb4113a00a2d1c31040e384a205ea062c3970a6e1d141b3853705f2013c30486cf0a72004431080c50226038c0cf836516fa169c62489aa822714ec288847f24f50316008853706ce1c8417c8845009e188443986fb050a182436785050a1e03141b2825103e20052062c48309220d8c5ef84e9018a044a1b1c66d06c60d844418a4920fa41ca241c89306c220e21b3c28506ce0e621d6c49d012a12840268a0a86cf1bec390853705f22114142804f0c1200440bd862106ce067c28883ad08ff185c307849a86cf00440bd86cf06ce4b9c0e18aac86cf0d9c2828561072600441bb8eb12412246c1e58ed5090618ac5be441185ce15f2142c537050a0e3c3a2428584c614ec29b82f9009e182400880fd02f61884142927b033d0a16287801102f603f4390853b0a6e013c30485390a16188400f849909220a1491d83cd133d007e00f8b4710c248543ac889885f314dc02780110e8a1c842cb89a318da22bc104c3dd1bb1013e02783968133128c0bd809905f107c61d892c0809f19b429c830f03e2013c0088263071a05ea0f8c66d0d9e14e410486a50d5a1aac26384bf00be03b40f8850f11250826027866d0a6e14e426380ed0e8a004429b838d0e4208241d6c6f106d314ec93d420987960caa027c0110cda14dc29c804f0412131c25f807100be03b4422817b22063bac1b283ff0b1244a43948ed5071e0da430780051d9e40746218b530ba22e221b4c01102f619b41b285890e521bec1b491030a6e1b3c0888eb1120613a41d6841086cf0e8c93f420984c619b405387210df60044027866d0d9e21cc25f8367041207c630b860f03e22cd21b3c66d097e013c282850f08fa121c4498b350c3e0d9c1c98249183a0f3441c43ad92a231ac60383ad198d10464918925125e159c603432b90721882104c53b0a6e188493d8b6c8037170c49140118022006c18e85370b81006e29b801b200a004400d820905fd0c5e2a789aa841319b4053c0ed21d9006e29b8317014e004436e832b00362bbc7ab85850dba08243a2810f18da1bc4758861c8037022436e86db0a720d943a2817f0de2006a195c0110dba08243a286f10dfa0a0c054910b11ca3ac40db4317814e004417fc6dd0e8a2b9c18b40a78cda00443a286db0dba112c37889130dfa181430584c7097e01c42c584a50a0e0c42008c5370e8a029c37889130bae004205ec6050df9004600880a70cda02f429c830f200a0cac46c921513462d345ac873c814f029c131c5370e8907c628884a4814f14dc05e8011014e07c423f90af01d206da0f8c721017a401430a8011014e06041958b6905fd04862ce8bc516e1029e05e80a7152a28a2053c0bd200a185405e80110b1a142c28685050b16158437d83e702420e4405489a3014e01c42088023242a07c459f82c3064d0486008853b0a72143c285850d0a0a162c05e818109ee098c30889a30241098e3788263080e1ac42e4801f21e63802090cb69146e2dcc33e83dd169219e46818d5b1c0a37ec21990f50a92048233ecd2f19f6373c5cb8dda8cf30f745a48d5b19a202147d8462b8b4e19b44fc89432186077230ac66d017a112c187447f82c63ddc1c880b0817b14dc3a280bd0cda1b3c23f85f98b6216cc8398545218615242aa89a88baf1b3c8b9447f8de245ca05ec53701790cae2c5849d0a2206da18bcad7176d02f605e8396857b0524599423b875248242e492151346389c64585d11a1d038e74791270a4902f62eb8011065606e409c813b0a12144c07180470cda0af406380c3017a16245c2884511ee1bc437d86b10a7222ec03d823b062e00641b3847f18222df2195c74501c606b42eb8011030217e406380c30e42011c08986fb0de214e436b86150c563e5c1b086b106563a3c5b8889c8c570e3c7cb461588fe0d8c1e445f9830219b408a8b810e420bfe63682ff115e00c41ee8bee8baf038c2c581b3057b19b408a8c0e81c700440c083e70e8a038c0db8ab70a261424288813b0e421bc443b86b106c21bec1e482bd18da175c4d182c28baf0d843788a4d0c2a2d52071c7450df61bc4336801107ce15842c6858b0a0a1434285850f0a7214ec4d184bf01c618ac5fe82c31d61104637885b105862922071cb73146e038c12d8a4d003e101c308862b08222e9c4248c76803f2fc400f8a5a8aeb20ac41a8e630f8e4a741ef867d13150b0e1b086f1073a0ddc1c9920912360f242e484831c1a251452f86750ce2) (q (ReplayFast.packedGroup 6 0xb9e8d2896285c32a340d5915885bb0bc41bc8a24858701643818fd50c6e0b0c4d0891915822aec5578a4b0c8a4a2c2588edd14d10b0e02c87030c6e3f5416189ef05b7152c4da42c385860b6c2a589a685b72c8456e82a314a90b0e1d286c10ada1c2c42987b90586152c49c8d6d12ed0b0e4d489eb05462502155c6ef14c90aa62d28e34854f0fe402c42a58c621b1a13dc59d04f509462ce82508497092c016429b8b4a38da136c59d04d909ee2d285a71ca509c622987fd248109b62d28e5c84c71aec91542518b4a387a11dc5a51c4108d66888df3060e3612100c0ed2261007e1008557003d08065798555163507de00283fb11862f3a0ebc95f0a96259a0c8ca99136105fe47982c70243152c4a0411d800a118c22e8b5e81d7233413640e38b4e048206ac005087210b462540c396620fcc57540bd8c1e181c33f40b99e6e4552051c7211021026616d82dd00f5025616f82e100f5024605e871880b70f0c7ab404d837a0d940db4039807240fc13140498742498a023c049036d00e600889f50a6e004483c401f8a9a2c32008c01f0c0e016480f801f054a004429c80590cda4b2401c86dd09ee14dc17b805b01fa0b9407a82ad018e0054356804717660c9c35c862107622e3a023c01f054a004429c853b00b219b42d885b3259200e436e84f70a6e0bdc02d80fd05ca03d4156804d016a309455880050d5a20f41c98b61215e0244023405b8b6616d421189a3000a0fc47c4803518aa30545af8c47045a055c231800f00b502462d3845d1545013660a83d31865011e00283f11f1231545b28bc11ff62eaa01ccc57000a0fc434f85b10a7202e407a890d15a9007e29b809104c64a54048801104c61bc429c86cf003e1414287858b1d62038c6c380390cd20cac07580b90df618e201cc6f10cda0b9413d886f1072307200fc2630a761b3c29c80910de20a94008866d003e19a401c804701d60a9c15580b9018e2c4c37d916306d2125c29286af09b2075a01cc669012a12741d684a1009a107c59b8acd07260d84247401f80220bdc36782630de214ec4ab82a50cda2f94172827b07221bf436e8039003e18840e18aaa807314ec00882a504c61bc404886cf12ae0bdc3368be505ca0e3c13d86fd0dba3b5404c8271092e21141c88377018600e405183c90371028e90a866d0a1206b435882ed014629e44a78c63173a12c47d286c312ed028e5fd80a3189a167463140a39596047204cc49d0a2202640bd84130c4102661e48410812314dc00882f704c6035428680910de21634285850f0a0a0a9429c872101723ac407186fd15ce1814305860d13461c641f78b4706c2217c04c40918a6e035413186f1054a00441bb817f04f609e41c8838f04ea1bf436e85390a763b542038eb10a1a45cc285850f0a0a158433684f70b2e06040c889a301220a4416a8ab1014502464a8809107ce059c6338ff7158902465588091208e19aa0c8c483079105fe00882f704c619b400884f7054a0354287850d0de245cc29c82e5052205fc75881911daa1bec20389450a163e7452f86dd0a0a15840fb820104a208ec1c94201832245cc1628377134608ec33a8b9b07a615d20c8c235188105fe05c82f713462dd410040d58a6e098c008866d01aa1c8447190ef0df9035636782630de214ec4ab853900220a9417b80d504ea3ffc20389a318da324c72185d11a29035629d82a504c6004436786f112ae0bdc23f86fb0a7219b4172829103220e3414d82352386482428484d91d1e462c011817f1cee104c06a429b84c6064400882a50d9e1bc429d895705ee11fc36e86fb0a720c9c0fb823b8d5e08ea0fbc6af0cda0b94378829b055246d41f589a318da0b0a0c8c26300221b3c3788539032207dc5f48e8f17e1064613186cf054a0044378853b12ae0bdc23f83930dba14e476a840705ce12641b38c6d032223141cb419193460d9c63681911555126613186cf054a0044378853b12ae0bdc23f86dd0c260da41b2841306cd0b9e13186cf054a0044378853b12ae0bdc23f83930cda0b9436e86fb0a720efc173922121c203048da845907d6135c12889a318da31347258d631c8634545fd8fe488ff2b9c23f42e7837a0f9c8e585090bd22a8208ecd5f1a1e389c7f28e2a81ab0b9c4d18c4d09320352051c0a316f20f4c6fc84e7023912665f38bcd0923451c7da88ce8173011c05c448397760a6c552845888ff16e423289aa8823162c20844658b4e167472c42a5802219b42258fee85370a94157861e852b1edc14a829b1989080668c8a770402352a051cc8b19ae343c0518d408623021418841d383a629d2209c7e110a2063c3c3405b808a1cdc02d87710fb6104a10ec227045a087475d8d6e88270f8c7f08412850703fc141441195de127200fc36d003d0456244811486db0db44fc857f13c90e5e4d18d63030e38ba1b6c5690ae627ba1b3c597124a007c48f8917095a2b2459c42e790d215f41738a2686c7035c3ec431181ca230217fc0dd21e90be631b8a3a8547189c5384285820a1fd2141c14b103503d658480f4845310f460141f584522e7a0f7c23703dd07c622a88d0833f189c2324001829e00020cec58b0cc1065e06e81f482270e9c2d7410f8dea2642062cdc31ab206746f2401f924624bc2b389248023098c29b801f0dba244c3788011018a) (ReplayFast.packedGroup 6 0xe348e88955064a1c1c185885712861e744038629059219d41d78ec90156129c75e82e1230e2a5a153c85d13ea27e4322812b13b225a419289e5054e1b043838853099e1bac4c082ef10fe27c2153c2a7128504ae4fc899705be217416c83a513b21b04192870b10a61ee409589431ada260216cc99712d20bc416f885d13f2276436086eb074a48742fe840512aa197419289e50e16133c42981330f7227c480b89430e4e0b6431a42df932e21744ec89f9030227d418b832513ca133c52682df12850c5e4fc89f50c8a276436083250e0e214c3dc8969132e21744f284cf10aa0e9454386010fda487456d901714ba0bc4375813313e218ec3d588570fba22144408181135626048718f5d05a20b3c8479135095e067a185c38b023d0b76251870083a71a7c26c40eb85e6496c19c4099836a12240dc405da07e27d2023c0470132163c075801707860f1402e89d9137626044cb895507ae27ca02ec017078a1c9402e8395222e074c015856b21c9074e26981d281d7026404d89f48133016481f89d90132272c265805913f2011c2b0818113ea0b744a182df01d6265a16fc6c10c8a1c1c42987b910aa1fb412083a5120e0a8c425835f15b605c216ec0470132016416f89f913b21b042b089f50c8a1c1c42989cb09960e945268969017b1af416e409980b240fc02c89d913f2011c2b08527017a250c04c80eb85c20a9a04cc9f513f21914360870710ae201c4a18629059a19d4774843d10a61ee44cb8241074a241c425835f061623f404c40bd93f2276402c89f50c8a1b0402385610e0e214c3dc88550f5614f429f888724ea3f54526899706ee25a41d2883b150e255411e8b370b2249140fc8c4f130102861c78f7481331b04383885510a61fb43dc8f190a062afc34c9018808f011c04d8095917e27d2023c5270142276419289e5012a011c740856b139615444fb903f13f21b044fa82e90c8a39dc78781291dfd011e293853f0a7a011c81f89f90d820b144fa86451e1e215c42a879d0fda3c6409481b9036e39dc1ce80ab05ca25547c182de808f27e43608887058a06044fb80bd008e02644a18a3512aa18c4956823f0ca60ebc42b86870d1603aa05ec9f913ee133c360888511020b140c089f50c8a1894944885710aa201c3f686751e321404072842f0252052c0dc81b7226a0864850409593b227940508167012a3a042b589cb176602f42a8903f13ed02f64fc86c113ea0bac2a889f7017a0b7e7ea838f132d02560b389d913ca133c4fc86c1064a221c05082c5030214fc29e82df012a02644a18955255a08fc32983af10ae214c7768547207e17c42fd8a3501d50b7e0b389d913ca133c4fc86c1064a02841628527030211344fa89f70c8a189494485f70aa62154429882b0fda3bb433a86731e32151c21e814b08a61dfa023c2df012a2ac40234209915a3842050c0a11396080618b89e4817b19141d28a5d1db625a442987b91d6a250c8cd83910dba0152050c53f0a76016437880a10e4e18dc1048817017a1b6c5e186850cfe122c100420983b6196c33f40a180b2028419289f51bca0b348328942814314ec29386dd13f2276419289f513ca19143608f0f10aa1fb478c8129036e029c80285070142082229dc0590a76113637b89f913b21b040b384dd0a4e06044fa8645064a279438384cf0bee2154429882b0fda3bb478c85010a8e10242f8844d08a611444dd855f24d21e2c4aa87792426052c5c8453b8c6e0fe439386850cfe196c32e82010a762fe41e481bc8a772fe402641d38b8e017436681d31d7114e660681ba843b1b3421241f583ea08746be82231b5d11fe23f8ded07ba36d2104c2091c05141e63c83dd19050e5e2cc83968a0b2c0431b88d4843b08ac10e44f1920213c226cc6ad0d562a0a26bc14714da2f6426344a580ee01bc26244a190461b9224dc37b21651266040808518c9123e47a91488907196c31a87d088ff0f6c1ec8dac87df0fbc5d88d27032a3482208c0fb229647e2203c7af1b6e0f446e143fb8cf61ca21f7c1870306350a1f5ca5112a643c21f3c8a91f210eb695184e109c634221cbc5a51bbd06464d181908553167415443738d820da6361897c865703c47dd42c38b4a0b0a189c5a719210b0e2d38e2c823f047c30387030d561ab4352869f15061d120bfc5a518b5047e08f89f900b2047c0bf8fd50e0618dc4a182c3151a0a9a161c11f00b2059c16189e513b20b9e32284cf1e1e15dc4298eed0a8e11444d542c38e0618dc4fa417f9faa0fe40bf42a793ea25a4128d1a7130105fe4cb89f913ea26ac1518942823f01648ad86f10586047c15387030c7e05fc136825104f60da453682e7151a48dc8dc8fbf0056009c76884db0db20c4a173c32b05cd05fe381863f0c1a1654170817f06560d9c4ea417f9ee60e5c90182e5203a075c0bf83731b650e5e0d591bb0b4e075c1b98c851c32342c70785d107aa384c5858db286e70b9c1c285551271047e3818fd50c6e0e5c08f85a506d1047e38186370c1a456c2c883ad151a39cc4848373036613bc27882fd00a6047c536889a86d309441928368875b05d40b987030c6e16440d581a922b2411401689011e7e13c444d8a6d11490e5e38186371faa15bc2ca82510b4a0da61ed83d904f6377c4118e0886cf24f44bd8963234e2742195c5291d41))) (q (q (ReplayFast.packedGroup 6 0x140454299800a239204bc005012d0a360029190851700147554111800a0442143c005092d09f60028fce84cb001428e4261800a401a12ec0051f9908ce0028eb684470014758420b800a187a0fbc0050d6107ce17a837483df0ebc80a41e9875626220edc0050de612e20e9d04506dd071e00286f51d5623fa0bfcef5203905f61d28974823b3b6c387836881eb001407a40fd87de06245d88d2081eb475c13e84ae81c71ad43cf40db9db23be436189848173194c05c40d58a4e0e5a061c4830d0902de1d38f10816b48e48d6400d8c920032058c37b109502b6360831680fb198c105406d807e12a201ec233151d007e3768b18802b0564220401388621ffa007c42b00f900361d08ec48013250c1bd8996800f03cc225817c800b0014303870300b100162d985b5001200e49498007001a001430b82f7149e1b7406d80d5001e137402c80fd207e1c841728acf03b616446298b63183231747ed87e8801f00e43a28e810ad603f481f82ea800f004c003872700b1001e0048039001e112c00a81630a8213742d985b52526004c06a86dd000a0fc430385b721da0c3c053807101a6171c02c80fd2316088c00285b10b6641cc86181c5000e00f200ac013002a1c9c2b44015801200e400788e717b9003e303860f0d02003c2d985b5001200e49498a4f0dba41cc00a801f09ba02b408e80b700da001460f92da815b002452786dd20e6181c3078681007216c42d990c3200a016407a87210b22038a00fc16320e6181c3078681000a0fc47c485b30b6a4a4c2db8e810ad6007c5d980fd25ce462c11180b1023a01b42d392db038a23ac5af406d8b6216cc5518aea802b002452786dd20e6181c3078681001e00141f885b30b6a00e494985b711ce15ac00a811d016e007c07e918b00da16ec27388ed03ed007e394809b003d0056004803911ce293c36e90730c0e183c34087450e42401400a80f50b22076c84580b4803f007c0568b10816b30545f98c190cde0d7a009c01320c502b600285b1018501b60a881571715004e2d985b5001200e494986dd04ba00141f885b109e601b448689fa80130024171400d8b8e02d43e6400983a605fc0f485e90b36181c0068703001217841d680130bae0e6414540138d3e16c4146801304ca19ec2504013851a0f6c0f74009a17217a40f4817f015a004c00480f10c0e0034381800f0b6216cc2db91cf038e3dfc8278bdb03e6169461483db17fd07ce2d981f313e5071e00980090d6e166c30c86ad0b62181c1948287038e098411c83fb0cf60ba41d6829907820d344b5400d84ba003481f859b0b6217841d68545069a15244f3400d8656166c2f083ad0732003418d82ba87331a7c079823907f619ec17484bf242e24a215dc3ad0c0e183c30c85b30b6e0a248278399186e0aec80e84e10e4a00541d7857e89c31a7c39484bf206624a21d6c5a518b10a664e385450b5509862cd85b1139627c44ec834d0b5505fe0bf83ac83df00142d88b571792098461541e98b36181c2e185af0b6e170407e81ef0b3600141f885b1001e169414c8b95177e31645e984e701f607a42de88f124d9003630c860720ce00320f9c005006a07cc35b8beb09c23d322d7c59b0e8a244c39385ae8bd341dc2cd85e1800a16c490c89ca8baf00141f886070b6e08dc8c545af800a16c42d990c30b5d17460d89030875b166c00283f11732272a0e3c00f000a0fc46158b8d17922e841d68227038d16be4208c58844716bc9718223178d171e022803f16f5074e352860703a62cf42e1c7030e8917062cd87448b5f4b8c5f945998cd218f22c4c6372055160638983ce8aff169461a457d9c6616a471b457783563b2a2bac489097d087e10f894c804f23646b540238046009c93880a48adf01c403a90828023004404d456991ce1d1220fc41f111d0dd6448837486df0dbc0ba802c821f05cc08790d68abf0d941c9454d8d9e1bfc01c86e28a770a0c6ae4295852a370c6ca829d1999143667c8da9060e35c2283c52300a613ba0e8c1d12421136e2868bd6824b1b3c8298a330249136682988a089973d2c75383c8872b3e542d083948003010400044af81de0abc8ec430587561b0c47090288607014c2914137860a33c41818d00824f16a4073410f8a6e1344367893302ea043a092c127024a3ddc09b448ba08a2a12226c443098910160388a7a87db05942a043d787260fe219cc38f06710be6393865705f10e562d48e1a81730edc05c926286bf0d7c2bd857715f10d7e57f858116410ce691d904512050c5e36286c915510c2e1d3864f1e210bbe26d8fc707da1782170c66322710b7e33182be85b30e9453742c98fe2484a105c20b23a5079e0ae90088257132c37782f10d7a30b204ac1f903cd005e09580170b1e199404a9043132d02562c7928d0b1e02544c082c913e62e0c1e2895505961f0423842c98cca1b4490b82d912a9005e095801707860b2442e40479f3627da00bc9bb13b204ac4cb804705c227cc16f801685c304ac32c885d0e460be2023c99713762764095804713e60b7c164805885bf0f144aa83d71301011e4fa89970256011c32f86d105be0f144aa82d90dbe1c8409542d985b227da16fc12b18623cf216cc3a10f790b2639082a78d960242095c12b207e2172095c12b10ba27e44ec86c1110e011c4fa8645054e) (ReplayFast.packedGroup 6 0x1fc0708751119e0a4407b87470eb622dc67f808d163a00ec2c0840681ef2c5449140e18d3a2b6488688b71b9a1d7c67f40d380422494047801d005200846058969002e13dc0698cff065e34cc2f685090a26370c1d481f681a720743af85cb053e27c2047c021181637842d2808f1a66034c0708de509f6005c0a7828d19fd0386069808f1a6637842d28159003a00a401081ab0352333406b81c90ef22b6445b8cff011a101a069cde1019716940108924811f37842d2801d0052008460585ed011e370c27b8969075209946ea8431124a37842d280210342333406b80148193039406b8ddd02a6333200ec3010052007403b8d33021203247af8de50b3a050401c8db70e0229aa064c02900ee34cc4538cff1bc21694271808f1142272a047c01715d101de6e18029114e33fc01080f900ee20cc85f84f7066a10140a38d9511ea05946f0880d0b4a21ec6ea8dcd0bb2219203bccff02a200a401087650ec62b643bb8fc9172213742718ddd1bc20594225854100e700e4203401d80520c044538cff02a200842f68d33003a37940d580730eca1d8c56c87771f922e4426e84e31bba37842258165124a15042ab80390e0224b2039c021060200a42f68d33073a229c67f833f1812301441990bf0d9201cc26f84e3250e37843e2816507be284c1844073805200844538cff0bda34cc0a3883309ee00746f281ab02a224847e4875d15b21de45c88ddd2312333406b81c90b4a37840b28a131bce35dc4148dd509022d0a00ec0290bda34cc4538cff0042302c2028147003a20cc27b84fb09fe37846ea81650db64474509811121fe123c3a485cb053e009401584f51399007601485ed1a6633fc0a887630eee128400e806f80de3332014c02902460c04435855f20ca25ca014c12310d63b2c091886b06ca36c40ab8021034e068c0d58ccd1a663794250859d0eee1de456c88b719fe00a44c081ab1d063f9c0d18d3306ca0ccc6ca8a85042d00a63a783c90522233c6098c7c8043070c03b8c7d005206040108a9b169601cc699818f1bca46246ee8045011e034c020818d0a8a11840658cff01923c6c53f875d08ce22dc47c830108090326010818d01922d2a065cc7d231237742308073008a023c081808d23be20740bb8db709aa35dc0ed80cb04363e3c6ca40cb8e762124401825f07121e82064cde7044e08846bb8b3b1b2901de0109005169500a60108d33031e379454d8029031901ce017806fa00a31f2022c43b085e10d46f08dd51b9a12542858da6804306040108de5032606240ca8ccd1ab2370c0848b25011e03840bb40218ad2011428d86e300420a4a022c02103020512014c57710d500862b481810052008407b8101021235640c28187199a370c0698073091212546ee8dd5008a032c818814319fe378403b806f01920ad410f89ff09ba0ffc93b40cb9816146c1304073821235640c28ccd020233fc086810b01ee008401485691bc2060460580cb00e601bc0768ddd0b5210ec0a184f70a362b8c26e92771492100a2b4c18110fa15a2069c0d301ca032c2448ddc8ad3057c0c08de50312235c6ac45458296054469988b319fd022e60580f1011512862ce8362870f128469c4385870a0e1c4b8452d80724a4228ec6670e311416230817089d3138c296412b810a03e43bb87790e9e1d8c3b78ad9219e20cc0b588b71f921b2409541cd9d12073445c91388937126c529412f81fe0cd4097406d80fe00fc06e802f00da44d204bc09702f1139e240876088e305ec05f428d8d9e28cc1468734870309840a242e989a20ba202dc6cb0e42016c4929167132e0e0480e88bf11d23a0c4fa8605130227cc16586ff06ee11c2024c3a10b7e012202dc721124a016c00b43818b1a005a1acc2c70aa60e248f9422585460892182c0b51a7d019e871834105a20c1487a8a80808f162c2748561008e27944fa89f1160a0e9494e88570b5a019c1ac86bb09ce49344a18a4d12d10d6631185ad160a0e044dd83a5253a215c37784530c060e9494e88531dda272c266854709e60d621c0c5ad074a4a7442b8b050a6e139c92686f105c61b3c4a188a1149a1412127c62308ee49442048f9d20dd019e1d2929d10a61cc412789f706fa019a127c6b313ed02f626481f6808f279405e804713ea0d441d2929d10ae293446c915b0012093c4a140bd93ea25a41c0914d253a214c28e80bd1395147637886cf0a6e0b8c45085058466244490040bd899a02f4279c6c313010e061d2929d10a60e044fb44e98b1a27e2273c45108a62b4a112c6450c520dec12080b1059a3ad413483df0cea089421e8157032d13863dc8731145e012226dc7211ec1132e26886cf0a6e22840fb85230632414a25cc3a515c912be79e81b11d0512a64fc854b13dd093e3cb824104d20764849424b849e092a0a7c14f01f244ec41944a189fa13ec6ff449783de2a4c4ac43ef909a268207ec3ef032a03f215bca4114ad0ace15b82b2800b00142f94483800a132a220c00509b5079e00281e687f7001428243db800a30821e0c00523b10eb60028842873300145d64397800a40221bac00523d90dbe0028bd6856700141594369800a48ba1afc00514390d360028870850300141404329800a1e9218dc00511050c5e00284e885d3001441b403b800a00ea171c00511550aee00291728117)) (q (ReplayFast.packedGroup 6 0x196469874f0eee302c03f8065036237940478db1050a024c6f081590b420d8a049c101232646640fb408f8e9e1ddc0ab84a080cb01fc469874f0eee059c06b80ab0376048c08081810282143c0328de080ff234c67f81510ea61d6c8fc830100e200a44108db104de35dc5228e8880e3234c3a887410ea61d6c04280ab005206046ca901d05720f1403f8cff02a203ec8fc871702d605b418083791b6e01c469981b1104237946d885630b42159c1a08de100722a72038c18119fe05443a9875b23f21d443a080fb02d60de47de86bd02da13343b38c09180a42fc19b80710f4d01fe055901d0572365446987510e821d4c3c2808501ae060403f8db100ea0c5418e8301063e36dc6bb8f81011e34cc07f837b02d5023e0c08c0b209a06c427b8265053237946ea8de10b4210c400a407f9b2a02ac80e82b911a61d4c3b381670302055c1ec87171b6e01e469981b10202302c1368c3907b501e6199806c80eb0584014834e80e31d443a087530eb606046048c0519fe054407d8fbd23f209bc0b5816d099a0de4943839f23c101b60a58f92808713ec2cf80e6805301b46ac8043067e00a2036c075008601c403c818100fe33340ab806d0982119c2408de50b3a053a036c0d702ae086403880791bba023c036809308ce3e443a78777172101b60368c7c812737740ab808501520294012842109ee024c69985190a2237946f08a6721f2231c298409381ae03fc844876907b23f4c6db827f1aed023e21a8dcd00a6236402c407f80ea28f46ee900518fa010c10c8181011e168c6f281af00fd023e8028157147a31f406f802f1bba0724442877b126e379a03fcd33008a3fea03ac07f18fa0374017801d0086055c6ac8dd5043201c403c818100ea33340478ddd0982119c7c88753039e379a03ac07f18fa00746ac80810086055c6ea80751a66066c1e98de50366370a03ac043067e01d2047cb91115243da03fc07100b241940544075835a048a021c1811b6201fc0478ddd01ca023411b8d77006601c403c807511ea3654021821918162d6489a815902a2378467f87d31b9a0a7c2e58b92811f01fc03c906b1b6201fc045807100f206042638467046e0a7c04680711bce0864336865b0cee453c0868f6d1ab233347c887530f9e17ba045caf52022196c045408d9bce10f421c84331bba37346ea8af520220f94061407f9b6208dc6bb803300e201e403a88f51b2a010c6f38c7d00fe02340498de5036206ac0d98d331ab23334097843d087e10e42198ddd1bc237346ea850b011d04be06e821900e201e43978ffb0e9e37745a284670981031663e80811aee36dc12f90b50e8e1d0c3c2876f1fd63e02049cdb118fa037411b8d77006601c403c807511ea36540218de70432060460580931bc2031421c84331b9a37543e983e519fe00746ac840101f63b542ce92230d4103160c082191b6201c403c807511ea365402182371aee00cc63e80dd00fe02342ce9134811b302c02b814b02b205446998de119fe06c42f681ad02021f4c6f28d59209a3f0c6668dcd09ee37542e7818708ea2bb420a407f98fa037411b8d77006601c403c807511ea36540e580431bce08640c08c0b1b8601fc6668177011a34cc0d781a11bca356404080931bc204d4097815119fe1f4c6e6829f030e1d1c3a187850ede0784180889f09ba3fc40624135887a10e42198ddd1b9a375424283e50a22445a097c07f199a03746ca80430e5e44d439f85a3074e081c6ee8a3d0b9d024e0ac843f0b4244d2046c181043201c403c807511ea08dc6bb8d95039600cc63e8dc300fe333406e8de702960cd40468de121b61da409a812f09f635640d48de4811b052c0948dc318fa03746f3807100f201d447a8d95046e08640468af709ba101c01c83ec811b35dc019804318161f4c6e684391e361cdc3b48e8b025e024c6ac808d04bd05de6e18c7d01ba08dc6bb803300e201e403a88f51b2a072c0218de70432060460581771a66052c19a82030e7e1e44397876b087e10e485f8de11b9a1f4c67f417783020864038807900ea23d411b8d771b2a072c0198c7d1b8601fc6668c0b034235640bb815902a2378467f87d3020237340c387470f1e08147e185ce830f31f404080dd221905de0c0821900e201e403a88f5046e35dc6ca81cb0066370c03f8ccd035e379406e8de702ee1dec0e485a10b4637846ee913121da28f423380c70e3a177c6ea85cf0f2615b453e417780861e3c39d81cf040a10fc6ea85cd084a378203fc0dd1b2a010c6f3807f053a412c3a9878f2016081419a85cd0b9e34cc2128de102b2232a0aaccff0856112c22384431bc2373493b8dd502aa0f8c23a84f9081e3fe43ea40c59ab23794062854302d9053e06b83e706c5051638f90ae828700840e4410d81ba035c63e8f6d199904260a8831081c3119c87840d3822247c204fc0df010211847d6809e811f12046d340778eee1de43b18ad910660a3c7e4401d8042007404780d30b3a37947af8d3301c2245c0d5807681c3034c5ac859d1bca462466680d7011e3d7c699844b005205940108c0b01c206ac6e183a9044615041a586db09ba00ec0fb825d1bce33fc57b84d31b9a10e415e9107044e03de0e68d7681c3034c5ac80e1065631f2070c02101a62d642ce8de52312333406b808f1ebe34cc00e80291816) (ReplayFast.packedGroup 6 0x3c6ee815302c6059467f8db1007e14cc6e18a3d106606cc6ea84ff1bc900fe67f8db10eca1d8c56c8777007e037463e808b008a35643a48fbc808b00ac66681a7024500fe0058d33005633341e98fa71b86069c6ac400f801634cc0a5818101ca003c67f803f0f0620ca01fc00b1a66003c67f80e50056333402281a71b860f4c6d88165007e37940a5818109fe37540a1844500ed011601f8de5001634cc0078cff01f203940c08d5920a21a8486c884f21ea13746ea84f7088a0fb41a08db0807f002c699800f19fe03e4072814b008200ac6668029030206a40d980451ab2370c7d386a107a6436487a877d09ba36c419a84f71d0205946ca8de70e66095407b400f81ca002c699802b199a003c6f281a91ab200cc87a400f807a058c0058d33029606040078c7d05fe05c427b845f148e3732007c00b1a6600ac666802901d22dbc39984491baa373427f91130e720a0a005c02b199a00a40c081af1bca00fc67f815b00ca03240a98ddd0b46002c0748b6f0e6610ac2248dd51b9a11ac1f1845d15e212dc3bf829f0fce055c3e48db1063e003a005c02b199a06bc6f281a11ab206b401f8cff00ca056c01481531bba168c2a180c91b8606046058c7d0a0a118404f805702ae1e340058db10e8e1d0c3a687d30f921dbc3f588011b9a05bc25b855d07a20fdc1ab846f08d21ba2032cde1005633340d78de50b4200fc67f8145002d00fe0158ccd007e039406e8ddd18fa021c8b7403f807e00ac6668151035e37940d680290302072409185a10b4605746f081531bb900fe0158ccd034235643bc8ad901ce00ac66681af1bca06b4014815f02a637742d18073002d00ae015803d803a3562019c4f7002d00ae08480df1a6603fc0a58167015606dc06180a900ca0a4404280d7007e00a40c08c0b007a1dcc3ba87410ece1d543bc828300da02cc0e484f7005636c40b0831f062a0c746bb8033014a36548cb821500fe0f246d18eb909d61502015c46709ee00a419f833310d63654190820f1aee00ac7e9842b081601d201ec1090602059c05580df036e158469980ff0296030c1ce80a900ca0a4404280d7007e0604528816b06a201e40e4803d1f323e4416084f70d92133c3a982f30ece1e141e48713011a36c443583d906860c840478d76811b302c119830100520c7c18a831d1aee07dc6db837b1f02365410a807f09d628fa01ec18101be34cc0a580d700f2072403280ff010a05ac121835102120c040b380ab036e030c1ce80a90522302c32a810d1b620c7c18a831d1aee36dc1bd835506fa04ac1e487130e2a163411981f7007a0a0c36487ad11be0234062403d805205840c0876b0eca1e2434e8f810936365463e8215007a28fc07884eb16cd04ae18e870113110436032865502120c0406f8d3301fe030c1ce80a903020cfc1ec886b064212f40a6824306661484794407980ca037c69980ff010a06040b582430212052c061839d0152035c01f87770efa1d3c3b180b3050601b432a82f300f21b2432a8db10f5a0c7c05280331aed042605480c302120f0c0148d51094621aa03cc06d05e601e41ec8ecd188a498a084c0c301be34cc0b380ab036e043407f80650522021406b81810b22119c7c881090ea104360b380ab01be06dc69980ff018601941488085030213dc2c682830eca04263a0816b06a20f2206fc0c3036245d46f240c38152059c05581bb036a01946e1829d1b2a0a44014904d0b1a083c12b849681530194042818119fe054407d80a91a66030c3ab85650ede37940b581b124d5030e0548d3319fe03ec0a880d7005206047de91f909ba0c040618f9101be1d3c0d888210eee379443581c9021216846ee8de102aa057c01c8540818733fc0a891f906023ef426e80a91a66035c0c080c30392037c0d88de5021211d42d08ddd1baa3784221815f06a5037e01488210245030e2338cff1f7a13740b380a91a6602ac061839d0376037c2368ddd21f6039e7c58de081bf14642c88da7095e109c93b40c38302021467f80fb0eee1dbc0b680a91a66370c0d885431bc902a667f80fb02a200c40b38065010a035c01f80ab0302301409481b5073a02a43bb87790efa1d3c3b1876f15b202cc141806d02d61954364812b05e6029412188dd0f5902a667f80fb02a2021406b8181039201c43a98773016605ac0b680a90eca2b642a48fbc81530194121865502ce02ac09481b5073a03ec0a88031010a035c01f8181050601b436482f31656033c3ae80a51d9a1eb43cd83d912dd029627b846703f607fc78d872d0856102c1f0807588423752038ccff02a206043ad87671f7a47e4141806d09ba14a4180834109ee37846d88165028e1502032c167015606046048c0511a61d4c3a8875b0ece1d0403881f900ca34cc0da814b050601b41ce86c900ea33fc7de91f91512294203ac0751b62234c3a8869d00e20f646db8093097a35dc0328d3303021d4c3b3806d065a0a0c3648167015606d41ce81b70ac203fc0a58741010a035c01f871714a205ac1a084cf011d024e190822f04b609fc85a8c7c811f13dc3c28033048a1cec1ad852b0f7637843f68a470a0210b46e640758302234c0328d3301fe052c3a787510e821a7406b803f00ea0c7c18e8d771b6e00cc24d8c7d1bce0234113872e80ff06046f090dd1baa16a46ee85d92319)))) (q (q (q (ReplayFast.packedGroup 6 0x38ba03bc5a1254901d6322894680e720ac9294071898620ac0ee406f83620d32036c64724a901963908be080c71b2c39086e280c31b2c39086de80bf0b1c4a4405d81aa16746ef405789ae1b92029c54b158500b631384b10592439a013c647089e12ac23c4025805a009c31f85371dc60094378839306320b8a013c5371dc600b40138597004a1bc436782e304660c6444b83930996124c20c848d0496082a016c53722b613446cb8ee300a622cc44a40278da600b438888d90a6e009a027c2c70015009e7718a59004d00b636987210121009601286d305d200b41b080910e420092016ce730e221c02012c6f105c62a3437886a3004a456c45088b30882009e2688506804b00b412c859708ae009417e8a8d09a21bc402e8ab90926142c10586fb004d00b617d82fd0d46165c268804f00ae00b40f88419114222cc276852280bb1bc4265405780c6017c03081c714c5013e17d82fd0c7639d41fe804590e600b2019c03f0042276400b8045132e0e8c004896913023d8c3d487b9155a0d72004c0450066466c0048943007e00844cb83a3002e27644c0812d05e61b246b687bb1e6e1eac3f6885b06760cfc182804f13f2160c8e08a3913ea0be44f9404f8de21b2c38d8a150ac2149c008850301a202f2022c981135600cc7b089430c662794228804513f21bb436580a302fe0b1c08989f305f2011e172800a808b00fc4f28033002e1c142ca8f61128600cc01f801713b200842bc8981025a01144b4838d016a353a022d1a700b900fe01982010e3e272a01ec33f233d00ce4d589e5006600de2a789ca806700dc4d580331376113c39089f9007a00fc80e8997076e279446488570c5a456c4f840338de200cc00b872113f20b8c35182ed007e4074268858b108a27cc19e8980807b00cc00b84d1007e407439089f913021b0c1dd8f0110aa1eac01e858b0d9e28cc14581291eba25a201ec9bb007a1c844fc803f203a26047808857100e3c4c4d5403f8066005c39089f9006e00fc4f9864b0d7e1c9c4fa8045137627946368453252e215c3f18807152e456c12789f0808b1c9c4fa8033002e1c844fc8037110e22144c08043132e0ecc42b885310b61e5c40387b90f8e00a47ea89428087031c2c583bf00a241140e9841916fd00fe01e8033110e005c2f1872118da27e44dd86510cc61b544d5878110ae40a44c04037806e1c844fc4037806e0e344b48981071e250c8d3803d8e4e27d201bc997006e250c3938241006606041bb89f500b627e43228ec7130100de4cb803306ee29343938721002e011c4b482f113ca27e41d281251142272c26686bd09e617d2019c03713ca2494393872113ea27e401e83770772265c5468032807b24941b689f907624a7442a87ab13ca221c4d5854f139600f455690031ef2260475189690d863d7417e91a71ec604a44a189d9146602842cb8b27079d00f649283b11356153c4e58451253a214c77682e70a8e276426486cf114214dc277915b11660c0a01bc9e50de224940b3817b1dd61c9c39089f513f20db41d8929d10a63bb401b82e713b21b3c08889ab08a2153c2a389cb099214dc277828b22b62ae4200403782f60e34019c38f12d209444a1402f855a0fea015c537013500a632283a5044a3ba2010c017124900764d4898d02d2247200dc31f045d002e005803c801f1d1c007876700d9003e3a3875b0682033a005c00f0016008400d400f801e037406b806e801f002c0108925001e378400e8163005613b46e68021001616745ac80291bca112c2ca802f013640fc1878b87143d00be010800b182d00a62ce8de5001e378400e8163005613b46e68029199a02140058545004213dc287850b1a66375407f81311f620f8c21687650a9623ea015c00f1bc2008400589cb16b2112c2a080390e02309a014c01d005237740078de1001615140108b590a0a272c63e84ed1e5a3734233843508ba1dfa014c00f1bc20084005844b22d6013c6f2401d804233fc07d8fbd0d421d5c3a7876f001e3784010800b16b216742258de522d6333404288d302d60a441d08351078e370a007c0cb001700f40158ccd0066377400e8c7d01ba00bc01487410d3a003c6f0800b1a66052c020818101fe02040b58a3d1baa10c427e90dd05fe1da42d08f1b1bca06cc8b584071b86111c1cf8de71b9a00dc12a822119fe35dc0498d9480670074014869d001e37840058d33005633340c080331ab21f5c093804309ee13f46f290d31ba900ce0078de1087616a400e8c7d01ba002c699802b199a06040d48de509f6005200ec00f1bc200746ee85a9006500760158ccd003a003c6f0800b1a6613f451e8dd4806700cc00ec03f0eda1fe40078de1001634cc0a58181003a35640938ddd0116373421b85a50a6100fe0158ccd01d2002c0228d328053002c699802b199a1d9401480e9007e01161418fbb1ab100fe0058d330ef2003c6f0814b005633340c084fd1baa28f46ee80e5228500a63bc8c7d01ba00a40078de1001634cc0a5802b199a06040e481230b4206cc6f2402998fa03743b28779001e37840058d33029600ac6668029030207242d08de5035206cc6ac8dc3080e01b4040839f03fa0112007c00f007e2d62022c19900e21dca01fc00f00563334014815302ca048c0158ccd03663f7a007c00b1a6600ac66680290302) (ReplayFast.packedGroup 6 0xb8c4db89b90aa201360368043838600ca014c03f0c520b3412d86450cda0604021885710a6216c3cb879d100e1ee43e3804d00a6023c42288790052263c4bc86f5234e02d44b0901d05ea0b8c11f82a1136e026c4dc408f807e014c026804310b61f1c42987b910ae201c3ce8797030218a41668645111a00a44cd86f5130a469c4b682f505c6273c4f4808f203a08fc150809b86b204c4036408f80a6010c42d87c710ae201c42987b90f2e2234014899b077e0302029c0530086215c40386451e46162c4d140538086216c3e38857100e214c3dc87971e6a4a6c014803d0bca191479184a70f3a00fc02991a7016e4074047898f12c21bd417a91d105c60e344dc89b70aa2270a047c0c71e1a12748c3861b081217540fc87b113322574057891b05c5014e021885b0f8e215c40388530f721e5c79a929b005200f42f285cd009a191479184a70f3a00fc1668979011e407411f82a10156461c02188570f2e1afc01e85e5030200fc31482cd130626042e4897f00a60322047c0c712ea260c8c38eef0f61013601f8629059a0eac1d7901d12f2024c4c2897f130225dc35f8052808700fc01e825b0cda4704047901d01360e944bc80c70b16024c4ba89850dea1ec445a80430d9e17941188acd05d6472402689831492145c8d8409b9df21914386808f203a470401f84f701362602047c645007e0ebc8e080db011721144bc406d93862114502403f807e4074036825b025619b438280330e5101b631482cd0ae201b476e8694807f00fc60e8e9510ae1e5c40388530f72216c3e3808f0dea0b34314806d1dda096c33686cf130200cc087833f06460ddc1c4838505ea0b8c04589d323b627b2087c70501ef1b3c966408f811e21b40148974807f18a401f808f12ea0dec120902108a625fa047c629059a1914814885710a6201c3dc806d1ada265a01fc3bf0cda096c05a80c10d7e18a416687050d9e03dc96683bf011e096c16686290cda02d406086bf01ee0e6c1298371070a014419f89110646043c4bf89890aa200fa07bc4670e0a00cc63680f6811f1b3c37a82f523660b8c04783770a5a0cfc191897f12f615444c440c1930a469c4b691b306ee0d1429640b5877e014412986d51c1a46d420e820d017a01140ba80c1016a0b7c7308afb0a5900f631482cd04b6078c038882f105a20ac4028eed0e62398c8e0803d028625d44bf92970af6114c34986890d7e151c735898502ce26243318a8d0bba256c3178982828700f431482cd03c620ac73191c1105e2054038864502860ec460e8145029b25f4919897e828b25e40498975130a1ec435f85d2828700f431482cd03c620ac73191c1105a1cc4630929d1df21a243608e6b00fe026e2b98143183a25e4049898480ff00cc4fb403d8c520b340f1807f1056398c80e83af160e20fc0fc87990c8a08fc15086950dd61a448ea8473238200f406d407f9056398c80e8b070d82050a01ecef712f100ee4ec814d0076278c39089d900fe00f406a8134807b19b480e82cb007a011a03fd03f13bd00ee01d89df207e019e03f89e0807719144c98067028a00ec4f0893f070625f2033c645132625940a082f1074a0de4033897c80c70e94120837b204500f659189650136136c031803d132501fe0a989a68077053c74f803b077e04d44ec403b829e07b44ed91dd07163a7c17a86f50e0a40741e7845b02e605d44ee86cd0516055403f81e51cf200ec052415585160bbc80941538aa6275a0a7c9d9028a05364f08559134d05164c9814310a625f43dc8d6d149a24fa0a1d1c112f905064d3854b13ad04d60e18c1c825f04bc4f741318a9200ca097d2bb13a904b64228c6c821316942d38ce0818b12a44da40bf939200dc4d240538ace12c403a403fa3a20d9a017c0bf007e014c390802e817f00bc01f8721158d00fe2ac86f716b900be3659167017e00bc46d803f03862af201fc03f005e236c36591670de60e042a58a91025a05ec5568d2a806f152c01b40bf924a152c50d403f83862afa017c66711d21b2c8b3802f0b261c7c3a2402f8cce1b2c8b381090e3223a4379803f0b1218dc0178ecb0a9a009403780bf124a1554062403f897e1c0401c92b9007d04262c988e8805f18dc01781090d05049e2c68126825719b41668046824f05ec012411f92ce265492c883a8223021c91d410d8e423d6a084c0ed075903de256807480e3191403840afa24e39d2024c44f015e195412186ef058e18cc41280490f361a5c73440e98e421c02073c37d09c1037e15b804681ab1c8432640cf85e20e941bc87a30619032e0ec826881730bc41bc80b881933edc135402b982e00ac81f892a805700ac365872100ca19b4490901f0c7e18ec48a8c1b123a39bc49382cd07e6002c4118e46805700ac03040c5818a40fc51640c5a52a2884390866d095a191c0628b23141a285c1668f23001620b417287b9014635b450c40c580ca1b4c39080c5252a13dc3798a21095a19b41a68405028e13146a58b0f1a3208cc90740c5a0ba3fcc516404390e6010a061c873049502f643981d2800f21cc00340b590e607ca059c873067102a643984f0814b21cc08f409f90e62cda049c8730bc502464398586811f21cc507408d90e6242a045c8731209021e439890280ff21cc480407b90e601ea03cc5a5062501de03b8e350b52)) (q (ReplayFast.packedGroup 6 0x52c02080131c42058c28585351c2e169c22e83e30139006e00084f7013600540338053000634fc0a5804101e2008470a80350026006c71081630a6a01ec10c872f0ec60cac29d4021800201a40338053013613b457a8e210b161694492401b886e10b4710850b1c2d000602980011c4213b470a801b0872389200dc0011c42058c03380530036169c70e80f1089601ec10c84ed1c2a00d400a80031a7e052c020873b0ea60004710801b0b4e3874225801500ce000c69f9005065641ac66a80e11ab9006e0348020800301a404d801500ce014c26e85270026385405285a500362494000858f08762bd470e406980ce000c80287fa8003000c69f89250002163c27e8da71c2d006e033808f1c4a08ac11382211b6e36046cf82770035004e00a83f10026022c6f78e25044e08846c08d9f063e2ee2009c06700a6137404d85a5000634fc0a5804121a21df401a80130392385c0c087cb0ff5019e03380530e02137404d800309da13ac70a80330b4e3874225806922d61fea034c5a71c3a321c23180031a7e01ac6ae80ff01021e343a1876f00d205b2035cc2f23123354248914705221d1c3e4806b1c2e142c8c686cd01223ae4203836b162d027621a83f5135e1dc410c87e500f612ec07782cf0015014e029806780ce3882029c033185e058c2d38e1d0896014a04dce230b3a00ca029c1df0575005606e80d70136321a001c033000616747114003806608ec00181af10f9000e7af8d5d02be000c66a818500a6385c00a8d0d02a203ec04e85d11c220f546db80071c3a43dc3a9875b022e0c0457d409d9ebe357466a8185115a38440d88c1c80a7000c6178053043a057c0018c2f04c204fc10440538db6079a00ad04d0007005404e850f1c42146470b80af0b4a37bc6868e210862056427b8002802b0274686850f1c42146470b843109ee02bc0598181034a06c46ae8e11002a03ec1ea88891b6e014c912852e816730bc1a6409d8202145428d8c2f015e13dc2878e210a32385c218809d04fa137445981810b4a228a057c0e501ba035c70e8c8720be335204ec15b020204f40d882088137401466a408f9bde022e1168e2480ff05942a0850b1c2e10cc712406d82e606ac05e406b87c610b41fa40678b4a00ca029c23900a5000e01884e309d22b8c3f987f700062b6478d83470235014e22380f30ab5014636784d105161362019c03300b1013616181ab04f5003602c8009801a010c38186fd0e421bdc03f8c6d0c8e268c026800910ae1f8c403902f1e26102480e80510282152c2ff82e113d1014637b807f0de2132c2a585551391013602186fd0e4212a2021c63f0dee19b425f807f007a152c01fc941005227ba01ec72101d2004495c400d8422270c00689c50e4219b401e82910596002c1728b2309b626ec4b0802d131d00f610889c3001a271439086cb0de2268c336901d02fe0354477851d183a0194037817b097e2d3a006c2111386268c3138029001224ec42b8855100e1eac909901d001a26fc33191d312f207e46278a4d12c1003610889c3005224ec7ea838f131e0e9410889c3005224ec4d1800910ae1f7431388070c8a19d4338863f24ce26f47ea838f131e3c544b085e705a20b3c42987b910f221d45438601048e067c04e87470e7607144dd4009801a1ee48e08645008625d41d2870d007e407407390e71312256c0048567007900fe32291c1008625d41d28ed906e6036c01f89790126013201fd1c1008625d41d2803e808700a48e08935001a1cc4021901d00a225e474a8c1d077e3a7c4ad8fd724ea2622028c043203a47040148935001a1cc4322805301b60e748f58e9f00a2256c0598fd703d1014e021901d23820534322809300d5010e8e0814d0c8a0ebc06d808b0d2a47042bd897e801b47043228705029a003480e83af0d2a04b406d400da38200340a68029126a010c41687df0c8a014c35f898500ce01ae60e91bd12fd019e322809312fe25e4229857b08ee10247ce40538c8a3b64383839d23d601444bf857b12f222d405982c5136619d2006c00d00a500fe464897e801b00fc3cd91c10c8a05f401e91bd183a019c4ba8ef7012607e4006901c8087010c8e0864502fa1c344bf85671301019e32280da80a7470401e8053238215ec4bc405382fa4a72021c0430c8a013660e91bd0079010e8e08645007a3c3c4be84a7238200f44098043160e4a5c80e89790126031c3d8898525321612021d1c10d7e26144228979095a260201ed1c112fd00a6014803d183a005c0148141005200f40108629059a1b042b685a700e900fe8e0814c807b00a432283b1007a1f0c731811c807b00a4021806707621b0401e91a7007e014c0e1804c807b010c01e89890762191438788530e62215c79a87970c520b34360858300ea10f41c48fd700d60f7c13381bf038208b41a487b310120dfc78d40538712038a026c3b10c8a1c3c42b8797007a18a416686c10b0601d421e83890f3e0f7c133868d0d1e06fc0e0822d009a21b475f404d8e1e21543d586c1049a1ed47a6403f830204d403f40298052307401f80430dcd00fe0148c1d076200fc77c885b0f8e0b3433687050dee0e241ef833f01ed00fe0148c1d007e21140e189f2807f013401f8053131d013601f8029183a1914152804c80a700fc0148c1d0dea25e48d3896105ea) (ReplayFast.packedGroup 6 0xb42a589948093419431f80490e061c9c00782c50dba1bc41af805500560294192803306ee0e3c01d8085025e1b04413864521c6215c403925312ed012683286dd0de20d7c02a802b001e3a0439380a5064a00cc024847f06ee0e3c01d808521da026e45783dd16e10126052800f0b22165483286f10ad63a0436b863f0092092491d8669248a12341e085db03a2084a024d0650e4e003c74086f106be18fc052870324ea00ec1bb808521da1b741928033203a0b2c0248bf5025e12c403cc0b91319012693a863f0e06029400785910de20a041e480a5001e165483286d70de2026c0da4019941202e44ce40139ec20b72007c00f015e029c0248013108e0064900404180f203340844019814e49d400c83c9015e004c0248a4d14462a940a3842308b228aa00cc0af001e029c009884724ea29340348049144600cc00c8405028e108c17c8e9b05850066057800f014e004c42392010091004e00980490d461abc31f80b50a45004e0539275149a000c034800f015e00ac0198049027604e482981b10082143c0d78013003202cc15c901d016e10140a384c5058502de28683dd09c902ce57d9200801f029c93a8a4d000600ac02486af0d4618fc09280b30a3e149473e803902be04ec7ad801903aa01a436e800f013e0f22059c0b30c7e01247c380b580721c0a059ca4d015e49d4019804900823ccc51180b1082e029c93a8a4d000601a40248013015e00cc154827b079206b482d8e9881631d8413d40af815e2934001858b024a029c93a802b00921abc35180b10a3e149401c813b1eb6006424b83c90dba003a058ca4d014e000c2c59275009202c435186f112622162058c419015e000c2c580a724ea01243518a4d0c7e1bc409d80c312620f2414381ba815f000c2c58033009248ec7ea80391d6611ec13d40a7a52a000c2c688bd149a00cc024863f0e4204342a68039080a299c2268eb280930124052ca4d09b61c8416e40078de2001a024c6f105c6293401586f10d9e07dc26480490066152c2a489a4809318fc381838f06ee27bc4ca89c905e20e9435e80490be902764e28a07081a278a049c9df0126278a04dc15f072d0216504899d05b22742041c9a100e72cac4c54071a1c625d202fc2cd0c52191412080b100e20a8c7d590211d8e45ec04185eb0e960f7a023c033135a152c4f3402f8c86457403940018602000402f809d008e2acc390802e808f1c8412d8301013500be12d8085005e0b1c023409d84b60f5a02fd03f0e421b2c12d805e81370b340058e6115f60192000c3510e42096c1808000807b40fc390825b007a0b34793800a80831c9c02083f880030e4c4338000812700a449f4091808627ba006c00d0115023e1d287bf06b9022e4da80291271000e0018c1c80ab0e4402a40118e42004416e4085805e4072018c0311a7234ec27c8d348103104c0db8c1c804b16542c5802480ff0644019407d935200344f5407b99a6327c1838cbe80d70eac4c3406987de0eac0be4067a03a07bc1d3898a80c70ae414a901c80bf3bd402940498d8625fa021c9eb00522502015c1d7006500562ca80fc8023012437e86370c0a1c041c68a4d0de200cc029801511d2035401584b5002200f450a806f00bd005652686fd0c6e014c01980490e020ddc1c683cb0086261c4d88a09133a25246b68063206e3cdc4e0864b10b6280c79d80930029010e38086fd0c0a18dc024838d00660ddc526830111b2019c0218f9700d2497c166800b1e4e0bdc95c849f0b7101a6014812080cf25dc49c89b5247e263202fc57508e1014e172805f0015012615386fd0c6e18343028701071a293401980530092002c033805f08ca029c15f4049949a1c041c686fd0c0a183431b82a70066014c02488d90de20b9479382f7239a2dac56583a90b720fa452381f70db60c9a033ca4d0e020e3437e86050c1a18dc153803300a6002c02f82bf022a0f545b5405fa03a2c0c02f4053a57209b47938575057e125c14d40498e02010601c86cf0dbd00d61bd8048806304a41c340218d860ed4075401b8a7a14fc03d40158ada00ea009c10b20b1003e09b8a8a800f1b3c0fb40018066000411d4003838600ca000c0011c3a169c01940018896004c6ae80031a7e000468681830066307400a859d1c46001c6f783d3001e38440d98cd5003615242aa83eb2246119c8358c868037004c6ae844b000200cc2ce8e23000634fc0c18c1d000e37bc1e98e11036633540428d0d02921714199886b0682367c07987010822012c29f890e800f112c00980010066167471180151aba000c69f81831a1a03e40a48165000e002c712822b003603c40768c8709323354010803102321d5c163874f11a500c62ce8e23000634fc0008d0d0292010426e855500fe065a010c0f90d5215247d7401b8456000c69f8183183a000468680f9029200c402088f500f6367c11b83d51b0238440e581b319aa021406c82970ea640740e7872b00fa385c1f084e68027004c27b80031a7e0004686801b161e13745a8401b800634fc3fd818f2312388a009c09b2312112c00187fb183a06ac708801309ba0fb445640139c22000c69f80011a1a42f41988def000e101a000c05309ba0054034800109ee006c70e80131c2a13b471088890876228a009c01b1c3a000404d801500ce014c26e80031a7e))) (q (q (ReplayFast.packedGroup 6 0x1473082e5073a000c0638538802b0c94002859117aa01fc72c4013800a0b9401984f70cce19a42c88bd508c90026004801313de001481f804280131c840044013802a1c840094011800a004200ac009002740fc007c0050022152c0194009a07e002400280530d961472004c033001e152c0028939207e0024019800f0a9600a44d84011811626c2007c009006615b4360870b10a61ee442b879d000a010c4a083f906ee003c00183bf132a25fc1208f28801f001402182f913d2250480e830b12fd0026019800913de003c39088bf1fe627aa007c00913de0044002800f207e0b92008c711000a2504007804f2039003e01983c50269002600480110786000a004c2db0065001693a8a4d001e41943938005014a18fc192802b203a006416586490e060ddc00480711341002605c8072800b0024002801b072210147dd8015003a001400d8391080a051c1df82490c7e023400b828900262bea00bc015003a006c1c883bf000a203c009c2dd0012005400e83bf150a003c00b8013000a1bc4393832904f60444252401b802a00741df8005001218fc37886ff0db20dd4069801a803b005400280090c7e1bc40bd8ecb1ec20ca40bc80970112006e1578f52802b000c0098005014a003c00a838f064a006c00e86dd003d007671c800b87aa002a00dc6f1002a0e3c1c880090026001400d8c3b06520b7200dc2d507222084002401580260014004800f0c7e1bc437f86d9065200540f38c3a802b003c004848b000a1bc431f86ff0652044436e83f9002e004c74f8405028e131403b83d10729004e1248009014a003c31f86f10b2a164418d81ab247640b47a884550462004c1c7806c800b18fc381829100120294007863f04b61bc41c8838f064a05ec0c0802b000a0b5413c8275002600540d382af06d2040c00d4015871e001416a801304ea09e41c8800902f600ac0c080a5001e0c94148825b002a0ac40de905300372a9c066807a802b0024052863f0de20da408180690469004e0048a8502f60924052800f0c7e1bc42c881ab0cd240b48958374800b00241c7817b04920294007863f0de200142c8831b03563d42002c00f071e00240bd803b002e1be40528325049218fc3788c07102e0e740d381a300261b3436b804d002a0014431401580ba19a405883dd0061004e004838f072200ac052800f064a301c009839d00761be40b3863f0de20dd40fb86410cc619a42648429015a222c04e808f132a09c44c74013871e0e4400486f10d4624c2004c0a5001e002400d83250066005400e839d002616542c8802124ea00ec360870b10aa214c3d587b900464074124923b207e115c012899513d625fc1bc8645189e3dc487140258f56003c01d86c10066133c2a58549131a26944bb82ab01523c2c6278095008d008e18080550a96047a010c0a50189004e00d8301002649d400e839d00660294007801b007631441bc802114de4182010c01b00120054019872704f602fc1808fe900ad007600480a1003a007e01982a9014a01a200ec0a10066006c1808009014a003c37885950b22007409481af003e3d6c010901d1fee15f4243847d0732048c4058062804302940078591006648ec23e80690af9007e052800f0b2a06042c880330c7e096c378801f203a48ec3348f5108fa0b5c1e08040803f1c9c007803b014a0c947fb8019003e1b0438580b910aa1eac7ae8974803f0b2c0528082803b029400785910b2a0284019801b064a002431f86f1036a2ad404c80ab0636407411e8ff70afa1c9c00c82cb22be1e6c3ce87b910ae439c34a89a0802b18fc381801b0602414c052800f0c7e00542ca8591003a121c23e848301310076052800f002a16541c7801b0602414c0198009003a2ad424b82c2803b0294007859503021644019830104b61bc40d9801d052248ec020845508ae123407a856f004601142cc8105020e3ae4109401d814a0f2200ac38f00360c0482980330012005413d801b0602414c0dc8081014a40fc1e480c7097d0056040838f00660024052863f0de2005413d82b307990056052800f002a3072004c009003729340154009a0ca1c9c00780a5064a00cc7ea8377071e00ec012827304ea006c00e80090962189c00f86c100ea0b2c1ee8003203a49142a5897f03f200844ca401f814a12a200ec3bd0065006e8328727136200940ec800f1faa0e3c01d80a50136006c34684cf13de2654067834112fd006e0078fd5071e00ec04d802504fe09d402490650e4e029419280330a4e007c02381eb003601544da89a9131a407432283a5011e207c00e87ef0176140c25f8129247611f442c401f801e00ec04d80a50066021401980a5132a268400f8974804b003c7ea838f007641941bb8727014a00cc31f85c9004a00b403c8047013602144c6409b814a1b04568408585e21bbc0998855251626d203ccfd5071e0094007803b099e26a2016c00f0076029450489eb133a27f43608069099e098a012d0650e4e00cc1de80490a7a4194393853f005a027c31f824905120c3c8028b690b920c0436e81f50dae1bc41b784dd001e02941928033001212c404d802524763d445fa8bf70362123488483dd169208a451b82d31a0500b683287271faa0e3c0164019801e02941928018805b407400780a5064a00cc02a802d0965015603c89b4805b) (ReplayFast.packedGroup 4 0x21c0098a0700a2107a009c00b13de1bb46fe81131402407431d83168023002c00189e309a227bc376800f00660014378835104820e4c1fc89b51412070c2288633059a003460e802f033a281a007c00f00160312007c0330006050401984d105d21b4c14580d1024e4a0a005c013001e1c14008801500150046009800f00661c142a58011002b1c9c38f40138e0a000c002903f0125003e05f8009a07e00244f58009001e004c00180150aaa269c557929504820dec57284b90c8a130c02f879515c2032c76a4015801201f2009c0030de22c7c56f8abf16521b3c31986ef04820dec1518b2d0e42016c94a806507462bf425f844f0c8e00d425591af14e61f7c477851d00c2158403780390316009a007c009207e003c00280a30e42037a007d03f0012002e00280908013002426e8036801300cc004903f0021002681f803d1361000e001800f00160022001c0030e42002403487210012019c3938721001e002400288b5001a006a007c0130e4e005400280090036003c01f40158e42004e004839d207e004c8be903f000a3c9c002903f05ca13dc00a8009002e1654063801911361bf200dc06b1411006600a80170b2a00640028e6105ca006c20d80690f623a74025401b80320014730839d00d222c48828afb0dc100660028f24802f)) (q (ReplayFast.packedGroup 1 0x462f89408003002405f8003001e000401540038016000c4f180111342262c268800f0056001c17d82fd0a6e27bc00289b5002a11443198a09001a) (ReplayFast.packedGroup 0 0x2c8033000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27630 : (runProg 6 (evenMask 217) (s27630,get4 s27630 0) p27630).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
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
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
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
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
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
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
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
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h16 h32 h46 h64 h78 h91 h96 h102 h109 h112 h116 h122 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u80 := (R u16 Z758 16)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s27630 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3743,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z935,(R (R Z4893 u14 14) u78 78),Z935,Z935⟩,⟨(R Z1761 u102 102),Z6482,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u53 Z2735 53),(R Z7717 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u1 Z180 1),(R (R (R Z4021 u14 14) u78 78) u112 112),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1120,Z5312,Z1120,Z1120⟩,⟨Z2008,Z6833,Z2008,Z2008⟩,(R Z2908 u116 116)⟩,⟨⟨(R u65 Z415 65),Z4674,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1288,(R Z5731 u109 109),Z1288,Z1288⟩,⟨Z2210,Z7119,Z2210,Z2210⟩,(R (R Z3207 u110 110) u122 122)⟩,⟨⟨Z705,(R (R (R (R Z4806 u14 14) u78 78) u91 91) u112 112),Z705,Z705⟩,⟨Z1507,Z6090,Z1507,Z1507⟩,⟨Z2418,(R Z7530 u64 64),Z2418,Z2418⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3799,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z980 4),Z5002,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1813,Z6534,Z1813,Z1813⟩,⟨Z2753,(R Z7762 u64 64),Z2753,Z2753⟩⟩,⟨⟨(R Z254 u14 14),Z4134,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1153,(R Z5494 u91 91),Z1153,Z1153⟩,⟨Z2027,Z6901,Z2027,Z2027⟩,(R u121 Z2937 121)⟩,⟨⟨(R Z488 u78 78),(R (R Z4741 u14 14) u78 78),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1331,(R Z5792 u109 109),Z1331,Z1331⟩,⟨Z2238,Z7179,Z2238,Z2238⟩,(R u124 Z3291 124)⟩,⟨⟨Z742,(R (R Z4825 u14 14) u78 78),Z742,Z742⟩,⟨(R u32 Z1555 32),Z6194,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u16 Z2461 16),Z7597,(R u16 Z2461 16),(R u16 Z2461 16)⟩,Z3550⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3866,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1032 53),(R Z5065 u109 109),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1848 68),(R Z6622 u116 116),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2806,(R Z7801 u116 116),Z2806,Z2806⟩⟩,⟨⟨Z321,Z4250,Z321,Z321⟩,⟨Z1180,(R Z5562 u109 109),Z1180,Z1180⟩,⟨(R (R Z2078 u102 102) u112 112),Z6960,(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,(R u57 Z3011 57)⟩,⟨⟨(R Z543 u91 91),(R (R (R Z4760 u14 14) u78 78) u109 109),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u32 Z1395 32),Z5868,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R Z2290 u112 112),Z7259,(R Z2290 u112 112),(R Z2290 u112 112)⟩,Z3359⟩,⟨⟨(R u32 (R u16 Z766 16) 32),(R (R Z4855 u14 14) u78 78),(R u32 (R u16 Z766 16) 32),(R u32 (R u16 Z766 16) 32)⟩,⟨Z1594,(R Z6286 u116 116),Z1594,Z1594⟩,⟨Z2581,(R Z7658 u116 116),Z2581,Z2581⟩,Z3613⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z3977 u14 14) u78 78),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1088,Z5189,Z1088,Z1088⟩,⟨(R u46 Z1939 46),(R (R Z6712 u64 64) u116 116),(R u46 Z1939 46),(R u46 Z1939 46)⟩,(R u117 Z2844 117)⟩,⟨⟨(R u4 Z347 4),Z4400,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1224,(R (R Z5681 u102 102) u109 109),Z1224,Z1224⟩,⟨(R u46 Z2147 46),Z7022,(R u46 Z2147 46),(R u46 Z2147 46)⟩,(R u124 (R (R Z3100 u116 116) u122 122) 124)⟩,⟨⟨(R u68 Z586 68),(R (R Z4788 u14 14) u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1474,Z6010,Z1474,Z1474⟩,⟨Z2401,Z7367,Z2401,Z2401⟩,Z3420⟩,⟨⟨Z888,(R (R Z4874 u14 14) u78 78),Z888,Z888⟩,⟨Z1659,Z6412,Z1659,Z1659⟩,⟨(R Z2663 u116 116),(R Z7681 u64 64),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3757,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z942,(R (R Z4900 u14 14) u78 78),Z942,Z942⟩,⟨Z1765,(R Z6491 u64 64),Z1765,Z1765⟩,⟨(R u117 Z2739 117),Z7724,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z4026 u14 14) u78 78),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1125,Z5407,Z1125,Z1125⟩,⟨Z2012,Z6848,Z2012,Z2012⟩,(R u57 Z2914 57)⟩,⟨⟨(R u65 Z424 65),Z4690,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1305,Z5746,Z1305,Z1305⟩,⟨Z2219,Z7129,Z2219,Z2219⟩,(R Z3233 u64 64)⟩,⟨⟨(R u16 Z709 16),(R (R (R Z4811 u14 14) u78 78) u91 91),(R u16 Z709 16),(R u16 Z709 16)⟩,⟨(R u32 Z1515 32),Z6122,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2444,Z7554,Z2444,Z2444⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3823,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z987 4),(R Z5013 u109 109),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1817,Z6550,Z1817,Z1817⟩,⟨(R u53 Z2757 53),(R Z7775 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R (R Z280 u78 78) u102 102),Z4184,(R (R Z280 u78 78) u102 102),(R (R Z280 u78 78) u102 102)⟩,⟨Z1160,(R Z5502 u91 91),Z1160,Z1160⟩,⟨Z2032,Z6909,Z2032,Z2032⟩,(R u121 Z2941 121)⟩,⟨⟨Z493,(R (R Z4746 u14 14) u78 78),Z493,Z493⟩,⟨(R Z1339 u122 122),(R (R Z5819 u109 109) u112 112),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2243,(R Z7186 u116 116),Z2243,Z2243⟩,(R (R Z3314 u96 96) u112 112)⟩,⟨⟨Z746,(R (R (R (R Z4841 u14 14) u78 78) u102 102) u109 109),Z746,Z746⟩,⟨(R u32 Z1559 32),Z6214,(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨(R u16 Z2472 16),Z7634,(R u16 Z2472 16),(R u16 Z2472 16)⟩,Z3574⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3875,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1053 117),Z5087,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1859 68),Z6634,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2810 53),(R (R Z7817 u64 64) u116 116),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z328,Z4290,Z328,Z328⟩,⟨Z1186,(R Z5571 u112 112),Z1186,Z1186⟩,⟨Z2083,Z6976,Z2083,Z2083⟩,(R u57 Z3015 57)⟩,⟨⟨(R u4 Z548 4),(R (R Z4764 u14 14) u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1418 u60 60),Z5958,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u46 Z2349 46),Z7280,(R u46 Z2349 46),(R u46 Z2349 46)⟩,Z3376⟩,⟨⟨(R u16 (R Z780 u14 14) 16),(R (R (R Z4860 u14 14) u78 78) u109 109),(R u16 (R Z780 u14 14) 16),(R u16 (R Z780 u14 14) 16)⟩,⟨(R (R Z1601 u91 91) u96 96),Z6362,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R (R Z2608 u116 116) u122 122),Z7664,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,Z3620⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z3987 u14 14) u78 78),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1098,(R Z5221 u91 91),Z1098,Z1098⟩,⟨Z1979,Z6742,Z1979,Z1979⟩,(R u117 Z2848 117)⟩,⟨⟨(R u68 Z361 68),Z4418,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1233 u96 96),(R (R Z5688 u102 102) u112 112),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2164,Z7037,Z2164,Z2164⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z615,(R (R (R Z4792 u14 14) u78 78) u112 112),Z615,Z615⟩,⟨Z1479,Z6030,Z1479,Z1479⟩,⟨Z2405,(R (R Z7397 u64 64) u116 116),Z2405,Z2405⟩,Z3427⟩,⟨⟨Z901,(R (R (R Z4878 u14 14) u78 78) u109 109),Z901,Z901⟩,⟨(R u65 Z1694 65),Z6426,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2673,Z7688,Z2673,Z2673⟩,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3780,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z966,Z4936,Z966,Z966⟩,⟨Z1788,Z6502,Z1788,Z1788⟩,⟨(R u117 Z2743 117),(R Z7740 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4042 u14 14) u78 78),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1129,(R (R Z5424 u91 91) u112 112),Z1129,Z1129⟩,⟨Z2018,Z6869,Z2018,Z2018⟩,(R u57 Z2920 57)⟩,⟨⟨(R u65 Z431 65),Z4706,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1315,(R Z5770 u112 112),Z1315,Z1315⟩,⟨Z2224,Z7142,Z2224,Z2224⟩,Z3247⟩,⟨⟨(R u16 Z713 16),(R (R Z4816 u14 14) u78 78),(R u16 Z713 16),(R u16 Z713 16)⟩,⟨Z1544,Z6138,Z1544,Z1544⟩,⟨(R (R Z2448 u109 109) u112 112),Z7567,(R (R Z2448 u109 109) u112 112),(R (R Z2448 u109 109) u112 112)⟩,Z3505⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3829,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1002 68),(R Z5021 u109 109),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1827 4),Z6570,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2762 53),(R Z7785 u116 116),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z302,(R Z4194 u91 91),Z302,Z302⟩,⟨Z1165,(R (R Z5525 u102 102) u112 112),Z1165,Z1165⟩,⟨Z2044,(R Z6916 u64 64),Z2044,Z2044⟩,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z515,(R (R Z4751 u14 14) u78 78),Z515,Z515⟩,⟨Z1347,(R Z5839 u112 112),Z1347,Z1347⟩,⟨(R Z2267 u60 60),Z7235,(R Z2267 u60 60),(R Z2267 u60 60)⟩,Z3331⟩,⟨⟨Z750,(R (R (R Z4845 u14 14) u78 78) u102 102),Z750,Z750⟩,⟨(R u32 Z1563 32),Z6246,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7642 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3581⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3881,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 Z1062 117),(R Z5137 u102 102),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u53 Z1879 53),Z6654,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2820 53),(R (R Z7832 u64 64) u116 116),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z333,Z4311,Z333,Z333⟩,⟨(R u32 Z1202 32),Z5586,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u121 Z2112 121),Z6986,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u121 Z3036 121)⟩,⟨⟨(R u16 (R u4 Z557 4) 16),(R (R Z4774 u14 14) u78 78),(R u16 (R u4 Z557 4) 16),(R u16 (R u4 Z557 4) 16)⟩,⟨Z1447,Z5978,Z1447,Z1447⟩,⟨(R u46 Z2354 46),Z7321,(R u46 Z2354 46),(R u46 Z2354 46)⟩,Z3384⟩,⟨⟨(R u65 Z849 65),(R (R Z4864 u14 14) u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u32 (R u16 Z1609 16) 32),Z6378,(R u32 (R u16 Z1609 16) 32),(R u32 (R u16 Z1609 16) 32)⟩,⟨Z2634,Z7670,Z2634,Z2634⟩,Z3641⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R (R Z4002 u14 14) u78 78) u102 102),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1104,Z5276,Z1104,Z1104⟩,⟨Z1986,(R Z6805 u64 64),Z1986,Z1986⟩,(R Z2880 u64 64)⟩,⟨⟨(R u68 Z373 68),Z4567,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u57 Z1242 57),(R Z5701 u102 102),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2185 u110 110) u122 122),Z7086,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R Z623 u14 14),(R (R Z4797 u14 14) u78 78),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1497,Z6050,Z1497,Z1497⟩,⟨Z2409,Z7503,Z2409,Z2409⟩,Z3443⟩,⟨⟨Z913,(R (R (R Z4883 u14 14) u78 78) u112 112),Z913,Z913⟩,⟨Z1712,(R Z6448 u64 64),Z1712,Z1712⟩,⟨(R u53 Z2724 53),Z7699,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3792,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z970,Z4969,Z970,Z970⟩,⟨Z1802,Z6522,Z1802,Z1802⟩,⟨(R u117 Z2748 117),Z7754,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z225,Z4066,Z225,Z225⟩,⟨Z1136,(R Z5472 u91 91),Z1136,Z1136⟩,⟨Z2023,Z6884,Z2023,Z2023⟩,(R u57 Z2928 57)⟩,⟨⟨(R Z462 u14 14),(R (R (R Z4736 u14 14) u78 78) u91 91),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1320,Z5782,Z1320,Z1320⟩,⟨Z2233,(R Z7162 u64 64),Z2233,Z2233⟩,Z3259⟩,⟨⟨Z717,(R (R Z4820 u14 14) u78 78),Z717,Z717⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z6166 u64 64),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u46 Z2455 46),Z7579,(R u46 Z2455 46),(R u46 Z2455 46)⟩,Z3536⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3837,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1013 68),(R Z5041 u112 112),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1834 4),Z6602,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2783 117),(R Z7795 u64 64),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z311,(R Z4222 u109 109),Z311,Z311⟩,⟨Z1176,Z5550,Z1176,Z1176⟩,⟨Z2055,Z6926,Z2055,Z2055⟩,(R u57 Z2954 57)⟩,⟨⟨Z526,(R (R (R Z4756 u14 14) u78 78) u102 102),Z526,Z526⟩,⟨Z1363,(R Z5852 u112 112),Z1363,Z1363⟩,⟨(R u124 Z2276 124),Z7243,(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3352⟩,⟨⟨(R Z754 u80 80),(R (R (R Z4851 u14 14) u78 78) u109 109),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1569,Z6262,Z1569,Z1569⟩,⟨Z2560,Z7652,Z2560,Z2560⟩,Z3591⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3885,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u117 Z1069 117),(R Z5177 u112 112),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R (R Z1919 u102 102) u109 109),(R Z6682 u116 116),(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R u117 Z2834 117),(R Z7841 u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4350 u91 91),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1212,(R Z5670 u102 102),Z1212,Z1212⟩,⟨(R u121 Z2125 121),(R Z7008 u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u124 Z3085 124)⟩,⟨⟨(R u16 (R u4 Z564 4) 16),(R (R Z4783 u14 14) u78 78),(R u16 (R u4 Z564 4) 16),(R u16 (R u4 Z564 4) 16)⟩,⟨Z1464,Z5994,Z1464,Z1464⟩,⟨(R u46 Z2362 46),(R Z7342 u64 64),(R u46 Z2362 46),(R u46 Z2362 46)⟩,Z3413⟩,⟨⟨Z864,(R (R (R Z4869 u14 14) u78 78) u112 112),Z864,Z864⟩,⟨(R u32 (R u16 Z1618 16) 32),(R Z6400 u64 64),(R u32 (R u16 Z1618 16) 32),(R u32 (R u16 Z1618 16) 32)⟩,⟨Z2659,Z7675,Z2659,Z2659⟩,Z3649⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4007 u14 14) u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1116,Z5298,Z1116,Z1116⟩,⟨Z2001,Z6826,Z2001,Z2001⟩,(R Z2885 u64 64)⟩,⟨⟨(R u1 Z389 1),(R Z4630 u109 109),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1271 121),Z5721,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2194,Z7109,Z2194,Z2194⟩,(R Z3180 u64 64)⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R (R Z4802 u14 14) u78 78) u91 91),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R u32 Z1501 32),Z6070,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2414,Z7513,Z2414,Z2414⟩,Z3470⟩,⟨⟨Z917,(R (R (R Z4888 u14 14) u78 78) u112 112),Z917,Z917⟩,⟨Z1736,Z6462,Z1736,Z1736⟩,⟨(R u53 Z2729 53),Z7706,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3745,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z938,(R (R Z4894 u14 14) u78 78),Z938,Z938⟩,⟨Z1762,(R Z6486 u116 116),Z1762,Z1762⟩,⟨(R u53 Z2736 53),Z7720,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u1 Z182 1),(R (R (R Z4022 u14 14) u78 78) u112 112),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1122,Z5339,Z1122,Z1122⟩,⟨Z2009,Z6836,Z2009,Z2009⟩,Z2909⟩,⟨⟨(R u65 Z418 65),Z4676,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1299,(R Z5732 u112 112),Z1299,Z1299⟩,⟨Z2212,Z7122,Z2212,Z2212⟩,(R (R Z3209 u110 110) u122 122)⟩,⟨⟨(R u16 Z706 16),(R (R (R Z4807 u14 14) u78 78) u91 91),(R u16 Z706 16),(R u16 Z706 16)⟩,⟨Z1509,(R Z6094 u116 116),Z1509,Z1509⟩,⟨Z2420,Z7533,Z2420,Z2420⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3801,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z982 4),(R Z5004 u109 109),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1814,Z6538,Z1814,Z1814⟩,⟨(R u53 Z2754 53),(R Z7767 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z275 u78 78),Z4136,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1156,(R Z5495 u91 91),Z1156,Z1156⟩,⟨Z2028,Z6905,Z2028,Z2028⟩,(R u121 Z2938 121)⟩,⟨⟨Z490,(R (R (R Z4743 u14 14) u78 78) u109 109),Z490,Z490⟩,⟨(R Z1336 u122 122),(R Z5795 u109 109),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2239,Z7180,Z2239,Z2239⟩,Z3292⟩,⟨⟨Z743,(R (R (R Z4838 u14 14) u78 78) u102 102),Z743,Z743⟩,⟨(R u32 Z1556 32),Z6202,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R u16 Z2463 16),(R Z7604 u64 64),(R u16 Z2463 16),(R u16 Z2463 16)⟩,Z3566⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3868,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1038 53),(R Z5066 u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1851 68),(R Z6626 u64 64),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2807 53),Z7805,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z322,Z4252,Z322,Z322⟩,⟨Z1181,(R Z5564 u109 109),Z1181,Z1181⟩,⟨(R (R Z2080 u102 102) u112 112),Z6964,(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,(R u57 Z3012 57)⟩,⟨⟨(R Z544 u91 91),(R (R (R Z4761 u14 14) u78 78) u112 112),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u32 Z1399 32),Z5923,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u46 Z2299 46),Z7262,(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3372⟩,⟨⟨(R u32 (R u16 Z768 16) 32),(R (R Z4857 u14 14) u78 78),(R u32 (R u16 Z768 16) 32),(R u32 (R u16 Z768 16) 32)⟩,⟨Z1595,Z6350,Z1595,Z1595⟩,⟨Z2582,(R Z7659 u64 64),Z2582,Z2582⟩,Z3614⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z3978 u14 14) u78 78),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1090,Z5192,Z1090,Z1090⟩,⟨(R u46 Z1942 46),Z6719,(R u46 Z1942 46),(R u46 Z1942 46)⟩,(R u117 Z2845 117)⟩,⟨⟨(R u16 (R u4 Z351 4) 16),Z4402,(R u16 (R u4 Z351 4) 16),(R u16 (R u4 Z351 4) 16)⟩,⟨(R Z1229 u96 96),(R (R Z5685 u102 102) u109 109),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u46 Z2149 46),Z7024,(R u46 Z2149 46),(R u46 Z2149 46)⟩,(R u124 (R Z3101 u122 122) 124)⟩,⟨⟨(R u68 Z587 68),(R (R Z4789 u14 14) u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1475,Z6018,Z1475,Z1475⟩,⟨Z2402,Z7385,Z2402,Z2402⟩,Z3422⟩,⟨⟨Z890,(R (R Z4875 u14 14) u78 78),Z890,Z890⟩,⟨(R u1 Z1663 1),Z6414,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2665,(R Z7685 u116 116),Z2665,Z2665⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3763,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z950,(R (R Z4903 u14 14) u78 78),Z950,Z950⟩,⟨Z1770,(R Z6492 u64 64),Z1770,Z1770⟩,⟨(R u117 Z2740 117),(R Z7730 u116 116),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4030 u14 14) u78 78),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1126,Z5411,Z1126,Z1126⟩,⟨Z2013,Z6850,Z2013,Z2013⟩,(R u57 Z2916 57)⟩,⟨⟨(R u65 Z427 65),Z4691,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1309,(R Z5762 u109 109),Z1309,Z1309⟩,⟨Z2220,Z7132,Z2220,Z2220⟩,(R Z3234 u64 64)⟩,⟨⟨(R u16 Z710 16),(R (R (R Z4812 u14 14) u78 78) u91 91),(R u16 Z710 16),(R u16 Z710 16)⟩,⟨Z1531,Z6126,Z1531,Z1531⟩,⟨Z2445,(R Z7555 u116 116),Z2445,Z2445⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3826,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z989 4),(R Z5014 u112 112),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1818,(R Z6562 u116 116),Z1818,Z1818⟩,⟨(R u53 Z2758 53),Z7776,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z281,Z4186,Z281,Z281⟩,⟨Z1161,(R Z5504 u91 91),Z1161,Z1161⟩,⟨Z2033,Z6910,Z2033,Z2033⟩,(R u121 Z2942 121)⟩,⟨⟨Z503,(R (R Z4747 u14 14) u78 78),Z503,Z503⟩,⟨(R Z1340 u122 122),(R (R Z5821 u109 109) u112 112),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2247,(R Z7187 u64 64),Z2247,Z2247⟩,Z3321⟩,⟨⟨Z747,(R (R (R (R Z4842 u14 14) u78 78) u102 102) u112 112),Z747,Z747⟩,⟨(R u32 Z1560 32),(R Z6226 u116 116),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2507,Z7637,Z2507,Z2507⟩,Z3575⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3877,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1056 117),(R Z5107 u109 109),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1862 68),(R Z6646 u116 116),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2817 53),Z7820,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z329,Z4294,Z329,Z329⟩,⟨(R u32 Z1191 32),Z5575,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u57 Z2086 57),(R Z6980 u116 116),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u124 (R u121 Z3026 121) 124)⟩,⟨⟨(R u16 (R u4 Z551 4) 16),(R (R Z4767 u14 14) u78 78),(R u16 (R u4 Z551 4) 16),(R u16 (R u4 Z551 4) 16)⟩,⟨(R u124 Z1435 124),Z5962,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R u46 Z2350 46),(R Z7282 u64 64),(R u46 Z2350 46),(R u46 Z2350 46)⟩,Z3378⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4861 u14 14) u78 78) u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1602 u91 91) u96 96),Z6366,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z7665 u116 116),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3632⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R (R Z3990 u14 14) u78 78) u91 91),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1099,(R Z5228 u112 112),Z1099,Z1099⟩,⟨Z1982,Z6745,Z1982,Z1982⟩,Z2857⟩,⟨⟨(R u68 Z366 68),Z4420,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1234 u96 96),(R (R Z5689 u102 102) u112 112),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2166,Z7042,Z2166,Z2166⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R Z620 u14 14),(R (R Z4793 u14 14) u78 78),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1485,Z6034,Z1485,Z1485⟩,⟨Z2406,Z7492,Z2406,Z2406⟩,Z3428⟩,⟨⟨Z903,(R (R (R Z4879 u14 14) u78 78) u109 109),Z903,Z903⟩,⟨(R u65 Z1698 65),Z6430,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2679,Z7691,Z2679,Z2679⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3786,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z967 u91 91),Z4946,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1789,Z6506,Z1789,Z1789⟩,⟨(R u117 Z2744 117),Z7743,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4046 u14 14) u78 78),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1130,(R Z5430 u91 91),Z1130,Z1130⟩,⟨Z2020,Z6871,Z2020,Z2020⟩,(R u57 Z2921 57)⟩,⟨⟨Z436,Z4708,Z436,Z436⟩,⟨Z1316,(R Z5772 u112 112),Z1316,Z1316⟩,⟨Z2225,Z7146,Z2225,Z2225⟩,Z3256⟩,⟨⟨(R u16 Z714 16),(R (R Z4817 u14 14) u78 78),(R u16 Z714 16),(R u16 Z714 16)⟩,⟨(R (R Z1547 u78 78) u96 96),Z6146,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R (R Z2449 u109 109) u112 112),(R Z7576 u116 116),(R (R Z2449 u109 109) u112 112),(R (R Z2449 u109 109) u112 112)⟩,Z3506⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3830,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1004 68),Z5028,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1828 4),Z6578,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2763 53),(R Z7786 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z303,Z4198,Z303,Z303⟩,⟨Z1169,(R Z5528 u102 102),Z1169,Z1169⟩,⟨Z2047,Z6920,Z2047,Z2047⟩,(R u57 Z2951 57)⟩,⟨⟨Z517,(R (R Z4752 u14 14) u78 78),Z517,Z517⟩,⟨Z1349,(R Z5842 u112 112),Z1349,Z1349⟩,⟨(R Z2268 u60 60),(R Z7237 u64 64),(R Z2268 u60 60),(R Z2268 u60 60)⟩,Z3339⟩,⟨⟨Z751,(R (R (R Z4847 u14 14) u78 78) u102 102),Z751,Z751⟩,⟨Z1564,Z6250,Z1564,Z1564⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7647,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3585⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3882,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u117 Z1064 117),Z5156,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u53 Z1885 53),Z6662,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2821 53),Z7834,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z334,Z4312,Z334,Z334⟩,⟨Z1205,(R (R Z5656 u102 102) u112 112),Z1205,Z1205⟩,⟨(R u121 Z2117 121),Z6989,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z3037 121)⟩,⟨⟨(R u4 Z560 4),(R (R (R Z4776 u14 14) u78 78) u109 109),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1450,Z5982,Z1450,Z1450⟩,⟨(R u46 Z2356 46),Z7334,(R u46 Z2356 46),(R u46 Z2356 46)⟩,Z3385⟩,⟨⟨(R u65 Z851 65),(R (R Z4866 u14 14) u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u32 (R u16 Z1612 16) 32),Z6382,(R u32 (R u16 Z1612 16) 32),(R u32 (R u16 Z1612 16) 32)⟩,⟨Z2635,(R Z7671 u116 116),Z2635,Z2635⟩,Z3642⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R (R Z4004 u14 14) u78 78) u102 102),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1107,(R (R Z5285 u109 109) u112 112),Z1107,Z1107⟩,⟨Z1992,Z6820,Z1992,Z1992⟩,(R Z2881 u64 64)⟩,⟨⟨(R u68 Z379 68),Z4586,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u57 Z1248 57),(R Z5703 u102 102),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2186 u122 122),Z7089,(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨Z637,(R (R Z4798 u14 14) u78 78),Z637,Z637⟩,⟨Z1498,Z6054,Z1498,Z1498⟩,⟨Z2411,Z7506,Z2411,Z2411⟩,Z3445⟩,⟨⟨Z914,(R (R (R Z4884 u14 14) u78 78) u112 112),Z914,Z914⟩,⟨Z1729,Z6450,Z1729,Z1729⟩,⟨(R u53 Z2725 53),Z7702,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3794,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z973 4),(R Z4971 u109 109),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1803,(R Z6526 u116 116),Z1803,Z1803⟩,⟨(R u117 Z2749 117),Z7756,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z228,Z4098,Z228,Z228⟩,⟨Z1137,(R Z5479 u91 91),Z1137,Z1137⟩,⟨Z2024,Z6885,Z2024,Z2024⟩,(R u57 Z2929 57)⟩,⟨⟨(R Z466 u14 14),(R (R Z4737 u14 14) u78 78),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1325,Z5784,Z1325,Z1325⟩,⟨Z2234,(R Z7170 u116 116),Z2234,Z2234⟩,Z3260⟩,⟨⟨Z718,(R (R Z4821 u14 14) u78 78),Z718,Z718⟩,⟨(R (R Z1552 u78 78) u96 96),Z6170,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u46 Z2456 46),(R Z7586 u116 116),(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3538⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3841,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1018 u116 116),Z5042,(R Z1018 u116 116),(R Z1018 u116 116)⟩,⟨(R u4 Z1836 4),Z6606,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2784 117),(R (R Z7796 u64 64) u116 116),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z315,(R Z4226 u112 112),Z315,Z315⟩,⟨Z1177,(R Z5551 u109 109),Z1177,Z1177⟩,⟨Z2056,Z6929,Z2056,Z2056⟩,(R u57 Z2955 57)⟩,⟨⟨Z532,(R (R Z4757 u14 14) u78 78),Z532,Z532⟩,⟨Z1364,Z5856,Z1364,Z1364⟩,⟨(R u124 Z2278 124),Z7245,(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3353⟩,⟨⟨(R Z755 u80 80),(R (R (R Z4852 u14 14) u78 78) u112 112),(R Z755 u80 80),(R Z755 u80 80)⟩,⟨Z1571,Z6266,Z1571,Z1571⟩,⟨Z2575,Z7653,Z2575,Z2575⟩,Z3593⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3886,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1076,Z5181,Z1076,Z1076⟩,⟨Z1928,(R Z6686 u64 64),Z1928,Z1928⟩,⟨(R u117 Z2835 117),(R (R Z7842 u64 64) u116 116),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4366 u91 91),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1215,(R Z5671 u102 102),Z1215,Z1215⟩,⟨(R Z2131 u109 109),Z7009,(R Z2131 u109 109),(R Z2131 u109 109)⟩,(R u124 Z3088 124)⟩,⟨⟨(R u68 Z574 68),(R (R (R Z4784 u14 14) u78 78) u91 91),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1469,Z5998,Z1469,Z1469⟩,⟨(R u46 Z2365 46),Z7347,(R u46 Z2365 46),(R u46 Z2365 46)⟩,Z3415⟩,⟨⟨Z882,(R (R Z4870 u14 14) u78 78),Z882,Z882⟩,⟨(R u32 (R u16 Z1620 16) 32),Z6402,(R u32 (R u16 Z1620 16) 32),(R u32 (R u16 Z1620 16) 32)⟩,⟨(R Z2660 u116 116),(R Z7676 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3651⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4014 u14 14) u78 78),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1117,Z5302,Z1117,Z1117⟩,⟨Z2004,(R Z6827 u116 116),Z2004,Z2004⟩,Z2905⟩,⟨⟨(R u1 Z392 1),(R Z4650 u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1279 121),Z5724,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2196,Z7112,Z2196,Z2196⟩,Z3199⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R (R (R Z4803 u14 14) u78 78) u91 91),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨(R u32 Z1502 32),Z6074,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2415,Z7516,Z2415,Z2415⟩,Z3471⟩,⟨⟨Z922,(R (R Z4889 u14 14) u78 78),Z922,Z922⟩,⟨Z1738,Z6466,Z1738,Z1738⟩,⟨(R u53 Z2731 53),Z7712,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3749,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z940,(R (R Z4896 u14 14) u78 78),Z940,Z940⟩,⟨(R Z1763 u102 102),(R Z6489 u64 64),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u117 Z2737 117),(R Z7721 u116 116),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u1 Z186 1),(R (R (R Z4023 u14 14) u78 78) u112 112),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1123,Z5376,Z1123,Z1123⟩,⟨Z2010,Z6843,Z2010,Z2010⟩,(R Z2910 u116 116)⟩,⟨⟨(R u65 Z421 65),Z4686,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1300,(R Z5734 u112 112),Z1300,Z1300⟩,⟨Z2216,(R Z7126 u116 116),Z2216,Z2216⟩,Z3211⟩,⟨⟨(R u16 Z707 16),(R (R (R Z4808 u14 14) u78 78) u91 91),(R u16 Z707 16),(R u16 Z707 16)⟩,⟨(R u32 Z1511 32),Z6106,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2421,Z7536,Z2421,Z2421⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3803,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z984 4),(R Z5005 u112 112),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1815,Z6544,Z1815,Z1815⟩,⟨(R u53 Z2755 53),(R (R Z7768 u64 64) u116 116),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R (R Z276 u78 78) u102 102),Z4166,(R (R Z276 u78 78) u102 102),(R (R Z276 u78 78) u102 102)⟩,⟨Z1157,(R Z5498 u91 91),Z1157,Z1157⟩,⟨Z2029,Z6906,Z2029,Z2029⟩,(R u121 Z2939 121)⟩,⟨⟨(R Z491 u78 78),(R (R (R Z4744 u14 14) u78 78) u112 112),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R Z1337 u122 122),(R Z5801 u112 112),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2241,Z7182,Z2241,Z2241⟩,(R u124 Z3295 124)⟩,⟨⟨Z744,(R (R (R Z4839 u14 14) u78 78) u102 102),Z744,Z744⟩,⟨(R u32 Z1557 32),Z6206,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u46 (R u16 Z2467 16) 46),(R Z7611 u64 64),(R u46 (R u16 Z2467 16) 46),(R u46 (R u16 Z2467 16) 46)⟩,Z3568⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3873,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1041 53),Z5072,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u68 Z1853 68),(R Z6628 u64 64),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2808 53),(R Z7806 u116 116),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z323,(R Z4254 u91 91),Z323,Z323⟩,⟨Z1182,(R Z5568 u112 112),Z1182,Z1182⟩,⟨(R Z2081 u112 112),(R Z6970 u64 64),(R Z2081 u112 112),(R Z2081 u112 112)⟩,(R u57 Z3013 57)⟩,⟨⟨(R Z545 u91 91),(R (R Z4762 u14 14) u78 78),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u32 Z1400 32),(R Z5947 u116 116),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u46 Z2302 46),Z7266,(R u46 Z2302 46),(R u46 Z2302 46)⟩,Z3373⟩,⟨⟨(R u32 (R u16 Z777 16) 32),(R (R Z4858 u14 14) u78 78),(R u32 (R u16 Z777 16) 32),(R u32 (R u16 Z777 16) 32)⟩,⟨Z1599,Z6354,Z1599,Z1599⟩,⟨Z2583,Z7660,Z2583,Z2583⟩,Z3615⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z3982 u14 14) u78 78),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1093,Z5207,Z1093,Z1093⟩,⟨Z1947,(R Z6730 u64 64),Z1947,Z1947⟩,(R u117 Z2846 117)⟩,⟨⟨(R u16 (R u4 Z352 4) 16),Z4404,(R u16 (R u4 Z352 4) 16),(R u16 (R u4 Z352 4) 16)⟩,⟨(R Z1230 u96 96),(R (R Z5686 u102 102) u109 109),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2151,(R Z7026 u64 64),Z2151,Z2151⟩,(R u124 (R (R Z3102 u116 116) u122 122) 124)⟩,⟨⟨(R u68 Z592 68),(R (R Z4790 u14 14) u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1476,(R Z6022 u116 116),Z1476,Z1476⟩,⟨Z2403,(R Z7387 u64 64),Z2403,Z2403⟩,Z3424⟩,⟨⟨Z895,(R (R (R (R Z4876 u14 14) u78 78) u109 109) u112 112),Z895,Z895⟩,⟨(R u65 Z1689 65),Z6418,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2667,(R Z7686 u64 64),Z2667,Z2667⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3776,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z956,Z4911,Z956,Z956⟩,⟨Z1782,Z6494,Z1782,Z1782⟩,⟨(R u117 Z2741 117),(R Z7731 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4031 u14 14) u78 78),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1127,Z5414,Z1127,Z1127⟩,⟨Z2014,Z6860,Z2014,Z2014⟩,(R u57 Z2917 57)⟩,⟨⟨(R u65 Z428 65),Z4692,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1310,(R Z5764 u109 109),Z1310,Z1310⟩,⟨Z2221,(R Z7136 u64 64),Z2221,Z2221⟩,(R Z3235 u64 64)⟩,⟨⟨(R u16 Z711 16),(R (R (R Z4814 u14 14) u78 78) u102 102),(R u16 Z711 16),(R u16 Z711 16)⟩,⟨Z1533,Z6130,Z1533,Z1533⟩,⟨Z2446,(R Z7556 u64 64),Z2446,Z2446⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3827,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z990 4),Z5017,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1822 4),(R Z6564 u116 116),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2759 53),Z7782,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z289,Z4188,Z289,Z289⟩,⟨Z1163,(R Z5521 u102 102),Z1163,Z1163⟩,⟨Z2038,Z6911,Z2038,Z2038⟩,(R u121 Z2943 121)⟩,⟨⟨Z512,(R (R Z4749 u14 14) u78 78),Z512,Z512⟩,⟨Z1344,(R (R Z5822 u109 109) u112 112),Z1344,Z1344⟩,⟨Z2264,Z7229,Z2264,Z2264⟩,Z3323⟩,⟨⟨Z748,(R (R (R Z4843 u14 14) u78 78) u102 102),Z748,Z748⟩,⟨(R u32 Z1561 32),Z6238,(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7640,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3577⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3879,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1058 117),Z5109,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1871,(R Z6650 u64 64),Z1871,Z1871⟩,⟨(R u53 Z2818 53),(R Z7821 u116 116),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z330,Z4308,Z330,Z330⟩,⟨(R u32 Z1197 32),Z5576,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u57 Z2089 57),(R Z6981 u64 64),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u124 (R u121 Z3027 121) 124)⟩,⟨⟨(R u4 Z554 4),(R (R (R Z4769 u14 14) u78 78) u91 91),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u124 Z1436 124),Z5966,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u46 Z2351 46),(R Z7290 u116 116),(R u46 Z2351 46),(R u46 Z2351 46)⟩,Z3380⟩,⟨⟨(R u65 Z840 65),(R (R Z4862 u14 14) u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1603 u96 96),Z6370,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2613,(R Z7666 u64 64),Z2613,Z2613⟩,Z3633⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R (R Z3991 u14 14) u78 78) u91 91),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1100,Z5234,Z1100,Z1100⟩,⟨Z1984,(R Z6778 u64 64),Z1984,Z1984⟩,Z2859⟩,⟨⟨(R u68 Z367 68),(R Z4475 u102 102),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1235,(R (R Z5691 u102 102) u112 112),Z1235,Z1235⟩,⟨Z2177,Z7047,Z2177,Z2177⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R Z621 u14 14),(R (R Z4794 u14 14) u78 78),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1495,Z6038,Z1495,Z1495⟩,⟨Z2407,(R Z7500 u64 64),Z2407,Z2407⟩,Z3430⟩,⟨⟨Z908,(R (R (R Z4881 u14 14) u78 78) u109 109),Z908,Z908⟩,⟨(R u65 Z1700 65),(R Z6442 u116 116),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2690 u60 60),Z7694,(R Z2690 u60 60),(R Z2690 u60 60)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3787,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z968 u91 91),Z4951,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1790,Z6510,Z1790,Z1790⟩,⟨(R u117 Z2745 117),(R Z7747 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4048 u14 14) u78 78),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1134,(R Z5462 u91 91),Z1134,Z1134⟩,⟨Z2021,(R Z6873 u64 64),Z2021,Z2021⟩,(R u57 Z2922 57)⟩,⟨⟨Z440,(R (R Z4733 u14 14) u78 78),Z440,Z440⟩,⟨Z1317,(R Z5773 u112 112),Z1317,Z1317⟩,⟨Z2228,Z7160,Z2228,Z2228⟩,Z3257⟩,⟨⟨(R u16 Z715 16),(R (R (R Z4818 u14 14) u78 78) u109 109),(R u16 Z715 16),(R u16 Z715 16)⟩,⟨(R Z1548 u96 96),Z6150,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R (R Z2450 u109 109) u112 112),(R Z7577 u64 64),(R (R Z2450 u109 109) u112 112),(R (R Z2450 u109 109) u112 112)⟩,Z3527⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3832,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1008 68),(R (R Z5029 u109 109) u112 112),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1831 4),Z6582,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2780 117),Z7788,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z304,Z4210,Z304,Z304⟩,⟨Z1172,(R Z5535 u112 112),Z1172,Z1172⟩,⟨Z2050,Z6923,Z2050,Z2050⟩,(R u57 Z2952 57)⟩,⟨⟨Z518,(R (R (R Z4753 u14 14) u78 78) u91 91),Z518,Z518⟩,⟨Z1358,(R Z5846 u112 112),Z1358,Z1358⟩,⟨Z2270,Z7241,Z2270,Z2270⟩,Z3341⟩,⟨⟨(R Z752 u80 80),(R (R (R Z4848 u14 14) u78 78) u102 102),(R Z752 u80 80),(R Z752 u80 80)⟩,⟨Z1566,Z6254,Z1566,Z1566⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7649,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3586⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3883,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u117 Z1065 117),(R Z5157 u109 109),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 Z1909 117),(R Z6666 u116 116),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2822 53),(R Z7836 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4314 u91 91),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1209,(R Z5657 u102 102),Z1209,Z1209⟩,⟨(R u121 Z2119 121),(R Z7000 u64 64),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z3039 121)⟩,⟨⟨(R u4 Z561 4),(R (R (R Z4777 u14 14) u78 78) u112 112),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1453,Z5986,Z1453,Z1453⟩,⟨(R u46 Z2359 46),Z7337,(R u46 Z2359 46),(R u46 Z2359 46)⟩,Z3386⟩,⟨⟨(R u65 Z854 65),(R (R Z4867 u14 14) u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u32 (R u16 Z1614 16) 32),(R Z6394 u116 116),(R u32 (R u16 Z1614 16) 32),(R u32 (R u16 Z1614 16) 32)⟩,⟨Z2639,(R Z7672 u64 64),Z2639,Z2639⟩,Z3644⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4005 u14 14) u78 78),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1113,(R Z5288 u109 109),Z1113,Z1113⟩,⟨Z1995,Z6821,Z1995,Z1995⟩,(R Z2883 u64 64)⟩,⟨⟨(R Z384 u80 80),Z4588,(R Z384 u80 80),(R Z384 u80 80)⟩,⟨(R u121 Z1268 121),(R Z5717 u109 109),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2187 u110 110) u122 122),Z7101,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨Z639,(R (R (R Z4799 u14 14) u78 78) u91 91),Z639,Z639⟩,⟨Z1499,Z6058,Z1499,Z1499⟩,⟨Z2412,(R Z7510 u116 116),Z2412,Z2412⟩,Z3446⟩,⟨⟨Z915,(R (R (R Z4885 u14 14) u78 78) u112 112),Z915,Z915⟩,⟨Z1734,Z6454,Z1734,Z1734⟩,⟨(R u53 Z2726 53),(R Z7703 u116 116),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3727⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3795,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z976 4),Z4978,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1805,(R Z6530 u64 64),Z1805,Z1805⟩,⟨(R u117 Z2751 117),(R Z7758 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z249 u14 14),Z4124,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1146,(R Z5480 u91 91),Z1146,Z1146⟩,⟨Z2025,Z6895,Z2025,Z2025⟩,(R u121 Z2935 121)⟩,⟨⟨Z476,(R (R (R Z4739 u14 14) u78 78) u102 102),Z476,Z476⟩,⟨Z1326,Z5788,Z1326,Z1326⟩,⟨Z2235,(R (R Z7172 u64 64) u116 116),Z2235,Z2235⟩,Z3261⟩,⟨⟨Z721,(R (R Z4822 u14 14) u78 78),Z721,Z721⟩,⟨Z1553,Z6186,Z1553,Z1553⟩,⟨(R u46 (R u16 Z2458 16) 46),(R Z7587 u64 64),(R u46 (R u16 Z2458 16) 46),(R u46 (R u16 Z2458 16) 46)⟩,Z3540⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3854,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1023,Z5046,Z1023,Z1023⟩,⟨(R u4 Z1837 4),Z6610,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2786 117),Z7797,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z316,Z4230,Z316,Z316⟩,⟨Z1178,(R Z5552 u112 112),Z1178,Z1178⟩,⟨Z2062,(R Z6931 u64 64),Z2062,Z2062⟩,(R u57 Z2956 57)⟩,⟨⟨(R Z540 u91 91),(R (R Z4758 u14 14) u78 78),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1367,Z5859,Z1367,Z1367⟩,⟨(R u124 Z2282 124),Z7251,(R u124 Z2282 124),(R u124 Z2282 124)⟩,Z3355⟩,⟨⟨(R Z756 u80 80),(R (R Z4853 u14 14) u78 78),(R Z756 u80 80),(R Z756 u80 80)⟩,⟨Z1572,Z6270,Z1572,Z1572⟩,⟨Z2576,Z7654,Z2576,Z2576⟩,Z3594⟩⟩,⟨⟨⟨(R u68 Z159 68),(R (R Z3974 u14 14) u78 78),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1081,Z5182,Z1081,Z1081⟩,⟨(R u46 Z1935 46),(R Z6702 u116 116),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u117 Z2836 117),(R Z7847 u64 64),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u16 (R u4 Z345 4) 16),(R Z4368 u91 91),(R u16 (R u4 Z345 4) 16),(R u16 (R u4 Z345 4) 16)⟩,⟨Z1218,(R (R Z5672 u102 102) u109 109),Z1218,Z1218⟩,⟨Z2136,Z7010,Z2136,Z2136⟩,(R u124 Z3097 124)⟩,⟨⟨(R u68 Z580 68),(R (R Z4785 u14 14) u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1470,Z6002,Z1470,Z1470⟩,⟨(R u46 (R Z2372 u14 14) 46),(R Z7361 u64 64),(R u46 (R Z2372 u14 14) 46),(R u46 (R Z2372 u14 14) 46)⟩,Z3417⟩,⟨⟨Z885,(R (R Z4871 u14 14) u78 78),Z885,Z885⟩,⟨(R u32 (R u16 Z1623 16) 32),Z6406,(R u32 (R u16 Z1623 16) 32),(R u32 (R u16 Z1623 16) 32)⟩,⟨(R Z2661 u116 116),(R Z7677 u64 64),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3675⟩⟩,⟨⟨⟨Z175,(R (R (R Z4018 u14 14) u78 78) u109 109),Z175,Z175⟩,⟨Z1118,Z5306,Z1118,Z1118⟩,⟨Z2005,(R Z6828 u64 64),Z2005,Z2005⟩,(R Z2906 u116 116)⟩,⟨⟨(R u1 Z396 1),(R Z4652 u112 112),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u121 Z1280 121),(R (R Z5725 u109 109) u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2198,Z7115,Z2198,Z2198⟩,(R (R Z3205 u110 110) u122 122)⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R (R Z4804 u14 14) u78 78) u91 91),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨(R u32 Z1504 32),Z6078,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2416,(R Z7520 u116 116),Z2416,Z2416⟩,Z3472⟩,⟨⟨Z926,(R (R Z4890 u14 14) u78 78),Z926,Z926⟩,⟨Z1746,Z6470,Z1746,Z1746⟩,⟨(R u53 Z2732 53),Z7713,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3756,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z941,(R (R Z4897 u14 14) u78 78),Z941,Z941⟩,⟨(R Z1764 u102 102),(R Z6490 u64 64),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u117 Z2738 117),(R Z7722 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z202 65),(R (R (R Z4024 u14 14) u78 78) u112 112),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1124,Z5381,Z1124,Z1124⟩,⟨Z2011,(R Z6847 u64 64),Z2011,Z2011⟩,(R Z2911 u116 116)⟩,⟨⟨(R u65 Z422 65),Z4688,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1302,(R Z5737 u112 112),Z1302,Z1302⟩,⟨Z2217,Z7128,Z2217,Z2217⟩,(R Z3232 u64 64)⟩,⟨⟨(R u16 Z708 16),(R (R (R Z4809 u14 14) u78 78) u91 91),(R u16 Z708 16),(R u16 Z708 16)⟩,⟨(R u32 Z1513 32),Z6114,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2423,(R Z7538 u64 64),Z2423,Z2423⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3806,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z986 4),Z5011,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1816,Z6546,Z1816,Z1816⟩,⟨(R u53 Z2756 53),Z7770,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R (R Z279 u78 78) u102 102),Z4170,(R (R Z279 u78 78) u102 102),(R (R Z279 u78 78) u102 102)⟩,⟨Z1158,(R Z5501 u91 91),Z1158,Z1158⟩,⟨Z2030,Z6908,Z2030,Z2030⟩,(R u121 Z2940 121)⟩,⟨⟨(R Z492 u78 78),(R (R Z4745 u14 14) u78 78),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R Z1338 u122 122),Z5802,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2242,Z7185,Z2242,Z2242⟩,(R u124 Z3301 124)⟩,⟨⟨Z745,(R (R (R Z4840 u14 14) u78 78) u102 102),Z745,Z745⟩,⟨(R u32 Z1558 32),Z6210,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u46 (R u16 Z2469 16) 46),(R Z7617 u64 64),(R u46 (R u16 Z2469 16) 46),(R u46 (R u16 Z2469 16) 46)⟩,Z3570⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3874,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1043 53),Z5074,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u68 Z1857 68),Z6630,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2809 53),(R Z7807 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z327,Z4260,Z327,Z327⟩,⟨(R u32 Z1184 32),(R Z5570 u112 112),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R (R Z2082 u102 102) u112 112),Z6973,(R (R Z2082 u102 102) u112 112),(R (R Z2082 u102 102) u112 112)⟩,(R u57 Z3014 57)⟩,⟨⟨Z546,(R (R Z4763 u14 14) u78 78),Z546,Z546⟩,⟨(R u32 Z1405 32),Z5954,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2321,Z7272,Z2321,Z2321⟩,Z3375⟩,⟨⟨(R u32 (R u16 Z778 16) 32),(R (R Z4859 u14 14) u78 78),(R u32 (R u16 Z778 16) 32),(R u32 (R u16 Z778 16) 32)⟩,⟨(R (R Z1600 u91 91) u96 96),Z6358,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R (R Z2607 u116 116) u122 122),Z7661,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,Z3619⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z3986 u14 14) u78 78),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1097,(R (R Z5215 u91 91) u112 112),Z1097,Z1097⟩,⟨Z1977,Z6740,Z1977,Z1977⟩,(R u117 Z2847 117)⟩,⟨⟨(R u4 Z353 4),Z4416,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1232 u96 96),(R (R Z5687 u102 102) u112 112),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u46 Z2154 46),(R Z7034 u116 116),(R u46 Z2154 46),(R u46 Z2154 46)⟩,Z3105⟩,⟨⟨Z599,(R (R (R Z4791 u14 14) u78 78) u109 109),Z599,Z599⟩,⟨Z1478,(R Z6028 u64 64),Z1478,Z1478⟩,⟨Z2404,(R Z7395 u116 116),Z2404,Z2404⟩,Z3425⟩,⟨⟨Z897,(R (R (R Z4877 u14 14) u78 78) u109 109),Z897,Z897⟩,⟨(R u65 Z1692 65),Z6422,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2672,(R (R Z7687 u64 64) u116 116),Z2672,Z2672⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3778,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z964 u91 91),Z4920,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1787,Z6498,Z1787,Z1787⟩,⟨(R u117 Z2742 117),Z7736,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4036 u14 14) u78 78),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1128,Z5417,Z1128,Z1128⟩,⟨Z2016,(R Z6862 u64 64),Z2016,Z2016⟩,(R u57 Z2918 57)⟩,⟨⟨(R u65 Z430 65),Z4704,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1311,(R Z5766 u109 109),Z1311,Z1311⟩,⟨Z2222,Z7139,Z2222,Z2222⟩,Z3237⟩,⟨⟨(R u16 Z712 16),(R (R Z4815 u14 14) u78 78),(R u16 Z712 16),(R u16 Z712 16)⟩,⟨Z1535,Z6134,Z1535,Z1535⟩,⟨Z2447,(R (R Z7566 u64 64) u116 116),Z2447,Z2447⟩,Z3501⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3828,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z999 68),Z5020,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1825 4),(R Z6568 u64 64),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2760 53),Z7784,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z301,Z4190,Z301,Z301⟩,⟨Z1164,(R (R Z5524 u102 102) u109 109),Z1164,Z1164⟩,⟨Z2042,Z6914,Z2042,Z2042⟩,(R u121 Z2944 121)⟩,⟨⟨Z514,(R (R Z4750 u14 14) u78 78),Z514,Z514⟩,⟨Z1346,(R Z5838 u112 112),Z1346,Z1346⟩,⟨(R Z2266 u60 60),Z7232,(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3327⟩,⟨⟨Z749,(R (R (R Z4844 u14 14) u78 78) u102 102),Z749,Z749⟩,⟨(R u32 Z1562 32),Z6242,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7641 u116 116),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3579⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3880,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u117 Z1059 117),Z5114,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u53 Z1874 53),(R Z6652 u64 64),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2819 53),(R Z7822 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z332,Z4310,Z332,Z332⟩,⟨(R u32 Z1200 32),Z5583,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u57 Z2095 57),Z6983,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u124 (R u121 Z3028 121) 124)⟩,⟨⟨(R u4 Z555 4),(R (R (R Z4772 u14 14) u78 78) u102 102),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R Z1441 u91 91) u96 96),Z5974,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u46 Z2353 46),(R Z7291 u64 64),(R u46 Z2353 46),(R u46 Z2353 46)⟩,Z3382⟩,⟨⟨(R u65 Z845 65),(R (R Z4863 u14 14) u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1604 u91 91) u96 96),Z6374,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2623,Z7667,Z2623,Z2623⟩,Z3635⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z3994 u14 14) u78 78),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1102,(R Z5254 u102 102),Z1102,Z1102⟩,⟨Z1985,Z6803,Z1985,Z1985⟩,Z2878⟩,⟨⟨(R u68 Z372 68),Z4530,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u57 Z1239 57),(R (R Z5692 u102 102) u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2183 u110 110) u122 122),Z7062,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R Z622 u14 14),(R (R Z4795 u14 14) u78 78),(R Z622 u14 14),(R Z622 u14 14)⟩,⟨Z1496,Z6046,Z1496,Z1496⟩,⟨Z2408,Z7501,Z2408,Z2408⟩,Z3441⟩,⟨⟨Z911,(R (R (R Z4882 u14 14) u78 78) u109 109),Z911,Z911⟩,⟨Z1706,(R Z6446 u64 64),Z1706,Z1706⟩,⟨(R Z2692 u60 60),(R Z7696 u64 64),(R Z2692 u60 60),(R Z2692 u60 60)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3789,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z969 u91 91),(R Z4956 u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1799,Z6514,Z1799,Z1799⟩,⟨(R u117 Z2747 117),(R Z7753 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4062 u91 91),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1135,(R (R Z5465 u91 91) u109 109),Z1135,Z1135⟩,⟨Z2022,(R (R Z6883 u64 64) u116 116),Z2022,Z2022⟩,(R u57 Z2927 57)⟩,⟨⟨(R Z461 u14 14),(R (R Z4735 u14 14) u78 78),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1319,Z5778,Z1319,Z1319⟩,⟨Z2230,(R Z7161 u116 116),Z2230,Z2230⟩,Z3258⟩,⟨⟨Z716,(R (R (R Z4819 u14 14) u78 78) u112 112),Z716,Z716⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z6162 u116 116),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R (R Z2451 u109 109) u112 112),Z7578,(R (R Z2451 u109 109) u112 112),(R (R Z2451 u109 109) u112 112)⟩,Z3531⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3835,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1010 68),(R Z5035 u109 109),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1833 4),(R Z6594 u116 116),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2781 117),(R Z7790 u64 64),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z306,Z4218,Z306,Z306⟩,⟨Z1175,Z5538,Z1175,Z1175⟩,⟨Z2052,Z6924,Z2052,Z2052⟩,(R u57 Z2953 57)⟩,⟨⟨Z523,(R (R Z4754 u14 14) u78 78),Z523,Z523⟩,⟨Z1361,(R Z5849 u112 112),Z1361,Z1361⟩,⟨(R u124 Z2271 124),Z7242,(R u124 Z2271 124),(R u124 Z2271 124)⟩,Z3351⟩,⟨⟨(R Z753 u80 80),(R (R Z4849 u14 14) u78 78),(R Z753 u80 80),(R Z753 u80 80)⟩,⟨Z1568,Z6258,Z1568,Z1568⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7651 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3589⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3884,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u117 Z1067 117),(R Z5168 u109 109),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1913 117),(R Z6670 u64 64),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2833 117),(R Z7840 u116 116),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u16 (R u4 Z339 4) 16),(R Z4346 u91 91),(R u16 (R u4 Z339 4) 16),(R u16 (R u4 Z339 4) 16)⟩,⟨Z1211,(R (R Z5665 u102 102) u112 112),Z1211,Z1211⟩,⟨(R u121 Z2123 121),Z7003,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u124 Z3084 124)⟩,⟨⟨(R u16 (R u4 Z563 4) 16),(R (R Z4780 u14 14) u78 78),(R u16 (R u4 Z563 4) 16),(R u16 (R u4 Z563 4) 16)⟩,⟨Z1461,Z5990,Z1461,Z1461⟩,⟨(R u46 Z2360 46),Z7340,(R u46 Z2360 46),(R u46 Z2360 46)⟩,Z3412⟩,⟨⟨Z859,(R (R (R Z4868 u14 14) u78 78) u109 109),Z859,Z859⟩,⟨(R u32 Z1617 32),(R Z6398 u64 64),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2658,Z7673,Z2658,Z2658⟩,Z3647⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4006 u14 14) u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1114,(R Z5297 u112 112),Z1114,Z1114⟩,⟨Z1998,Z6823,Z1998,Z1998⟩,(R Z2884 u64 64)⟩,⟨⟨Z387,(R Z4592 u109 109),Z387,Z387⟩,⟨(R u121 Z1270 121),(R Z5718 u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2189,Z7107,Z2189,Z2189⟩,Z3158⟩,⟨⟨(R Z646 u78 78),(R (R (R (R Z4801 u14 14) u78 78) u91 91) u102 102),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1500,Z6062,Z1500,Z1500⟩,⟨Z2413,(R Z7511 u64 64),Z2413,Z2413⟩,Z3469⟩,⟨⟨Z916,(R (R (R Z4887 u14 14) u78 78) u112 112),Z916,Z916⟩,⟨Z1735,Z6458,Z1735,Z1735⟩,⟨(R u53 Z2728 53),(R Z7704 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3797,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z978 4),(R Z4998 u102 102),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1808,(R Z6532 u64 64),Z1808,Z1808⟩,⟨(R u117 Z2752 117),Z7760,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R Z250 u14 14),Z4126,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1151,(R (R Z5488 u91 91) u112 112),Z1151,Z1151⟩,⟨Z2026,Z6898,Z2026,Z2026⟩,(R u121 Z2936 121)⟩,⟨⟨(R Z487 u78 78),(R (R Z4740 u14 14) u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1328,(R (R Z5789 u109 109) u112 112),Z1328,Z1328⟩,⟨Z2236,Z7176,Z2236,Z2236⟩,Z3263⟩,⟨⟨Z723,(R (R Z4824 u14 14) u78 78),Z723,Z723⟩,⟨(R u32 Z1554 32),Z6190,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2459,(R Z7596 u64 64),Z2459,Z2459⟩,Z3543⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3861,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1027 53),(R Z5061 u102 102),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1838 4),Z6618,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2788 117),Z7800,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z317,Z4234,Z317,Z317⟩,⟨Z1179,(R (R Z5559 u109 109) u112 112),Z1179,Z1179⟩,⟨(R (R Z2077 u102 102) u112 112),Z6956,(R (R Z2077 u102 102) u112 112),(R (R Z2077 u102 102) u112 112)⟩,(R u57 Z3010 57)⟩,⟨⟨Z541,(R (R Z4759 u14 14) u78 78),Z541,Z541⟩,⟨Z1394,Z5862,Z1394,Z1394⟩,⟨(R u124 Z2284 124),(R Z7256 u64 64),(R u124 Z2284 124),(R u124 Z2284 124)⟩,Z3357⟩,⟨⟨(R u32 (R u16 Z764 16) 32),(R (R Z4854 u14 14) u78 78),(R u32 (R u16 Z764 16) 32),(R u32 (R u16 Z764 16) 32)⟩,⟨Z1593,Z6274,Z1593,Z1593⟩,⟨Z2580,Z7657,Z2580,Z2580⟩,Z3596⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z3976 u14 14) u78 78),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1087,Z5186,Z1087,Z1087⟩,⟨Z1937,(R (R Z6710 u64 64) u116 116),Z1937,Z1937⟩,⟨(R u117 Z2843 117),(R (R Z7852 u64 64) u116 116),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z346 4),Z4398,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1221,(R (R (R Z5680 u102 102) u109 109) u112 112),Z1221,Z1221⟩,⟨(R u46 Z2143 46),Z7013,(R u46 Z2143 46),(R u46 Z2143 46)⟩,(R u124 (R (R Z3099 u116 116) u122 122) 124)⟩,⟨⟨(R u68 Z581 68),(R (R (R Z4787 u14 14) u78 78) u102 102),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1471,Z6006,Z1471,Z1471⟩,⟨(R u46 (R Z2374 u14 14) 46),Z7364,(R u46 (R Z2374 u14 14) 46),(R u46 (R Z2374 u14 14) 46)⟩,Z3418⟩,⟨⟨Z887,(R (R Z4872 u14 14) u78 78),Z887,Z887⟩,⟨(R (R u32 Z1628 32) u64 64),Z6410,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R Z2662 u116 116),Z7679,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3682⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R (R Z4020 u14 14) u78 78) u109 109),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1119,Z5309,Z1119,Z1119⟩,⟨Z2007,Z6831,Z2007,Z2007⟩,(R Z2907 u116 116)⟩,⟨⟨(R u1 Z398 1),(R Z4654 u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1282 u91 91),(R Z5728 u109 109),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2207,(R Z7117 u64 64),Z2207,Z2207⟩,(R Z3206 u122 122)⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R (R (R Z4805 u14 14) u78 78) u91 91) u109 109),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1505,Z6082,Z1505,Z1505⟩,⟨Z2417,Z7522,Z2417,Z2417⟩,Z3475⟩,⟨⟨Z928,(R (R Z4892 u14 14) u78 78),Z928,Z928⟩,⟨(R Z1760 u102 102),Z6474,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u53 Z2734 53),Z7715,(R u53 Z2734 53),(R u53 Z2734 53)⟩,Z3741⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27630 ok27630)
