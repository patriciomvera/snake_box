import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1
import Mathlib
namespace Q7.Orbit012347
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
def fstPort (b : Bool) : Nat := if b then 0 else 42
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [40,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [10,34,43,58]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [12,36,45,60]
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
    (degree : ∀ p ∈ [0,42,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012347
namespace Q7.Orbit012347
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

end Q7.Orbit012347
namespace Cert012347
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
end Cert012347
namespace Cert012347
open Q7.Orbit012347
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,42,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,31,35,37,38,41,47,55,59,61,62]
  else [3,5,6,9,15,17,18,20,23,24,27,29,30,33,39,51,53,54,57,63]
def which (s t x : Nat) := if x = 16 ∨ x = 40 then s else t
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
end Cert012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 42 44 48 = [0,1,2,3,4,7] := by decide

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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,42,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012347
open Q7.Orbit012347 Cert012347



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
private def s18280 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 918844283602698312) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879669903) (lf 17181327410) (lf 11879669903) (lf 11879669903)) (lf 1843423) (lf 3490145)) (node (node (lf 11476770955) (lf 7231862342004387381256) (lf 11476770955) (lf 11476770955)) (lf 21475369016) (lf 860261) (lf 900814488306475052)) (node (node (lf 954862087049461892) (lf 936845489046159374) (lf 954862087049461892) (lf 954862087049461892)) (lf 13893197963) (lf 1103514964915290292) (lf 900803496814116888)) (node (node (lf 10773132750418740527108) (lf 140753058922600) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 974919) (lf 3490079) (lf 8456241182))) (node (node (node (lf 872488965) (lf 950349691261059092) (lf 872488965) (lf 872488965)) (node (lf 63225878437907) (lf 130855037943876) (lf 63225878437907) (lf 63225878437907)) (lf 876647) (lf 3473785)) (node (node (lf 918828891447050372) (lf 1152999579327774732) (lf 918828891447050372) (lf 918828891447050372)) (lf 125908377215173) (lf 16846250155) (lf 109962102112320)) (node (node (lf 10330428896601853558792) (lf 93468420816916) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 936861435992506508) (lf 2056435) (lf 954857684640038940)) (node (node (lf 12416589989) (lf 1044949473765949476) (lf 12416589989) (lf 12416589989)) (lf 1630359) (lf 3195187) (lf 954857684640202796))) (node (node (node (lf 11074183301) (lf 116012436815920) (lf 11074183301) (lf 11074183301)) (node (lf 64325255864341) (lf 1071984268622545000) (lf 64325255864341) (lf 64325255864341)) (lf 1990819) (lf 10938990620)) (node (node (lf 149534520999944) (lf 7231862344203410636812) (lf 149534520999944) (lf 149534520999944)) (lf 15503777927) (lf 7449960527) (lf 83567178907672)) (node (node (lf 7969822190145161576584) (lf 8781695095570539806740) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 123709085573321) (lf 3162371) (lf 116553870213148)) (node (node (lf 10994736881380117200906) (lf 17181261866) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 15101272217) (lf 3342661) (lf 927840484519837748))) (node (node (node (lf 1677795333) (lf 17181696208) (lf 1677795333) (lf 1677795333)) (lf 1466519) (lf 15906676901) (lf 123158389325852)) (node (node (lf 46731190542357) (lf 936856484028383244) (lf 46731190542357) (lf 46731190542357)) (lf 128107668906181) (lf 16846332147) (lf 774702707247513624)) (node (node (lf 1288081172555055118) (lf 114361558630456) (lf 1288081172555055118) (lf 1288081172555055118)) (lf 102762974726248130400632852) (lf 3375385) (lf 98960341893150)) (node (node (lf 97318390292645) (lf 129754184122416) (lf 97318390292645) (lf 97318390292645)) (lf 2056403) (lf 3539279) (lf 116556688949306)))) (node (node (node (node (lf 1335429) (lf 1008918475173527628) (lf 1335429) (lf 1335429)) (node (lf 16040468623) (lf 13960151096) (lf 16040468623) (lf 16040468623)) (lf 1585320401457348696) (lf 3260771)) (node (node (lf 11476885643) (lf 97865662087176) (lf 11476885643) (lf 11476885643)) (lf 565315) (lf 128108541542600) (lf 107214463778868)) (node (node (lf 2080579607) (lf 127552879132686) (lf 2080579607) (lf 2080579607)) (lf 12249052438445024641036) (lf 2023667) (lf 3892559900)) (node (node (lf 12148121765) (lf 11006165028) (lf 12148121765) (lf 12148121765)) (lf 1777875) (lf 3260709) (lf 810742495222071340))) (node (node (node (lf 1409392645) (lf 14161674400) (lf 1409392645) (lf 1409392645)) (node (lf 16308936883) (lf 16376266868) (lf 16308936883) (lf 16308936883)) (lf 1925349) (lf 3219847)) (node (node (lf 1171471) (lf 1153002877862707212) (lf 1171471) (lf 1171471)) (lf 8412670172896167502018) (lf 7315742765) (lf 112163272884288)) (node (node (lf 10330573028832560971784) (lf 8707655917696434176020) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 12322920488879339946054) (lf 16846332141) (lf 98960341893148)) (node (node (lf 15637880997) (lf 114361557778470) (lf 15637880997) (lf 15637880997)) (lf 729173) (lf 3391803) (lf 900814491930394668))) (node (node (node (lf 1006706695) (lf 14161477688) (lf 1006706695) (lf 1006706695)) (node (lf 134702322573461) (lf 1153052362329145452) (lf 134702322573461) (lf 134702322573461)) (lf 7047258149) (lf 98966985670684)) (node (node (lf 1204243) (lf 96766418878476) (lf 1204243) (lf 1204243)) (lf 48933166948361) (lf 16040943823) (lf 774702701744472088)) (node (node (lf 1946378251) (lf 11409817642) (lf 1946378251) (lf 1946378251)) (lf 123159329751240) (lf 3326211) (lf 1008916274136809500)) (node (node (lf 1417261) (lf 8707664940288851722288) (lf 1417261) (lf 1417261)) (lf 761883) (lf 3457353) (lf 900818889976905780))) (node (node (node (lf 10268778631) (lf 140753327775852) (lf 10268778631) (lf 10268778631)) (lf 35737953542169) (lf 1892455) (lf 10939219998)) (node (node (lf 46732801187861) (lf 1098992667683880972) (lf 46732801187861) (lf 46732801187861)) (lf 7969930299079227113608) (lf 2007157) (lf 810731504266543128)) (node (node (lf 15033704600) (lf 15570567272) (lf 15033704600) (lf 15033704600)) (lf 134704738771093) (lf 3490073) (lf 98964502642718)) (node (node (lf 130303739125925) (lf 936856486444302384) (lf 130303739125925) (lf 130303739125925)) (lf 2056347) (lf 3473749) (lf 1008916274136809536)))) (node (node (node (node (lf 1597575) (lf 87970326241292) (lf 1597575) (lf 1597575)) (node (lf 1958031) (lf 17181376568) (lf 1958031) (lf 1958031)) (lf 141302345441489) (lf 3375473)) (node (node (lf 1946263557) (lf 127552476479496) (lf 1946263557) (lf 1946263557)) (lf 1613893) (lf 7181262891) (lf 107214463828020)) (node (node (lf 10268893331) (lf 17181032462) (lf 10268893331) (lf 10268893331)) (lf 114912724082829) (lf 1693418338862825560) (lf 123151745007644)) (node (node (lf 15369412773) (lf 101166076067876) (lf 15369412773) (lf 15369412773)) (lf 1777815) (lf 3260711) (lf 900814488306401324))) (node (node (node (lf 4630683653) (lf 17181696160) (lf 4630683653) (lf 4630683653)) (node (lf 31339638579237) (lf 134155988795496) (lf 31339638579237) (lf 31339638579237)) (lf 1925351) (lf 3408255)) (node (node (lf 9961593097067773902854) (lf 801728703997820940) (lf 9961593097067773902854) (lf 9961593097067773902854)) (lf 1630279) (lf 15906726061) (lf 123158389325888)) (node (node (lf 88520954912905) (lf 13959856148) (lf 88520954912905) (lf 88520954912905)) (lf 100949364644899552838074382) (lf 17181917420) (lf 112155286781980)) (node (node (lf 15637815433) (lf 96768432144426) (lf 15637815433) (lf 15637815433)) (lf 6510288921) (lf 3408193) (lf 927836089694666796))) (node (node (node (lf 10134560903) (lf 15839420524) (lf 10134560903) (lf 10134560903)) (lf 828761849185206420) (lf 7852564517) (lf 13086703644)) (node (node (lf 12013707411) (lf 1153022669072302092) (lf 12013707411) (lf 12013707411)) (lf 12101532535098123534344) (lf 7449976881) (lf 900803493189894168)) (node (node (lf 1279038238836817932) (lf 114361021759536) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 1728707) (lf 3244303) (lf 113258154016796)) (node (node (lf 24741897609229) (lf 8560118009296671146032) (lf 24741897609229) (lf 24741897609229)) (lf 1007691) (lf 3440973) (lf 112155286831162))) (node (node (node (lf 13490004101) (lf 1152998479547695112) (lf 13490004101) (lf 13490004101)) (lf 1405158271937314840) (lf 16040927463) (lf 13087260702)) (node (node (lf 117108257235091) (lf 1153055654421626892) (lf 117108257235091) (lf 117108257235091)) (lf 8560262142083443753096) (lf 7852564533) (lf 900803493190172696)) (node (node (lf 303139) (lf 1044942876427747396) (lf 303139) (lf 303139)) (lf 1098997070630109332) (lf 3440925) (lf 113254932627486)) (node (node (lf 130304007577741) (lf 1098992670099800112) (lf 130304007577741) (lf 130304007577741)) (lf 6510321693) (lf 3424599) (lf 1008918473160097856)))) (node (node (node (node (lf 1335443) (lf 1071933684510777356) (lf 1335443) (lf 1335443)) (node (lf 4362477613) (lf 1153049060304551992) (lf 4362477613) (lf 4362477613)) (lf 1153045214564909216) (lf 3375481)) (node (node (lf 112711552835723) (lf 17180983304) (lf 112711552835723) (lf 112711552835723)) (lf 97926681115943859833552900) (lf 15906726059) (lf 13086752826)) (node (node (lf 1237127) (lf 1153052356020912142) (lf 1237127) (lf 1237127)) (lf 114912724033677) (lf 1693417238545760312) (lf 94562295316508)) (node (node (lf 161635054706722) (lf 129753378816036) (lf 161635054706722) (lf 161635054706722)) (lf 1827015) (lf 3244331) (lf 94566456180780))) (node (node (node (lf 13221568645) (lf 14161362986) (lf 13221568645) (lf 13221568645)) (node (lf 64324987412517) (lf 17181818990) (lf 64324987412517) (lf 64324987412517)) (lf 1990891) (lf 3539327)) (node (node (lf 1006739465) (lf 1044923083876270092) (lf 1006739465) (lf 1006739465)) (lf 15503794375) (lf 15906480301) (lf 112158642372675)) (node (node (lf 6789122479188201341064) (lf 17181081620) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 8781650092566125265038) (lf 1720444884832075870) (lf 8456192028)) (node (node (lf 127555161325704) (lf 13960036394) (lf 127555161325704) (lf 127555161325704)) (lf 15101272277) (lf 3522881) (lf 918833285130829876))) (node (node (node (lf 891795199122014343) (lf 2097375) (lf 891795199122014343) (lf 891795199122014343)) (lf 1098979476296204436) (lf 15638241477) (lf 112163272884252)) (node (node (lf 1220629) (lf 129751768203276) (lf 1220629) (lf 1220629)) (lf 114912455614601) (lf 202317522337840) (lf 774702703086764056)) (node (node (lf 10478164980977407000588) (lf 140749300826160) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 64327672045637) (lf 3457297) (lf 94562295316510)) (node (node (lf 59926672416805) (lf 1153022671488221232) (lf 59926672416805) (lf 59926672416805)) (lf 1827019) (lf 3359055) (lf 8456241210))) (node (node (node (lf 2885787659) (lf 792721504474628104) (lf 2885787659) (lf 2885787659)) (lf 12416622745) (lf 16040911047) (lf 94568939257900)) (node (node (lf 117110136283269) (lf 90169483231246) (lf 117110136283269) (lf 117110136283269)) (lf 13893214411) (lf 16443547861) (lf 1008889885857677336)) (node (node (lf 1351843) (lf 134154378543220) (lf 1351843) (lf 1351843)) (lf 729111) (lf 3359007) (lf 112155286831134)) (node (node (lf 1062946280693907596) (lf 1153055656837546032) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 794719) (lf 3375457) (lf 113258154016832))))) (node (node (node (node (node (lf 1106053) (lf 954873080621727816) (lf 1106053) (lf 1106053)) (node (lf 16040468651) (lf 8707908135768241799218) (lf 16040468651) (lf 16040468651)) (lf 1827023) (lf 3514795)) (node (node (lf 13624254603) (lf 9127116808) (lf 13624254603) (lf 13624254603)) (lf 21475369008) (lf 860233) (lf 94568939765804)) (node (node (lf 954862087250813060) (lf 101164599672846) (lf 954862087250813060) (lf 954862087250813060)) (lf 8634004080183119200394) (lf 2023543) (lf 918817895323631640)) (node (node (lf 10773348927599370608674) (lf 1071986464424575084) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 581655) (lf 3522847) (lf 112158642372638))) (node (node (node (lf 1409359877) (lf 14161182740) (lf 1409359877) (lf 1409359877)) (node (lf 11289920815357093109794) (lf 15570960488) (lf 11289920815357093109794) (lf 11289920815357093109794)) (lf 942183) (lf 3506553)) (node (node (lf 112161729912970) (lf 720657313635139596) (lf 112161729912970) (lf 112161729912970)) (lf 117111478853765) (lf 15772246187) (lf 109955995164736)) (node (node (lf 10330573011789929414664) (lf 96766955749396) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 1062963875027697804) (lf 2056427) (lf 1008900880973791260)) (node (node (lf 11879620745) (lf 11408850982) (lf 11879620745) (lf 11879620745)) (lf 9076798002143725928598) (lf 3309875) (lf 1008900880973955116))) (node (node (node (lf 13221666949) (lf 1044951123838697520) (lf 13221666949) (lf 13221666949)) (node (lf 64324987297813) (lf 1071986467645800556) (lf 64324987297813) (lf 64324987297813)) (lf 8929278100447367282850) (lf 13086474268)) (node (node (lf 149536802717708) (lf 1153011673955860492) (lf 149536802717708) (lf 149536802717708)) (lf 8486430125394151096454) (lf 8523735143) (lf 918817891967795224)) (node (node (lf 7969822190145161560200) (lf 8781713109969049321492) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 123709085556937) (lf 3195139) (lf 123151745286172)) (node (node (lf 11611234443) (lf 1044949474168602666) (lf 11611234443) (lf 11611234443)) (lf 14564270233) (lf 3375433) (lf 954862082686713908))) (node (node (node (lf 4899020805) (lf 1062977069569114216) (lf 4899020805) (lf 4899020805)) (lf 2023603) (lf 16443547845) (lf 10939777052)) (node (node (lf 46732801155093) (lf 1153029266142167052) (lf 46732801155093) (lf 46732801155093)) (lf 128106595131529) (lf 16443662515) (lf 810731500105793560)) (node (node (lf 1288081172555022350) (lf 1098979474886524984) (lf 1288081172555022350) (lf 1288081172555022350)) (lf 102762974708232082422267924) (lf 3408153) (lf 900818886352863262)) (node (node (lf 97318390292621) (lf 130853695766576) (lf 97318390292621) (lf 97318390292621)) (lf 1728667) (lf 3375445) (lf 918844280247222336)))) (node (node (node (node (lf 1597573) (lf 954876379156611150) (lf 1597573) (lf 1597573)) (node (lf 1400975) (lf 127555697705016) (lf 1400975) (lf 1400975)) (lf 1585320401457348696) (lf 3309923)) (node (node (lf 13624500363) (lf 101164197019656) (lf 13624500363) (lf 13624500363)) (lf 1614019) (lf 1925227) (lf 98960341893155)) (node (node (lf 1677910023) (lf 129751902421006) (lf 1677910023) (lf 1677910023)) (lf 12249124504285601153036) (lf 2023655) (lf 4295213084)) (node (node (lf 11611185285) (lf 93469494558756) (lf 11611185285) (lf 11611185285)) (lf 1827033) (lf 3162407) (lf 8264952087519248678956))) (node (node (node (lf 2483134469) (lf 14966980768) (lf 2483134469) (lf 2483134469)) (node (lf 16308920467) (lf 2097360) (lf 16308920467) (lf 16308920467)) (lf 1990885) (lf 3416479)) (node (node (lf 2080497675) (lf 738678309214519308) (lf 2080497675) (lf 2080497675)) (lf 8412634141899923931268) (lf 7315497005) (lf 113262784528448)) (node (node (lf 88520954929301) (lf 8781442893991406600212) (lf 88520954929301) (lf 88520954929301)) (lf 12322848423038629232654) (lf 17248985325) (lf 98964502642716)) (node (node (lf 15637717129) (lf 15570108454) (lf 15637717129) (lf 15637717129)) (lf 5973385241) (lf 3506491) (lf 8265060173910305767468))) (node (node (node (lf 2617319431) (lf 14161576004) (lf 2617319431) (lf 2617319431)) (lf 101716973625493) (lf 7315693637) (lf 107214463729692)) (node (node (lf 3422724115) (lf 936845488911941644) (lf 3422724115) (lf 3422724115)) (lf 57729259970569) (lf 16040911055) (lf 810731499300306968)) (node (node (lf 3959660571) (lf 1062942981286101034) (lf 3959660571) (lf 3959660571)) (lf 123159329734856) (lf 3547567) (lf 109959619084316)) (node (node (lf 26941055131685) (lf 8781451916583824146480) (lf 26941055131685) (lf 26941055131685)) (lf 680011) (lf 3539273) (lf 918833288486420532))) (node (node (node (lf 110511187370119) (lf 720652915320127496) (lf 110511187370119) (lf 110511187370119)) (lf 4362543157) (lf 7449944167) (lf 13086703646)) (node (node (lf 83417800140907063963435012) (lf 1153049057351761932) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 8560226109437932765320) (lf 7852679253) (lf 83567179153432)) (node (node (lf 1835169) (lf 15839002732) (lf 1835169) (lf 1835169)) (lf 134704470204565) (lf 3522841) (lf 4295442462)) (node (node (lf 130303739125901) (lf 1044949474571255856) (lf 130303739125901) (lf 130303739125901)) (lf 1126021966727823514) (lf 3490133) (lf 109959619084352)))) (node (node (node (node (lf 1204363) (lf 14161117196) (lf 1204363) (lf 1204363)) (node (lf 130853696258190) (lf 1062963873617641528) (lf 130853696258190) (lf 130853696258190)) (lf 141302345375905) (lf 3441009)) (node (node (lf 3020136461) (lf 129751499767816) (lf 3020136461) (lf 3020136461)) (lf 46734412161093) (lf 16040960235) (lf 98966986276916)) (node (node (lf 10268893319) (lf 1044949472289554446) (lf 10268893319) (lf 10268893319)) (lf 130305886871749) (lf 1693418338862825528) (lf 8455962652)) (node (node (lf 125906229502117) (lf 107763145932836) (lf 125906229502117) (lf 125906229502117)) (lf 1728711) (lf 3309863) (lf 918828887084318764))) (node (node (node (lf 4630814725) (lf 14161313828) (lf 4630814725) (lf 4630814725)) (node (lf 31339638579221) (lf 17181769832) (lf 31339638579221) (lf 31339638579221)) (lf 1990887) (lf 3441023)) (node (node (lf 13892706443) (lf 828750301762093068) (lf 13892706443) (lf 13892706443)) (lf 5302198343) (lf 130307900154029) (lf 10939777088)) (node (node (lf 101715631349909) (lf 127553281785876) (lf 101715631349909) (lf 101715631349909)) (lf 8781650092566125297862) (lf 16779215084) (lf 113254932627484)) (node (node (lf 15637880969) (lf 97867943788586) (lf 15637880969) (lf 15637880969)) (lf 729161) (lf 3440961) (lf 954857687458938924))) (node (node (node (lf 13355786375) (lf 15973638254) (lf 13355786375) (lf 13355786375)) (lf 1098979476296319140) (lf 6778560549) (lf 10939269148)) (node (node (lf 12013723795) (lf 107761535320076) (lf 12013723795) (lf 12013723795)) (lf 12101532535098123517960) (lf 7449944113) (lf 918817891967811608)) (node (node (lf 10478164980977407000588) (lf 1044931881311469616) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 1990867) (lf 3375377) (lf 116556688949276)) (node (node (lf 59926403964965) (lf 8707691961886615994416) (lf 59926403964965) (lf 59926403964965)) (lf 614427) (lf 3457357) (lf 113254932676666))) (node (node (node (lf 13490135177) (lf 720654014831771656) (lf 13490135177) (lf 13490135177)) (lf 1515701) (lf 16577798375) (lf 94568939208748)) (node (node (lf 99516071190661) (lf 792721504877281294) (lf 99516071190661) (lf 99516071190661)) (lf 1663051) (lf 7852433461) (lf 918817891968090136)) (node (node (lf 319523) (lf 1098986071956291652) (lf 319523) (lf 319523)) (lf 1098995421161226388) (lf 3473693) (lf 116553870163998)) (node (node (lf 130303739076749) (lf 1153049059767681072) (lf 130303739076749) (lf 130303739076749)) (lf 6241820749) (lf 3391835) (lf 112158642372672)))) (node (node (node (node (lf 1597587) (lf 140751649472524) (lf 1597587) (lf 1597587)) (node (lf 401453) (lf 8781713129760258621496) (lf 401453) (lf 401453)) (lf 1153045214564843680) (lf 3408249)) (node (node (lf 112711552835717) (lf 720654015100207116) (lf 112711552835717) (lf 112711552835717)) (lf 117111747322053) (lf 16846282987) (lf 113262784528442)) (node (node (lf 1253401) (lf 10738630676) (lf 1253401) (lf 1253401)) (lf 130306155323533) (lf 2056315) (lf 900814488306286620)) (node (node (lf 1324114368157466630) (lf 130852890460196) (lf 1324114368157466630) (lf 1324114368157466630)) (lf 2023647) (lf 3309867) (lf 900814488306450476))) (node (node (node (lf 10000375941) (lf 14966669354) (lf 10000375941) (lf 10000375941)) (node (lf 64324987412501) (lf 17181868148) (lf 64324987412501) (lf 64324987412501)) (lf 1925315) (lf 89620398440472)) (node (node (lf 3288457229) (lf 1071944681640542220) (lf 3288457229) (lf 3288457229)) (lf 13490512007) (lf 1067481769849749676) (lf 113262784921678)) (node (node (lf 7969714099905612644488) (lf 1044949472692207636) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 8781650092016033906830) (lf 1720444884563640414) (lf 109955995140124)) (node (node (lf 127555698196616) (lf 127554758180906) (lf 127555698196616) (lf 127555698196616)) (lf 14564368585) (lf 3547567) (lf 927840484519788596))) (node (node (node (lf 1122313) (lf 116012436979780) (lf 1122313) (lf 1122313)) (lf 12416606359) (lf 15638241445) (lf 116559171977244)) (node (node (lf 29139004465171) (lf 130851279847436) (lf 29139004465171) (lf 29139004465171)) (lf 119311039013061) (lf 202317388120112) (lf 7379472332187444281368)) (node (node (lf 1279072873654419468) (lf 11946688562) (lf 1279072873654419468) (lf 1279072873654419468)) (lf 64327135043605) (lf 3522833) (lf 900814488306286622)) (node (node (lf 59926672416781) (lf 107763951239216) (lf 59926672416781) (lf 59926672416781)) (lf 2056415) (lf 3408207) (lf 954875276826345530))) (node (node (node (lf 2885804043) (lf 10738532360) (lf 2885804043) (lf 2885804043)) (lf 1414197357163462682) (lf 1108016365787996358) (lf 94562496806956)) (node (node (lf 810731505810817156) (lf 9529769998) (lf 810731505810817156) (lf 810731505810817156)) (lf 15772262603) (lf 16443547829) (lf 83571339952152)) (node (node (lf 1400995) (lf 17181573280) (lf 1400995) (lf 1400995)) (lf 680007) (lf 3408159) (lf 113254932676638)) (node (node (lf 1062944631225090188) (lf 101167015591986) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 778319) (lf 3408225) (lf 1008922871206674496))))) (node (node (node (node (node (lf 1138821) (lf 927853681880711244) (lf 1138821) (lf 1138821)) (node (lf 1450127) (lf 8781695112063214223410) (lf 1450127) (lf 1450127)) (lf 1843297) (lf 3162467)) (node (node (lf 10403045515) (lf 93467615510536) (lf 10403045515) (lf 10403045515)) (lf 175926222979120) (lf 15638257865) (lf 107213927465004)) (node (node (lf 1237015) (lf 107761669537806) (lf 1237015) (lf 1237015)) (lf 1679437) (lf 974963) (lf 927825094578389016)) (node (node (lf 10773348923200854310916) (lf 140753327358060) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 974871) (lf 3178789) (lf 116556688949278))) (node (node (node (lf 2483101701) (lf 1728672) (lf 2483101701) (lf 2483101701)) (node (lf 11289920812058490978322) (lf 15839395948) (lf 11289920812058490978322) (lf 11289920812058490978322)) (lf 106994141370981130044981282) (lf 3539321)) (node (node (lf 918828891447050372) (lf 81373255860236) (lf 918828891447050372) (lf 918828891447050372)) (lf 125908377247941) (lf 9224444023324234301610) (lf 109964249595968)) (node (node (lf 10330573028832560988180) (lf 936845489448812564) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 1062962225558880396) (lf 17249034485) (lf 94566456066076)) (node (node (lf 15637815461) (lf 828759092217905190) (lf 15637815461) (lf 15637815461)) (lf 6510288981) (lf 3178809) (lf 94566456229932))) (node (node (node (lf 13221798021) (lf 1062965522348212272) (lf 13221798021) (lf 13221798021)) (node (lf 99517816152213) (lf 1153051262549065832) (lf 99517816152213) (lf 99517816152213)) (lf 1876069) (lf 94560953065500)) (node (node (lf 149536802717704) (lf 9395552268) (lf 149536802717704) (lf 149536802717704)) (lf 1646665) (lf 7449927759) (lf 927825091356753944)) (node (node (lf 1269787) (lf 11007164452) (lf 1269787) (lf 1269787)) (lf 114912791199944) (lf 3252619) (lf 8456241180)) (node (node (lf 15772000427) (lf 97868346441776) (lf 15772000427) (lf 15772000427)) (lf 761931) (lf 3408201) (lf 1008905279020466228))) (node (node (node (lf 4899151881) (lf 1071984268823871592) (lf 4899151881) (lf 4899151881)) (lf 135252279705750) (lf 16443547813) (lf 13087260700)) (node (node (lf 29139004465157) (lf 1044949472155336716) (lf 29139004465157) (lf 29139004465157)) (lf 128107132035209) (lf 16846315699) (lf 7527082313574408159256)) (node (node (lf 1319064) (lf 13154648132) (lf 1319064) (lf 1319064)) (lf 134704738771141) (lf 3424537) (lf 918833285130780702)) (node (node (lf 130304007577771) (lf 134152230699056) (lf 130304007577771) (lf 130304007577771)) (lf 2056395) (lf 3391829) (lf 927851479636181056)))) (node (node (node (node (lf 1138823) (lf 1008922873220038740) (lf 1138823) (lf 1138823)) (node (lf 1958059) (lf 129754720993336) (lf 1958059) (lf 1958059)) (lf 193520556818524) (lf 3178861)) (node (node (lf 1155085) (lf 107761266884616) (lf 1155085) (lf 1155085)) (lf 1630403) (lf 7315742763) (lf 98966985769012)) (node (node (lf 2080563219) (lf 130851414065166) (lf 2080563219) (lf 2080563219)) (lf 114912724082885) (lf 7986815033) (lf 109955994861596)) (node (node (lf 15369347237) (lf 96768029491236) (lf 15369347237) (lf 15369347237)) (lf 1777863) (lf 3211559) (lf 810742499382820908))) (node (node (node (lf 4630618117) (lf 127557510103144) (lf 4630618117) (lf 4630618117)) (node (lf 1089970077883973778) (lf 129757942218856) (lf 1089970077883973778) (lf 1089970077883973778)) (lf 1876163) (lf 3359103)) (node (node (lf 2080497671) (lf 87970325774348) (lf 2080497671) (lf 2080497671)) (lf 8412670170696942895236) (lf 13429720636300764741676) (lf 116561319460928)) (node (node (lf 84122774184073) (lf 97866467393556) (lf 84122774184073) (lf 84122774184073)) (lf 12322920488879339945998) (lf 140754267570412) (lf 4295442460)) (node (node (lf 12416589961) (lf 15972810790) (lf 12416589961) (lf 12416589961)) (lf 6510288969) (lf 3350935) (lf 918828890439909420))) (node (node (node (lf 4764803079) (lf 1728720) (lf 4764803079) (lf 4764803079)) (lf 134702591025317) (lf 7315693605) (lf 3892600860)) (node (node (lf 10134659219) (lf 97865930522636) (lf 10134659219) (lf 10134659219)) (lf 12101532535098123534404) (lf 131407344877774) (lf 83566776270872)) (node (node (lf 3959676955) (lf 828759099197292592) (lf 3959676955) (lf 3959676955)) (lf 696403) (lf 3211529) (lf 954875276826345500)) (node (node (lf 26941055131661) (lf 101166881374256) (lf 26941055131661) (lf 26941055131661)) (lf 1007699) (lf 3375437) (lf 927840487741177908))) (node (node (node (lf 13490004103) (lf 76974940848136) (lf 13490004103) (lf 13490004103)) (lf 3825639449) (lf 7047274535) (lf 10939269150)) (node (node (lf 83418980840616371656237060) (lf 1153051256375050252) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (lf 8560262138234951729288) (lf 7852679221) (lf 954846689523875864)) (node (node (lf 15033704600) (lf 16375873652) (lf 15033704600) (lf 15033704600)) (lf 1098997070630109380) (lf 3375389) (lf 109955995090974)) (node (node (lf 97318390243469) (lf 1062963873080770608) (lf 97318390243469) (lf 97318390243469)) (lf 6510321749) (lf 3539285) (lf 927853678659469376)))) (node (node (node (node (lf 1335435) (lf 14966423564) (lf 1335435) (lf 1335435)) (node (lf 1450033) (lf 8707908139066776682552) (lf 1450033) (lf 1450033)) (lf 1153045214564909264) (lf 3457393)) (node (node (lf 5167620109) (lf 130851011411976) (lf 5167620109) (lf 5167620109)) (lf 97926681079912863791333380) (lf 16846266603) (lf 4295442467)) (node (node (lf 1253527) (lf 1153049057485979662) (lf 1253527) (lf 1253527)) (lf 130305886871693) (lf 1693418338862694456) (lf 810742494416699420)) (node (node (lf 8412526040113556504708) (lf 13959987236) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 2023635) (lf 3162411) (lf 927836086473277484))) (node (node (node (lf 9463472261) (lf 14966620196) (lf 9463472261) (lf 9463472261)) (node (lf 64325255864371) (lf 134156257230956) (lf 64325255864371) (lf 64325255864371)) (lf 1892547) (lf 3473791)) (node (node (lf 13892706439) (lf 10738565132) (lf 13892706439) (lf 13892706439)) (lf 5302181895) (lf 15906676941) (lf 13087260736)) (node (node (lf 119307280490633) (lf 129752305074196) (lf 119307280490633) (lf 119307280490633)) (lf 8191291231262545068174) (lf 17181868268) (lf 116553870163996)) (node (node (lf 101166882259080) (lf 101166478721066) (lf 101166882259080) (lf 101166882259080)) (lf 5973286937) (lf 3473729) (lf 1008900882987483180))) (node (node (node (lf 10134610055) (lf 16376291444) (lf 10134610055) (lf 10134610055)) (lf 1098979476296319124) (lf 15906709733) (lf 13086752796)) (node (node (lf 12013756563) (lf 13959790604) (lf 12013756563) (lf 12013756563)) (lf 128106595147973) (lf 7315726385) (lf 83571339673624)) (node (node (lf 1279072873654468628) (lf 1062946279820984368) (lf 1279072873654468628) (lf 1279072873654468628)) (lf 1728659) (lf 3408145) (lf 123153758814236)) (node (node (lf 59926403964941) (lf 8781478938181588418608) (lf 59926403964941) (lf 59926403964941)) (lf 1007643) (lf 3490125) (lf 116553870213178))) (node (node (node (lf 900803497552822404) (lf 78074452492296) (lf 900803497552822404) (lf 900803497552822404)) (lf 12416622745) (lf 15638257863) (lf 107213926907948)) (node (node (lf 117108257235077) (lf 10738581518) (lf 117108257235077) (lf 117108257235077)) (lf 5302231115) (lf 16443662549) (lf 927825091357048856)) (node (node (lf 352291) (lf 140750643003460) (lf 352291) (lf 352291)) (lf 729159) (lf 3490077) (lf 8456192030)) (node (node (lf 792728653582860428) (lf 1153051258790969392) (lf 792728653582860428) (lf 792728653582860428)) (lf 6241820701) (lf 3490139) (lf 954876376337989696)))) (node (node (node (node (lf 7158066364012550996100) (lf 14161133582) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 532529) (lf 13960249412) (lf 532529) (lf 532529)) (lf 843877) (lf 3424633)) (node (node (lf 94567463469188) (lf 78074720927756) (lf 94567463469188) (lf 94567463469188)) (lf 125907840344261) (lf 16040943819) (lf 13087260730)) (node (node (lf 31337759301641) (lf 140748226986004) (lf 31337759301641) (lf 31337759301641)) (lf 130305886822541) (lf 8523833459) (lf 918828887084204060)) (node (node (lf 1324114368157466630) (lf 134151425392676) (lf 1324114368157466630) (lf 1324114368157466630)) (lf 1826967) (lf 3506477) (lf 918828887084367916))) (node (node (node (lf 11074117765) (lf 14161412144) (lf 11074117765) (lf 11074117765)) (node (lf 31339638464533) (lf 1153049061109858372) (lf 31339638464533) (lf 31339638464533)) (lf 1925283) (lf 107212584484888)) (node (node (lf 3288457225) (lf 140748226920460) (lf 3288457225) (lf 3288457225)) (lf 15503843527) (lf 1957999) (lf 774702701744455704)) (node (node (lf 7969822190145161576596) (lf 1098992668220751892) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 114912858317001) (lf 14093884496544902529118) (lf 112155286831132)) (node (node (lf 127555698294920) (lf 129753781469226) (lf 127555698294920) (lf 127555698294920)) (lf 14564368537) (lf 3178821) (lf 900818886352961588))) (node (node (node (lf 1677795335) (lf 140751649931332) (lf 1677795335) (lf 1677795335)) (lf 16577405107) (lf 16443613413) (lf 116561319460892)) (node (node (lf 46731190509587) (lf 134149814779916) (lf 46731190509587) (lf 46731190509587)) (lf 128107132035269) (lf 7852679219) (lf 7527046284777389129752)) (node (node (lf 10551960965571011592206) (lf 12349341752) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 102762974726248130400632900) (lf 3178773) (lf 94566456066078)) (node (node (lf 59926403915789) (lf 13960085552) (lf 59926403915789) (lf 59926403915789)) (lf 1826971) (lf 3440975) (lf 954876376337989690))) (node (node (node (lf 9597722763) (lf 140748226887688) (lf 9597722763) (lf 9597722763)) (lf 11585104749883086422042) (lf 1908841) (lf 107213926957100)) (node (node (lf 954846693886673028) (lf 93468018163726) (lf 954846693886673028) (lf 954846693886673028)) (lf 13758980235) (lf 16443416757) (lf 7527172385566955733016)) (node (node (lf 1466531) (lf 1062977066146562152) (lf 1466531) (lf 1466531)) (lf 679959) (lf 3440927) (lf 116553870213150)) (node (node (lf 1062946280693858444) (lf 127555295051826) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 1040479) (lf 3440993) (lf 116556688949312))))) (node (node (node (node (node (lf 1204357) (lf 954875279644983372) (lf 1204357) (lf 1204357)) (node (lf 1958065) (lf 8781713126461723738162) (lf 1958065) (lf 1958065)) (lf 1585320401457348696) (lf 3195235)) (node (node (lf 11476787339) (lf 96766150443016) (lf 11476787339) (lf 11476787339)) (lf 175926222979120) (lf 15638241481) (lf 98966985719860)) (node (node (lf 1677910035) (lf 13959806990) (lf 1677910035) (lf 1677910035)) (lf 59928551661581) (lf 1040503) (lf 954846692342661144)) (node (node (lf 10773348927598900822020) (lf 140753461575790) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 103367511432038938879508502) (lf 3195173) (lf 810742494819418156))) (node (node (node (lf 4630585349) (lf 1826976) (lf 4630585349) (lf 4630585349)) (node (lf 12148170899) (lf 15973613678) (lf 12148170899) (lf 12148170899)) (lf 1892581) (lf 3187075)) (node (node (lf 112161729912964) (lf 936830095748923404) (lf 112161729912964) (lf 112161729912964)) (lf 117111747289221) (lf 1941613) (lf 112161125400640)) (node (node (lf 10330573028832560988168) (lf 8560081965106489327636) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 1062963875027648652) (lf 17249034477) (lf 98959939239964)) (node (node (lf 12416491657) (lf 11811553318) (lf 12416491657) (lf 12416491657)) (lf 5973385289) (lf 3277113) (lf 8265042159511796252716))) (node (node (node (lf 7231862348606289805445) (lf 1071972721602969648) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 134702322573477) (lf 1153052362060709992) (lf 134702322573477) (lf 134702322573477)) (lf 7047258181) (lf 94562496643100)) (node (node (lf 149536802701320) (lf 93467883945996) (lf 149536802701320) (lf 149536802701320)) (lf 40136939708425) (lf 8523735119) (lf 83571339657240)) (node (node (lf 2080612379) (lf 1310758) (lf 2080612379) (lf 2080612379)) (lf 123159329751244) (lf 3293443) (lf 954873077803057180)) (node (node (lf 1053936882281627786) (lf 8560090987698906873904) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 1007709) (lf 3424585) (lf 98964502741044))) (node (node (node (lf 9740205143286557491204) (lf 1071986467847127148) (lf 9740205143286557491204) (lf 9740205143286557491204)) (lf 1515577) (lf 15369543845) (lf 3892600862)) (node (node (lf 46731190509573) (lf 1071971069919608844) (lf 46731190509573) (lf 46731190509573)) (lf 8560262142083443769540) (lf 9224480056519836713138) (lf 7600869289869380583448)) (node (node (lf 15033704600) (lf 1704096) (lf 15033704600) (lf 15033704600)) (lf 119311307415701) (lf 3473689) (lf 927840484519739422)) (node (node (lf 95119232770189) (lf 17181311024) (lf 95119232770189) (lf 95119232770189)) (lf 1663131) (lf 3424597) (lf 954873077803057216)))) (node (node (node (node (lf 1204359) (lf 14161084424) (lf 1204359) (lf 1204359)) (node (lf 16040419471) (lf 134152767569976) (lf 16040419471) (lf 16040419471)) (lf 193520556818520) (lf 3285391)) (node (node (lf 1946263563) (lf 13959757832) (lf 1946263563) (lf 1946263563)) (lf 1663171) (lf 7449960491) (lf 98960543318068)) (node (node (lf 2080563207) (lf 134149948997646) (lf 2080563207) (lf 2080563207)) (lf 130306155323595) (lf 7852597305) (lf 112155286552604)) (node (node (lf 12148056197) (lf 97867541135396) (lf 12148056197) (lf 12148056197)) (lf 2023641) (lf 3227943) (lf 94562295431212))) (node (node (node (lf 2483200005) (lf 17181597856) (lf 2483200005) (lf 2483200005)) (node (lf 1482805) (lf 130857453863016) (lf 1482805) (lf 1482805)) (lf 1876131) (lf 3383707)) (node (node (lf 5301854223) (lf 792721504743063564) (lf 5301854223) (lf 5301854223)) (lf 8412670172895966150788) (lf 15906726093) (lf 123156241842240)) (node (node (lf 88520954929289) (lf 101165002326036) (lf 88520954929289) (lf 88520954929289)) (lf 12322920488879339913230) (lf 17181917428) (lf 109955995090972)) (node (node (lf 15637881009) (lf 127557308317734) (lf 15637881009) (lf 15637881009)) (lf 794713) (lf 3375425) (lf 8265069181109560524844))) (node (node (node (lf 2617368583) (lf 15570985064) (lf 2617368583) (lf 2617368583)) (lf 134702322458773) (lf 7852564549) (lf 10939219996)) (node (node (lf 10403094675) (lf 101164465455116) (lf 10403094675) (lf 10403094675)) (lf 12101460469257547055112) (lf 7449976937) (lf 83567178924056)) (node (node (lf 10403070090) (lf 11812470832) (lf 10403070090) (lf 10403070090)) (lf 1745107) (lf 3293449) (lf 112158642372636)) (node (node (lf 59926672416811) (lf 936849889374437424) (lf 59926672416811) (lf 59926672416811)) (lf 679963) (lf 3391821) (lf 109955995140154))) (node (node (node (lf 10268778629) (lf 7231754255613330292744) (lf 10268778629) (lf 10268778629)) (lf 4362543129) (lf 7449927719) (lf 13086752798)) (node (node (lf 99516071190675) (lf 1153052355886694412) (lf 99516071190675) (lf 99516071190675)) (lf 8560262142083443769480) (lf 7852564565) (lf 83571339903000)) (node (node (lf 15033704600) (lf 2097312) (lf 15033704600) (lf 15033704600)) (lf 972894631594852500) (lf 3391773) (lf 112155286781982)) (node (node (lf 130304007577765) (lf 1071971072335527984) (lf 130304007577765) (lf 130304007577765)) (lf 6510321741) (lf 3359063) (lf 954875276826345536)))) (node (node (node (node (lf 1597579) (lf 116012436520972) (lf 1597579) (lf 1597579)) (node (lf 4362477613) (lf 8781695115361749106744) (lf 4362477613) (lf 4362477613)) (lf 1013431976446263456) (lf 3482023)) (node (node (lf 5167751181) (lf 134149546344456) (lf 5167751181) (lf 5167751181)) (lf 97926681115941660810297348) (lf 15906726091) (lf 10939269178)) (node (node (lf 1237139) (lf 1153051256509267982) (lf 1237139) (lf 1237139)) (lf 130306155323589) (lf 1693418338057388088) (lf 94561892663324)) (node (node (lf 161630826807302) (lf 127554355527716) (lf 161630826807302) (lf 161630826807302)) (lf 1728663) (lf 3195179) (lf 954857684640153644))) (node (node (node (lf 10000343173) (lf 1728550) (lf 10000343173) (lf 10000343173)) (node (lf 29140480991253) (lf 17181802604) (lf 29140480991253) (lf 29140480991253)) (lf 1892515) (lf 3506559)) (node (node (lf 113259295359110) (lf 114359947853836) (lf 113259295359110) (lf 113259295359110)) (lf 13893181639) (lf 15906676909) (lf 112158642372643)) (node (node (lf 101715631349897) (lf 134150351650836) (lf 101715631349897) (lf 101715631349897)) (lf 8781650092566125297806) (lf 1720444884832141406) (lf 123151745237020)) (node (node (lf 127555698294948) (lf 107763548586026) (lf 127555698294948) (lf 127555698294948)) (lf 729113) (lf 3506497) (lf 98960341942324))) (node (node (node (lf 13355835527) (lf 2097363) (lf 13355835527) (lf 13355835527)) (lf 1098977826827436180) (lf 16443580645) (lf 109964249595932)) (node (node (lf 7748434236364146507923) (lf 127552744914956) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 110514274869385) (lf 202317522370608) (lf 774702702684110872)) (node (node (lf 1279072873654468620) (lf 1071953479075741744) (lf 1279072873654468620) (lf 1279072873654468620)) (lf 1744981) (lf 3440913) (lf 94561892663326)) (node (node (lf 26941055082509) (lf 9002839867066505691184) (lf 26941055082509) (lf 26941055082509)) (lf 104576584825608356753915930) (lf 3539277) (lf 123151745286202))) (node (node (node (lf 1138699) (lf 81372987424776) (lf 1138699) (lf 1138699)) (lf 1515673) (lf 16577847527) (lf 94562295316515)) (node (node (lf 117110136316053) (lf 114359947870222) (lf 117110136316053) (lf 117110136316053)) (lf 5302214667) (lf 16443662517) (lf 954846689523925016)) (node (node (lf 417827) (lf 127557308776552) (lf 417827) (lf 417827)) (lf 974937) (lf 3522845) (lf 109955995140126)) (node (node (lf 1062946280693907620) (lf 1153052358302613552) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 6241755165) (lf 3318163) (lf 1008919572671742016)))) (node (node (node (node (lf 1089541) (lf 14966439950) (lf 1089541) (lf 1089541)) (node (lf 1450157) (lf 127556503011396) (lf 1450157) (lf 1450157)) (lf 876645) (lf 3449251)) (node (node (lf 112159649513604) (lf 936826797213990924) (lf 112159649513604) (lf 112159649513604)) (lf 112713432342661) (lf 16040943787) (lf 109955995140131)) (node (node (lf 31337759285257) (lf 90169885884436) (lf 31337759285257) (lf 31337759285257)) (lf 1062963875027697860) (lf 8523833403) (lf 927836086473162780)) (node (node (lf 1324114368157466630) (lf 17181212708) (lf 1324114368157466630) (lf 1324114368157466630)) (lf 2023623) (lf 3162419) (lf 927836086473326636))) (node (node (node (lf 13221601413) (lf 14966718512) (lf 13221601413) (lf 13221601413)) (node (lf 64325255864357) (lf 1062977069367787624) (lf 64325255864357) (lf 64325255864357)) (lf 1990851) (lf 107212584779800)) (node (node (lf 3288440841) (lf 90169349013516) (lf 3288440841) (lf 3288440841)) (lf 13893165191) (lf 8523735147) (lf 83566776254488)) (node (node (lf 7969822186296669536392) (lf 8707908119275567382548) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 123709085573325) (lf 2105568) (lf 113254932676636)) (node (node (lf 10994736873683535806474) (lf 134151828045866) (lf 10994736873683535806474) (lf 10994736873683535806474)) (lf 15101272265) (lf 3195205) (lf 918833285130879028))) (node (node (node (lf 4899020807) (lf 129756533751916) (lf 4899020807) (lf 4899020807)) (lf 1515671) (lf 15906676933) (lf 123156241842204)) (node (node (lf 29139004497941) (lf 17181016076) (lf 29139004497941) (lf 29139004497941)) (lf 114912455598217) (lf 16577896691) (lf 7600833261072361553944)) (node (node (lf 1288081172555055126) (lf 882806692772347960) (lf 1288081172555055126) (lf 1288081172555055126)) (lf 102762089264516544363790356) (lf 3277077) (lf 98959939239966)) (node (node (lf 11068532859376786243596) (lf 127555160834096) (lf 11068532859376786243596) (lf 11068532859376786243596)) (lf 1728715) (lf 3457359) (lf 1008922871206674490))) (node (node (node (lf 10403029131) (lf 90169080578056) (lf 10403029131) (lf 10403029131)) (lf 175926222979120) (lf 860263) (lf 900814488306286627)) (node (node (lf 954862087250813074) (lf 96766553096206) (lf 954862087250813074) (lf 954862087250813074)) (lf 15772278987) (lf 134705544077493) (lf 7822320290746845429784)) (node (node (lf 1351717) (lf 1071984265401319528) (lf 1351717) (lf 1351717)) (lf 778263) (lf 3473695) (lf 123151745286174)) (node (node (lf 1450155) (lf 134152364916786) (lf 1450155) (lf 1450155)) (lf 778271) (lf 3473761) (lf 123153758814272))))))
set_option maxRecDepth 524288 in
private def p18280 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd3c1b74303851e0c0a155c28b05550cd6201833485870a3416141c782f6071a19bc403066d0cce20183328673100c19c433b88060cea116c17d04592dde1df8b76883b05ec20e4aa182f62a8252ec3bf14b92e0e15c83a2970305741e9832a880f0fe40938b05080d2dfe17c832296fb14ac19342a1869e13e41504b7b88060adc1d14b798482090c4c84b7788020d0c20b4b758802131c3cf8341082d2dce08a8a7696e302341904b6f87060b422eac6030ba92db63ac80d9028e05525b5c115027d18061fc86008b93185c1c085c905a1102e1fc840a96d3049c2c5851696cf025445a4b6585f22d8e19f831e96c309d407b8b28959b0ffc084815e84ff2b3413f4b5f8a46148422145c787d214ca2ddc61f0b8d15de2dd8576964f0ff428f8b268c5f145c30c862d8c5e0ff431685368833100420c4b5d87e2147c0a58ad595aa0de45adc37702852d661d7851f15a90dc61de837086bf0d341af4b5781be2cf659e8286964b0ffc5924b55870a145a5a9c56f0b612d4615982d0969f17642a94b3187ee2cc25a6c29305992d2e531879e8bcf03a42f34547800217dc2a3437189fa0dc25a4c45508852d1e0848124968b0d3406c8360961b2c343ce4b43822a29d259cc503022a0e8a2f5c517098e2ce431045cb8c0617aa2adc0950b96031c2dd855a8bb318bc2ec4b4188e21332094c03501390486094837902412cfe1ea83c702a92cf609285650b652cee1a683a901d213cc1fa836095fb0d3c57e4ac3869e2b0a59cc4d90c2b185c30a436d8f3a02540ad42a185420db259bc5b3050d2ac61a784fd15612c3e0a2815495b30eac5874371869e0dc2568c3ff15a12b3e0848281159e2b620a1c3fd02852cb61db8b2c966b2c6c28a4adf87fa2b7a599c48305a12cc604a8152965f03c400e4b2d824a162c28a4b2b81d20fd427985e695db2bb428841438286057a594c115077a04f2593c50715bd2c960af8b23959e0a12590c3fd0a0e147c10e8537163f2b341414b1d877a2bfa58dca710c352c6627985148b5318ac2d44b1795c218622dcc5bb0b712c5631a85df8c2e177a589c065024d2c4610e8286961f03840924b0d8146025445e4b0b875e0fc4205437181ee0dc2584c3b30906145a583c8c100392bb61c082d08c13169c212860f0c1110261d684088c030fc420345798b5e16dc31786030af21804576815e8b0716ec2c14b058bfa159630f85648bdf0e1c2b0862f0bdd2c0e2d785b70c5e180c2bc860102be0f242054ad195a2057a566cacd0c592c062d7827e95d32ba42bc4aff869e0dc257ec29b06d92bee1a7836c95f3180c3004af78926107a57ac14b02a92bce2b785629597051c0848acb02bd296e52d812495e315e43178aef8b5e0a0a576c37908152bae500899f127208c40998a108bcf0d342f34ad587fa2b52574c62f0bf12b5620585f90c5e15e43168ad495cf0a04572c6010c0616da571c5f915c318bc3164adf8a6e18b43178add8b5e0a0256dc2b705dd2b661ff814d02bd179616985e50c56171256bc34d074a0d84539ca7314992b560af83850a6d179e1b085e70c3e15c40aa4ad3822a04f22c0c6030b0115be315856e95a30a04567c579159b18bc2d74acb82aa2b262bc862f0ad92a762008a9c830b00cc0c24ac385360dba2cbc439087a0354116458b8c4615a630185688843020404e441f88aa12ea20ec499010207ac0e3419988de0662053c08907d5028e0518005014d09260be82488337013c0b8841f03361074210818315862b1220fc1710b16163431386290b0a165c0c1841f15892b1e02a83a2849303441248aa2958b01ec0df419982e20662561c5950b092b062c78584957f0c541f54abd85720bba55dc47308852ae615d801c956f0eec1d14a79808629e22ccc5990a8a2a6a2a0c54100012ad60b9846f0331088e0b982228a87150c00042af85160c741574ab38512113c1ad829895630eec1b8459f86260faa2b5c6270b3d152e2a5856a955f015c1d14aad85160aba54fc179153d163e313858a8a8b15142c74495892a125c1f54aab8c52165a554c28b008a119c1554aa78516011423382ac954b05cc0cc45958c4e16522d0c6290b412a8e271822c833f05cc0cf4aa18946022c0e34a9f88ca138c116800703292a761dc8416953705d4027819a9533154c54bc62f0af12a5622c84889527138c12385009523265c1218932833b012c0ce4a8f837a06d422d8488951b022c1f54a8b8a0e145c544c285150f187430f85b2950b1884541c6170b912a06200834f07720e8a53fc401067e0be419a4a7d8102078c04e4a7b85c20b541d142f1893a13320cec46d03390bae178838d05d529e6145836b08c60aba24ec49d09360faa53bc3c3027d29d61e1814094e717ec538c62b0bc929be1fa835f02a629b62f3861f0ae129ae2b7862b0bf529a617a830894cf0c0419d4a6591560684457437f870a0dfc29b4a6388060adc17c833d066929862008341056e0ce252fc2b708020d0419a4a5d88020d0c20a4a5b8af218bc2b04a5987fe053428f8161028714dc2c086030c6d04e60a183910271295e22b848894ab09ac1404a53895e12d42214a51812a030a527c4b1096e110a526c3f9074a0fb420544078762101a460c07f01060faa440c171030921be440802b004a21ba440c8c100422202525c03b013d) (ReplayFast.packedGroup 6 0x4ea5b6c05d16af01cc13b8b7294df173c2dd8b58923b0ab422f832291632f8c299483180ba0e8409f8105072e2ce41c345ff87060acc0ae879f015229ba204c7a30f420e941f688310f36120c45880d90e3210242fd8a7106be0a44149879d0eb210242ff86150bfa16ec2fd856f0bf2176454b81470db2054c3cf808d05f20c9425384db017e02ec1688383174d22c63d187a110621e6c45883ed081217f42dd85cf090605ac1d2805d0272016c16982d1070214441ad853f123922c61f684090bfa173c1d2805d04ce09d44588b5696cf0cbc587c0bd09b10e861c683a1027d1b6605786d8961b119c55648e784ee0172458c4f30f11228e1c1832a906301743d187a107da0e9438c8073081617ec2b78a7116761e2413c816b16da04e2417c07316e520461ce83a116720bb423e85108db31e942f7c4c706db0cbc196838307a6057215ac2b1056e1e7c263832e8307124c25d405d86da1b6438c8bed00ba0ee45cb87a50a0e0ad43cd80650906060c09185670ad22a0c31182d30a2214b614884e915f50ad60b2836d0e322ddc3ce80a316cd01763d0805d0f362fb438c86d901c201941b684830bca1e741fa81830246158c2b3856f14e22a0c1af82d10f1e0a44159814b0f3e054c19f82f916e1060e36c81090eb1017638c87a107ea1b64070834d02ca0db45f68b77077e1e740518417012a1e941a088110a0e2dd43cf8bdf06c2060c02e810b056a17ba0c7c56f02a5060e38c879d012a028c0b288ad032e16342c385a10db21c6405187a101c205943ce8095114613bc27984eb03061e24455818f048a03f445880c902ed0db629687a10db21e8c1d887190c0217f42e785bb0aca2e343d1852d0f421b6438c86010bf615bc1f883bb172e0db43d186d90e3218042fe85650b9e14b43d083b115662f545ca4629812a239a296c7190db203843d183f10c0217ec2b78b0f0db21c643d186010bfa15942dd85cf0a5a1e6c0328bb28a5b1b6438c87a30c020fc407083b10bf629c41b084e90f461b6438c86010bf22b840b287a50a7e141c418882f12f62c3419e879f17ae18a42964bef87ca14ca5f6c3b70db1179614983f30bca0d7a5f5c0af14b12cd659a8360971b1e6c0328b8c97ab0eec5618ab301b213a45ea4be986522f9e58a853c97cb16ec1684bb5852203641b742cf876a13a41b9829105a62ed41674be387ca0c925f0c50b08f52f7e2f185ed15c215dc29e83d502a52f462838bd097bb01d45edc00f01f52f665af83ea97af146c5e887a4968b13a45a24bd584da04945e9c3850a292f46263853c979f0c7c01f82ac91cf0fdc2b785c1179d127640b83f70f4a0ac415b82b90f3e0bd4263832911ce176c266856f093a05140a94bcf82a62f361e983089797121c5564bc995862acc14d852b063e0c9c17e8bc7807602725e2c2fb063d08a6284822909cd2f0e1948bc187a214f25dfc3d50a6d2ef646080a0969702a40578b4a97770ee420a45ef8bde048a5dcca7106b92ede00980fa973f045c5cf460f8afa17743074bb58706143c0934b8d89060b4c168829107060e04091851101b22e325d9c3b109060b4c16883830702048c1ad851089af129c26b4bb18a3e2ebe2838536975b0bf41904aed89062bb25d5c07d0149185e08c861696fb2acc14d8b7c975304240a3815c974f0fc420581470bf22a5c0ae4ac982a62b240ae4ba595c6102a5d1c35f14e217ec20543d787ae18da5d0c2b316652e7e11380d6973b118c1554b9b85f20cca5ccc2b3065d2e5e06c80df15fe2e5627e87889727151c2f94b55844e007256cc5650b9e0edc5aa8ad8972302040524b5996b214425c7c48305a52e36274837297032e040934b8b808a119c0ca4b818aca2c2a5acc38105992d5e2418518961717f41124b0385ea0ca256bc24504c92b2e02182aa958b15b40aa4a6f85f20cd2315c5410b4918a618783ea8c4f116415441918322063c556454d8a86153230fc03700720dba30ec11900a60e8a30bc1170039183e1fd8b808c1709a45ab45e787ea179a1fcc3f91605181e1ff8aca8af30fe42bc4605869a29ba301c14d16b117de1f68ad6830b114c0c245f587f22c2a207c173158905861ff8160832f05cc0cb422587f2103a0bbc177044906fe0ba81be838305d40e0429585120a5214bc289052d0a66144829886c70d341b1418382e2060a195c3fb06550d861a6836086bb0d341ae440d87f2103229bc3fd0a6d05761ff815c82c70ffc0b1453987fa14e229ec3fd0a790cc61fd8330865f0fec197432987f60ca2196c3fb0659061e0b88186830305c40c043d78c060f5a2bac6030ae917c631485f08a8718a42a145bf8c5216fa2c3c6290b0d174e30b85d28ab3185c2ac43878c3e0e1a2e7c61f0c39152631585488b8318ac2e745ad8b5a17022a7c5f70a9d169e30785a68abf183c2af44258c4e10922a0c6270a81109630284248be7182c21245f18c0e10921ebc5f507ad15262f983d6870f17c41c340018a9200025c4c507170f147c0a68142970b11b40cf440987f210220afc3ff02bd2bf61d8840a95670eec57e453b87fa14ea018c03115652a4e2328a92954705f45514a9f848e2a7a533c40314cd06560bc819485530a2c15442ad85160ab2273c35309cd035e1aa80d68837100420d44178802105a20ac40108290dce1a7837286df)) (q (ReplayFast.packedGroup 6 0xfcc59a467d85260d7a33dc95b0472251233cc3bf083119de16589748c57226c43980bf11e5040e0398277168503fe081800701fd189e00280748b5b02540478295000316b400045f3807a02722e9c08700391246036801c84fb09f424881be890f151c26184bf0be5102601e81948743141c28a437d890a121c22140c1815e0302158c0af02b9017622f82aa809b1d641be879d00ba0ac42e98719081201341e087a507421e6c04a80a311ce120c1d9850707ee03dc3c480d9028e22cc45c81530ae2173c08a8511028208fc0d588aa8743017413b83a086fb01741588719009a102454e83c116ee0cfc3cd879f0f4a120c28384c70eb20ecc15983fb028e02bc19785dd0bc206442c1837d02b9175e0a3815e8a9b2a1428842b18f42013402e840907820ac43ce87a50752141c38c85d30bae1e242798b3b14e2186c28888e7090615322ebc0d90f420ea402e840907820fcc13c87590bae1e6c2418b750bc9175e0a3805d08120f0420b8073068205043cf8105012a02bc56445d38812013402e83c111ce2b4a2a6c79b00e62db224ec2e917960bba1d0c04d00ba01cc5a142fd96361442158c7a1069a013402e840907822ddc20b879b067e0e9c3cf83fb05661e942418507098e06442ee8633178506462e785bb070e145c168810504ce29d202fc27902810136158879b0812017438c81910f3a02541fb80a300be01341b88789069e1d640a383c108020bf406c813302a623442b885cf074213a41d9848311d614445c68b3887432bec4788aa9047e230a17ec2b10f36102402e871903221e7404a83f7009a1d640a383c106de2bfc14884e90766120c537857102ad0ac6204805d0e3206443ce809507ee013402f8bbb0eb2051c1e083410f3e02bc17a82b101b2054c163c56d152e176415ac8a302b90ac61fb836f05220c242eb857702ad0646026840900be2eec02e83c114ba0cfc3cd879f0322186415884e90766120c28885070f490ac657d83170a69017e20487190826017c3ce80a3012a2352031c41311a9017e2048413009a0d3c02e83c10802017c07a806315f61494295832711820272031c409082601741e0804d1792017c098888f01ea03c43d28507069e1d6415280631729037615f80b514fd018e3cd84830812100433c867d015202bc05c879f14fe0afc15e801d09122d7c46088e480bf1024209805d078201345e4879b09060ecc3d285070e321d640a3836f15fe0a44274851114de18842be8a830561013602e84090e321e841fa8759028e0f0402f8415009a0364031879d012a054c2b685730bb215642e983a90c0a0a4c3cd83410f3e02bc17a832d00ef2944268830a80c7102402e83c1082a1c641fa8759028e0cfc3cf81911589013602f87a1069a017438c82b50f3a028c04a88a901d2039c06e878904f20ea4026879b0526120c471862711d50136204805d078210543ac811b0cf619dc162807314ee0d0443881130f3e02bc03188a1009a02dc03380770a990ad6204805d078210541a6871914ba0cfc3cd879f074e0acc24181910b86178c1688b3b00b61e2413c806283231d6454b85d90db1018e02e84090eb202bc1ff83c1080204fc41881050c1d017e3d0840900ba1c643ac81470782100420983a900be1e74051809500c60364098860505220a4c3cd849d05d1018e02e87190f3a025405187a1114e03a43c4827900c613ec0c8879b05520a4c4704191905e0172031c05d01461c643ce80950f42229c074878904f223a41ad88e10322096202fc4090f4a141c3d083a90826017438c83f50eb20f0402f84e900c6036409883610bc629c42ec861b0a2211f4241879b16960ad4177406389d210243d285070f420ea4209871907ea1d640a382c70f122cec538861b0a22239c24180630f350b1e29584e908121e841d4841300ba1c641fa8759028e09e427d8063161601bc156831f064e0bf404e406380ba10241e08073169604fc1d0810505d205741488bb90af5017e3d083a90e321d640a3805f16561e2202fc05d0f1e04cc09880d908121e9428383a908261c641fa834d0eb2051c1ff811b0cf619dc1178b970f36120c447806300be24f416389a90af615f42b785cf070e054c28b810d011e18ac13849a980ba046c33d867702be058408680ab0a82150c2d2858d04e2065c4d4493d87ea051c1af86050bc602e454b81608f1f10242098719172e1e6c241878f0f1203a4279893c8f1f2e5c3cd87a50a0e0ea402e82791616016c38c8759028e2e9c28f878e974f050c29b838317ca18ca5cbc7a50a0e1d645a58b9594b21e3a5b5c995145208fc5044b0b80ba10241e08b6a90230bf419245ff95f2102a158c2cd056217fa3d1c07d013918a61cf82ee88131e8c02e840916161c641f883bd075e102c2fe85cf0b7618a4274836b02d6239c408879b090614441c08b7505a129d602d81409023239c02e83bd069e01cc4088a74971b11d452b4b7580b62db608a81408c531e8c204805d1616036438c83f1075e102c2fd83bd15f62db43ce82910c512dce15b833296db017420483bd15f60a4458587190f460fc41d7840b0bfa16ec07a8371069e2acc152879b032a120c47382d3059a016c15882b30f3e045420183a30a1612240dd4b0b80ba10241de87a306de2bfc14884e9075e2db43cd848314de2c2a5b8c0690226) (ReplayFast.packedGroup 6 0x2bc17a82c702ad146624183b30b9e14641c08b0898ff09dc09e45e7875213cc0a385e698fb0ecc241827a98f30a4c63c4c7b87e60a4c24185e898f30ea41f9835c98ef0e0c0af4a898a0e18b41bc8a889707142c5c14c7588060adc639c3530a120e8a5dec1c9177931c630f813e8bd30ecc2f44c6f822a09dc09f4c6d84ee06f2635c4fb09ee110a5d7c3b307e60a4c1ae850f059918be2838bea84f7141c0a6851f0c5e2ebc31886330b52173c288823504f5318e1358b2696472c8c0b04b599552318c15545e986ba17a45388a830c362d62544ca890a29128e251830298d316ec1664c6787722bfa632c3bf056e0d041744ab9851a2ae2631c45f03ed31861dc88e1188d31665af8c588a5b0bfc26481c5094914662e785bb0a3214b41664acd84de0edc2838acc86730adc19c4bf384e606d254cca990185219e10f8bf28b93219c2e4856698bf087c618437b86f6152252fc21f17e625fc618458b8152297a093c3b700ca120c093858b0a2531763db8b890f8d316e22a8488896f13e425b853298b314c429784f5149d315e4c889fb046e24ba61ec179187931562398488966b0ea459a4b0d808a2c32317c5070a3e18ba629c45d03c9314625584da959b145430c8a9715c22efc5664c438082310a627c18904b13136068822c9897142c2848a4e989310bc21e84ba988f0ee457f8b9d0f49228621588a0988b05e40bd81f498472b845d74a1b8722308a50ac9d3142a134c50d438b87160faa15dc2bb05dd310e2308194986b141c61a4c4188060adc55b46d984da1b6219cca67067230fe05a801c987b05ec0fb4bf383122fca3cec45f0f39230e19b833b056e0d2a214c429118530ee30f813a986b04245c34a8b877e0d0456d49cf8c5a0de4545494d939e2532431c86312b92b7656e8a9715c230d261cc217050d30de56883d515bd2826504896a95bb09bc56e4b258a160af4540462d8a0e0a1459285af07aa18b2248c3bf06820adc17382ef0072124261acbaf07aa2b3213fc27f176130ce4a78b6993ce104c4ee4a09946e104c51249cf939e104c4ec4867876e2da2431ca09082628423d8c75d015e1ec2422c84510c6134c4334c3184e606240da4c2f8222035a616c11300b130ae4ed89e506b6248a614c2bb00b12c661d48b188cbb0d341f985488cb7196c32e801c8bd7141c2f5405f822a017a289c51306ee1462613c4830bc9299e0598a669843141c28f84c717d12d2e1df8341082d1b661db80e30db119f61f9867c962f2c5c5a545e5874e17920f2c49903c906fe0e681be844708d41114bd784822f5a438c1cb10e130662318c18979702045e5418582e206123d2c3b906dd16ae12787a485430eec15043d1898e0f4429c458184f616ac2d485810c623082612caf102c1239619c8337057e239255bc34f156d308e1c7826496c70a2c1478b6294830ee457d412d825a0e8a51fca3f13d613445204b8d971a26e2610c14d183f14dc60ec38502bd07960f284ba8d5b1aa414986ac983706241294c1986d60ab224dc4710936110a0b3c40102cd304e41f8c1310750abe01f845f055d305e263877a833b05cc0ce4c1582f6071c21d801c9827072c41a4c1180120292607cbfb10b130365fd85309817205441a81d7107d302621884ba980f14fc29745458a8a067a602c5bb16a12da60848b68980703bc5cf4c01831207d25ffcac117f12fd60258bf497fb012c0cf4bfb880214fa5a1c40308022d0a5fcc04f17e92fde2c7819697eb11bc0cf4bf384e606da5c2c04f17092fc61d7822497db10040b54be5805606025efc3c108312f5e11e899c910300944404bd585be2aa20dfc079037d29d601a8a7495d30b8c22c80390559102e067808500390dd61ba838308162ba40af4ae787e22b9c2054983919226340ee89e084471374111497f8072116417182aa83d3126423081e90975255e4c1895709aa25fa5e5c1e7007a02925e4c4830cad239e28388e697870b142444bb988be118c29a4bb393ce267c0eb88de974f11941268500972f001c04f4b95896a14c2595cb2b133d2e364ca81d111a92c2e5c68b0b118e074c45f4b0b83aa2c2a5c6c8d9133207444de4b7583aa28925b6c005002603f25a5c717012a1e4a5a1c31b068d031e04a80c696730cfc20a4b2b91be07444e04b178126025c3984b0b83ba262a564c8c1178d2b1646088e101392b0e01d810082b70ee420c415182a20f240ad4a85807e29d603e809e94df020404f400180020a5a52dc0a311bd26a6020804506dd15f62bf85df0afa0ffc05782b3070e0f2c19549758af6063e04a83f7031d04961db812487a30f4419445d18b9e17424adc3b911d32bec4748afe91e7293c29848f195fe2bec06888e9808603ea473c515162e14f2472c3010039238e1dd8ac291c300ec01f836e8eb300f43ac48d187ca0c7a461c4390a0122ae25c85308b5b02442d648a987522caa453c4830f91228e04a83f702ad228621c84ba906320c445188a11361228e0e581d7118d22860e888c890632634418898a90e7072c0ec89bc90e3074c4f04831839a22fa417c4330a011e9602087a188ca06523cfc10914b62b323cec043155911d61e3840a88e711d423983a284230cd410883328f3714843c7c4650a011e2651d8a010472267a33dc67b12d91d6623081f303291c661d486d989e6))) (q (q (ReplayFast.packedGroup 6 0x1adc35c8c2515e22d4c05580ad021a024404985410f5a335c2c2821f03022632010c4f10e060dc43e5826b162216c42b7808f01b213c438183710f96030c1358783162216cc2d783bd028e05540a883c500422a7428c82b510020d04402408f89e21c0c1b887cb018609ac58885b30b9e319c274851309062ac2010c4f10e060dc43e580c304d61e0c58885b30b9e087435b86b90122024c04787ad00420de41c2810d021e2f4c28b854709d211fc2c98c67033e04cc10f89a480431e0c27887030186008420983710f9609ac58885af152e051c0ae80b9111e04dc43140c38a7e0086278870306e21f2c135802110120ebc573402189e21c0c1b887cb04d60ef43c181470d6e1ae45dd8b11043a16bc2d885b30b6a2a5c2b785cf0a32156430a880106822014057836d056a0ac421280c50186131426082f7021a043c5e98481004213b45c944f18f06051c1db8c8b0afe20043c18109076e09bc2788b81101115fe2bf80d901be0384534457f876e1e0c0a38c8a89e303842bf428580ca09bc24182850b6616ec2b284ad960a2c4a212c51309b2136c27484ed09e213142608c67084a03643068151012612b2558cb57100129a63e58ab1100d15fe40380d901be32ac3e5432d8b0618e42bf85df015e131c19643f987f22c022dcc0d91985154e26884d510c90d7e0a38af105060e142d785b115c215bc59f85368453148411442cf81c20d7a134c61b0c4618942b785690b72037c1348b78818302545e085530181048e1fb809514d1047616780d90242048c287811c994301bc09f42c7828e0254163462d821209bc31648b1897222c264ec31915090e062238ce286570bd41c0832a90df009c4374bbf85360c7a5d2c4f304da2cd2053caa10932029c0e34b7982a2048405f8286960f0364633499986a608b243cc8af017221e216cc2d900a60b0a228c4511939262e0888b068eaf326c3ab4873944e288c2678a2490e3262c43988711361262e4c68999039e262a51dc50719422ec2507ca3b0a1e28ca497ca0f125d27ee4fd8235047e263a4fdc991047227ea507cb79141d14361d985bb0aca2d442868b128bff17fc1414579867e0cda1bfc3af174a2ec21bbc5af06fe15e45708377177d30ee51b899f03a627025ffc26f164d2bbe1fc8aee93ff187c62345998132026c00e440f8b32103a4c3c1c9097526165ff8186847726144ac84d1130d08de11b891f133a08ec4c74237846e24b411c8936846f090c11b89fe82ef13740bb402f88a2090c017818697fb2a1453a82e897cf0efc20a4b13876a2c4a55cc3c31572007403582e89783176454b8147199103ae06580ea9403267c49c82371401061601985870b7e0614255829486770bfc19d4a4989a61354524456b819e053a211c58f0ad62ff4211817696df0d541a7810093f327cc28789f8969f0ef407a8c3a8bdb111c0ce82950bc316fc2c64577967603a42f6857702a115ee2f0857a960b0de45b7411d876a0e0c08e82d0894312840e3482b93fe26741188a0e905320a441583ea95c72fc45718bb094a30edc13785149307036465445e18bc2260c0eb88d88bc307740ec88c88af726645828982856b176454b82b4881b0fbc2064381969e2942198c0cf01f50cbe0398a8a865b0cbc19683811781058e0b1816107060e141e983d517ce0cc203bc2f5015e0fdc04a814702ba17842bd857f0b82156403b4ce385960a52670c4c70fb10db62ec8a9706d9337e0368c2886bb0e941ae467d874e19f20c8c3b303212b161a78ac4983b05345708a970a3e307a2f0c0af0bc20cb223ac4cb06750fe654b8ae10a7214ec1ea8c1c86ff16bc2db83f915c22be423a837e94cf0af45334b0583b622fa480cb050245227e44f80bf1201337629d838107a1336e531820916e52b9606c8b56844b2b941124cd984d609bc3744b8f85262e3a66bc1890f59335665984f7088613ec6594cd3826206f2668c325064e0be41a44ccf946a26fc0e789e4999b09dc1324ccb86a6140219bc2f9066d30fe25c853286bb0fb41ae42a7854e0dba5c0c065170117be05785ee816702cc61f436d815e0db2628c21b18a12bb60328aec89af0be419e8b73064612f426b4b7385f20cf45b94cc985ea0ad605782b4853b0a7418f42fd85fa0d8264bc279192d331e02f8c910bcb016c06c85e4960f0e5c0898b06998b0af41d1449d81e61272661c08d02a13306004801901f532fe27483a0997b2bfc1b983bb155132ee22f8aac9973074c4a4444d804a11340c34caf95be32bc1404cb78082040260cc043183132d624184d8973b0dbc5ce8afe8bff17fc2db4cb38452294c2994cb185fe110a023c3c301ea011a657c5b1195b15bc59f4ad1828e2b42655c4fd18cd32a62748c66994f14fc4b74ca589fa14ca651c45f08ba2bea5a3c03b01f917862f0858302b92bce5798b46994318cc563c5cf0a21015e02b8ac696a70a0c5a98156993f02541498604993b00940c34c9b963e2ec248ec91d0641326610f894e992f01bc0798138992b11cc52b4a99953205822c0c14d0b01324e2e784e917a5324613a8ad2991f085c1414c8d8126055a151c8e1013d011e151861f11c226a40234af195e2057a645c26f0f3d322610e80af1849321e19f8416990b0f0420b4c83854a2902640c5b90bd92f4e1bc8bd2966f146410e8b36858f) (ReplayFast.packedGroup 6 0xd44234822f005206fc36e81810b0a163c55288368dbb1aec41941bf837e1aee2ca88530dba1aec2ca821509a2211236ec6bb0b2a00ac41c8393072a1b7236fc84f1092143c42a46dd88f61b2236dc59510a21af6268885286a305ec1a983510d791b5e1ef834f161a2a9c16e83228d9305ec1a983510932118422146bd89322d222cac02b041a20e20dfc1d7106500ae0158267039a08bc35e825910662f942c2859510ae06fc29588508d7b1b24123802b10aa1af4287884e805709cc4244029805600a441046c984e61b0e1ca839704c91af635d81a510791aee0d580bf101d032e11980ca8d570d3c1aa8cb68d3b00e465d45ed859617b234dc34f06aa2d1a2a8c823023e203a1c5c389071515162a285508d0b278446481d51361064e0c982528d07023c3f94681860e216a33fc92f17ae247c11f89368cef33441a546758a122aea07ec0d101f919ce16582968bdb009c2f6418588a60612167c3ab059d19c61dc89fe8947016c437408b8116128a323cb6304fd19161d98aec8b5b0a242d6463787522e3a319c53d162a2e622f2c1b7026e06e2112c21d15e20a0c1bc8224884300d421042c392ae0b0c26884d312f90b0e4aa84cf12a5039e16282c281230fd404880e702a514760c482790369106e20d84150782059213fc27f0bca14740b1869c8bbb177431982fc8c47091412383728bcb09fc33545d787860a2c146807305d1152628f8bd087f70fec28f86c28a730a2c005801b0f4a290427e80fa84ff09fc28e8b210bae3224338443b9382279c0e78a3686431e942d58a4084ff147435a851f098e14e431b8af904fe2fc4358427f8a3a1ad4263851f0a7218cc2dd86350bbe185413f86a50c6210ec21a84cd07f6002c00b865502960c84354809f05ea02541fb88190a910c86145800b051e005c1a18321063e12e404e427f8766120c159827e8bc727ec41545d7829a052c32145698cee260228ec6bb0d56087464d869a89ef0ef41b744bf89fa2902256c3af128912760a389750bad121e1f083db07451146579815087f308fc22841bf891a06fa1e8c0bb12210ce62b688a284ff2d9c5a840e5817621aa06dc4bd015215e2010c0db0e4a013434186850eba051c07286e104fe0dc411487b307ea08745a98c25011a025405487b100420be453f82bd067e294c191427f8eba1c94026878d04d603943708277028e2c4410e85b10ade228c0108c25139a02a43d882070af10396026826f159e1e6206dc0e501b609bc02640db8a0e039406d8165033609fa17ec2b307a1066e0328483161218843118a830ad212b2087c0df07ea2e92072c0db009a087464d86d681b71af42438147009a058c10e8c9b01b603943c383c1009a0dc43ca879716720fd458b8b5281cb013435e848701b6087464d81630a0e043c3ca86750ce6066c5ab82b701de0394114c4f70451066e1b8879707ea0ea43398675009a087413b8115078210043c884830672105c0cd8c6f111e036407980ef127a0bf4148829309d21e4c11482f9123a0c7c3d18a5311ca11e453f419b82620fe424e89eb135e07fc10281a31386244c0cd89a0893b06c457489e910820d6c2398a5713e10fe649281b112750ce61e08413067e04f40a085e50f25043e02686bd090e036c10e8c9b0f0d03961e08b5700e60d041748a8b00860df4264833881b70874283814704d61adc5688b2307f2273c56f80d901ca036c08780ab098612fc24184810a3a2d5c33f86811725121e35e87170a0e1914323804d078230746318b8914b218642e185e30c221c541c180a9015602bc1b8871f0e421b2410e848704fe1c6c2098b5700e6298c15b849c890f043c086838306f2120c1668a3b160a1364013844f09d6121a364c41516720d0438e871b175e2c222c0c51f0b011af6026821d0eae013235bc50704d632ba224c51f0891103635b840c86572b842ec84c719b909fe35e810304fd01de057821d00ee0e0c19546c3898e14e41bdcc2106f618c235ec7a9009a2c843c84163898e0cb4057816284ff09fc36d804d043a1d6c31687a884ff01345bb827f0dba1af45a586e10dbe028c263821d012a22bc45d8209113602bc3644449963e14e213fcb770146013413f87ad04de2c9c3c9427f809a1124392821d04de09fc38b4449809a025410e88af04de22cc53281af0afa112445c457d915e29940d781ad117222b4435819d158222021e7c10900ed0e1e2be8387079e0ac235cc9a90f411ade53588a28c1b00dc5ee4381804e0e02163c3f7058d17260a3879e89db25dc4b0850f12f111fe27684a7039211fc4b2855912cd15fe08f802300cd156618c80a28a830ef457d44f1806a1e8a276c949039e32e44a2894f0346069443d8969128e108e1658027095617b2065c0cb084511fe23f88b4875f32e44b542f789820bdc1d781a310f5131601c805c85ef0bdc260c94903a2251217bc3af08fe06942628b0d09da0bdc4b989710342143c4af42f7875e1314260891b00b60bdc0d0813912c6047c04b80930d851316262847f09db14ac4b744c5875e32f4260c1c908fe310c12581a512ba25a4287896c88ff25ac0ea8948884b22d40e68948875f086c4a742f786b6024c04b874c82bb072405140c5858a01d2061c109076e09bc24180650b922c4a047c74f00431e0c10e8021100e179c3e583f5028e)) (q (ReplayFast.packedGroup 6 0x1de03b808f04de09cc431408f811e01dc65580d9077202c40a184fd14be2bea058c08f00ee32ac06c80b10287008410c835f19361b32058c08f00ee13f4058814707722bec0b28a9d062e329428d850702860414134826709fe32ac06c8539069e25ac1af84d5032502c60b280b10d9909a60478b2705021b32047c077195603641dc84fd15f609a404783f70dde2bd42b785b1191e297c01042698daa051c1dc8165190e322438241938802064c23980c3889225a203bc5db076e09bc13482a701860ee40b28b4b043a01dc283879f11761d943b381c9012a17ac2e884810e060a8c2be88b280ef1da43e580770f99176e13482a701861b943658165169601dc37345d187722bfc3d284e9052229442e881228aeb141c2ed42a782ca15d41538507043a326445d42a784d60a9a2bac0c304d60ee430685750d6e1b4a2edc2f5098e21ac092838316062fa465685da8c1b09ac440426984d209bc3068add17fe22b43b6460d84d209bc153c0c307722202134c26901861b9436583f7028e21e40b287e1043a025410f88ae84d3030c13583b9115a15d437e40c3818605945bb40c38772059464380c304d609bc472870119b1030e1dc8165190e1b4413482a70186066c2838768854f1d8c3cf87c884d30ee40b28c87153a14e41a7840104d22bec57f8c8312b623c418683190e061c543068cc1019e2f6405b850b01ca0a9c0d0867a8da31b44374470182c61b9a368c6d10d6e22b4380460b85f2202c5ec426984d20edc13784e917a6182a374c6cb0dce058c374460b843a182a43cc3b911c2027c3818c60905f109c4174673888e19ca167c3f5059d06061de8180823b0ecc08e439d873a262a142c21d050918ae0718ba481cb18ac43c80bd01c92396135826f0d951b4645686d09187230415148bb84de0a1c2d885b30ade173c3c9898314a10a062838c37195e0a0406c85b31926319a3cfc3b7028e2b342748b070f3d1ade13586b714aa2b4406c85b306f2319c2e78cbe915b0ee459b4449889228ca44dc68118a922062ba868286432e2c19044ff89fe320a2dcc681091116de52e83430b6d011e1a7840114ba0a6c023834316fa230455c45b791c616e45be4575812a0fdc58885b10b6e15bc2ba8bb502a1203606c8caa9017100c2858cc48a8b13f462744498826288a153cc6712b623c406682648327306c61f817d16bd060607a82a681630874224894f098e130c10281ff11ea251c4a4807b009e151405840dd89720cfc06e829d16fe060404d809916aa064a401c4b90f091f7e3ef8252832713ec0c9467d812a19f23fac1dd116919f633e81508fdf051c3f0c7ef00411f7e5a282508fbb0cfc5cd47d5843e30023c9c79300410e9e1d38c9e8e9f03cc3a74785867e2dfa3b9c91b12ca0d6c4b6457986220faa19bc225066e08742bc878519361dca2bcc147043a15e43ed83f7012a2d4a2bcc147043a15e43f081630fba036e57780db184915e60a3821d193630941418c89101602a42da857914c6185425e8cb510051c1e0b58ca6844b0cdc112821d101a326c3ef43378efa1ff444083370fa90a7617c8b730992132c63a844314a60a7219bc1470a0e2e1c60e8beb14b2170c2b686110fea1c1c054833f066e298c25e87e709062c3c5824881844a1fea437c4bd0af119e60b286788e0f228c3ed46ed8dda2c84383486b8ac2158c570856f167e2f42432c5dd0b760edc0328ba0900f29bc0fb4555822605020c7c18f0aa90ce660e833887f70bd41fd475391860d1a286cc050bb90896286822515c61d4a3f7c093042e2d4a112c50d02960fc43f7837f044a1e123f7c77d16ba1ff2307c14b1919143639a87730faa051c11243cd82d625ba1dac31903f90e1e057810907fe0ed403282b30c1e14341c343cb879a0f2a3edc7ef043a1f6c14185af15c22ec440343cb87962fa242fc3b309062b1a1bdc3fd0a3e0fdc2a482f506f5216e00c8009026603ea35dc7a506322eea074c0e90d761b0242bc8a5126a0754490484191be28dc0ea89c0905727940e589be90430e341c7847a8f5b27e44ec44a193ce1eb44e0441d810210742508530903302040e340338066114c4c24809932226d40e589cc900b1c0c009800511d20dcc1dd805c9003005460847b393ca23740e689be8f632734491823313891eb60e688de8d0b1a143d687b1039a23623d8c9bd0f5b076c0e788c689cf0d3c1f5422b8882142400e822b09cd04d60048019020104b609a8b6f02591ea60408c148f430ef435c479988fe252a319c4c70c651ae65c586b915f51e5e06a814e8f2b1e340da4793812605423c8c013000e02723c6c131006e03ea204c465081115de049857688a309b406f83b708a11e1e10a80bd113d1e0e0098b968ebb0fa445545d5878e239a2bac0950aea17545e688a28eb713cc58c8b1b06c51d5e25a83248e9f09e4650474d94822b2c633467d94da19f2390c1a3062e2a9c0d282ee8e3f0744419471d884e302238dc67f189a178a38ac00317b503a607480df0ded1c0e0028bb68dbb1b742f146e181b22baa36ec133046d1b6e10f8c328d77038c3a0468188b2115c57d4595819a121a1a8c26d024906fe1aa899883030cfc17c8bcf16fd00ae340885e805320dc015822f0d7600a40df86dd030216142c78595156a2a942368864805700ac41c86bb0db6) (q (ReplayFast.packedGroup 6 0x296c03b8a5d16721ddc3bd821b01610a1e1e080770ec2100420988d504f71ae43c88ac50a42149411686dc82a32ddc64381510de1090624a84ba82b30ee42008791158a14944ad415181621bd2092c047015e049403b86fb078201dc3e38401028e072404988a90ffa05440ad8a9d116a2b142ac81558a4a29020a8c11500ee0f040a388a90ffa0d3c35a86b308020b3c3f582a117062d7c562806380c6237a092c0770ffd02be03b8780808f056402380af024a0544010878a82a3008406f8109028e0edc13684510a0e0d4404685610ac6159c2a58ae10ade18543128155167e145c1fb853d0906131c26987ab0f4e135c3d7412580421ed2057c159008e02bc09280770f8a037c1368109028e181c2e483c716b504960848077024a31720a0c1651235049606f810904da30d428383cb024902be023815900ee1ffc3e380df0212051c03b826d08a2049404685610ac62a5c2b78ba902aa0fdc3f984b90f0a02bc3fc40478e0e056401080470282051c03b815101b61edc3e18507183a0fd45f5856d02ae1f04451808d10061efa0a8c1150782051c03b81510f6e141c60e8beb0ada1f0445187bf0b6e321c16787bc82a3054408a83c10a0e0b1c17e8b25050e16e413d8483048225a2143c115058e0bf4592814700ee0a841a08c410bae142414388a30ada307434b8b5f06bd0a1e35387d10886296417f858a84f7051c03b87e306721f3a120c507028e01dc16283b3090616e413d87d1114615c42e7851109d2087c0c78b1c82a312e4323834f022a0f04200807704820a1c643833f05f21e145df831f011a0a9416787cf0d422e2460e85810c1618642b685c702a213a41198bd2850f141c03b87d3183a160430c856d050e16dc3f242418a0e051c03b832d098e2fac15885ef06da0de42ef86190ada18d42db8bd10f9e2cfc2418b090482144217ec14700ee1f4c19c87ec858f01dc1638beb0fa10ad61a788c28283011c03b86e30a0e01dc0b286eb17d630742c086f50c322d2c14386f0808f01dc37d8115078201dc3e3814711521ff40238b4f056a1a0c16388a30ff215c45a585bb0fd6311c241851901b2099c0a0805b160a127215ac3c100ee051c45487fd069e045420084b916ee1fac1d9848309020ad2023c0770f8e051c45487fd069e04541e086b50d66011c34182c711461fe42b88b2505fa1fac1508b7b16be14241afcc4b0a5a110a17ec3c1058a1464133821f151e04c4338404780ee051c3e388a90ffa0d3c08a83c10d6a1acc20082fd0fd60a841af804685fb01dc3e3814711520bf43fe42b580ee1f641a7811507821ad43598401163a150464180d905220ad43fc860b0f0a01fc2b542b5828e0acc16685c30b8a0ad42b783c515e9120664a8968808f011c07888e287ab0234148860486bf2e0c5af415980ee05643b042a78bba120c634415982b20a9c03b83d504ce1e0406f811b00ee05941af85070efa2a740cd877706860d043bc85750ef5049e0cd8385024d0f561368862879701dc2b0856315c215bc59f81510a7a023404a87d109721e1467087d286f7038433e435f8a0e043a199c0cd11d105660ac82a780ee1dfa0acc07705461d843c0876b02960564454877c82b301dc3b5814b054e05643bb8b4b16ee1dec1bd877882b30f0408a8b4f00ee1dac0a582c503221dec6438779188e0fdc04a80d902b215b45708bb0854f01dc283876b02960d3c08a851f0cda19bc1e0840105fa1ddc1508b83054e15b457085490a7a1dec25e8341056e3104199850919610bf608a83c1059d0b4624183b30a0e18cc2ee82b3016216ec05e82d0859f0d3c20082c50906226c22441918a0e131c0c882b307950a9e03b88a30b6e1de20c8c50707fa120c2ee82b303210a8e03b86ce850f0ecc5848483046a14420b4c11b02d10a0e10e894e850309dc0b58b2880ef01dc0b58077194d09a644380b911fd086628789de80bb01740fe4193831217920c7c13319a505a60b48ca6811f09d46274077843a01dc19b83f5011e051c36d87e081bb1b6c010408f8432099c0c78077066e0fd40c9808f043a326c3af8269022a19a433583c118be016c039876d01621dc406e876f0ab618da10cc08f03260a0c0c78b27043a0a1c010821918720a043b6428784f2087c4a64283964e1d7a140c5b10ade2b943c9418f80ee0cdc0c9821d19361b34333818e8163120c058426980421f8464783d5184616ba10cc50716122a1c61c419380ee0cdc1fa877502961f8410e86da831f09bc07083f507522cf41438385020e042c2d885b3166a15bc538856515b213bc0a882cf02420b2c2d640db8bce0cda047c26b00ee0cdc5888c81167501de0c9808f00ee0dc41dc834f0432051c0b1821d19361a2434387bb04ee045440580db0f720fdc04a87ef1532087c054818f054229841978c41099219d20c7ca8f00b619c406380d9031d036e03b808f0326087464d83710432058c3dd814701b508660c9808f00ee0dc410e8c9b0ebd064e047807706e2064c0a1821914ba238c55980f10a4a1a4c0234193843a064c0a3808f00ee0dc414185b10ade228c3e54219832608740a3808f00ee0dc46128c89050602a42da8615114e1f3443784d8832701dc1b8808f0ed1050e1dc828b04fe191c57d852b167102c626384d90c22176457082fc811f01dc135827710c5) (ReplayFast.packedGroup 6 0x1c5a2a5c1cf137626fc28789b487331b7433d43458d661abc329869716ba19b202ec68d00ee192202ac34f077a045402a8b8317f60d3c1de811510b22e0a02ac055043e09dc285811504ca0154219857d077a0dc41a7854b03fe081c626822d163a0dbc6378b9d01aa06c45f0839900ba00843c88b0b0a52167a02ec43306e209dc285811504ca31341404055822a0ef41a780550a9609dc02e8473036d017608a834f077a202c20081b7090a0d2429f886080ab142c219811506e2015458e8c4d1999015602e805507b6303202ac34f077a04542398055011709dc0db4055869e0ef408a850b074611e4405808b03ce084c03e805481170ef408a834f08e609dc2858265074611e402e81f90492082c29c82810116104c0c7c18f13d6156c4f6418f947e13542698a4281172da404580bb11da23ac26788ee8117245c48a84cf123101761de834f022a202c285857d0972022c0f9827700ba09942958581170611cc5ce818f068a25ea2c0c40104920a02045c4b90afa04541de834f011607ac2c585410b022d622c5c08b097215f408a83bd069e14ac294885911822e0c5258b9c811712e40fa808b00bb12e408a83bd069e2c742a0805d0b032e0c1ed8bfb0a5d022e2be852b0a5221641de834f022a202c045850b086e10d45c183a307d62e741608089165d15f608a82770af90c0e218880b060515f61de80f518e10346003801b01a20a8a15dc57d0aaa0aea2bec4b9187a0aea2bbc3e107b611cc5af4555802a002404f8c4485772d7c479406d80da0aea203c0690aa90ed612c80d104a50176021805c8763092c65e43ab862e0ed21b0c3ab06c104261d88109080d15d61d8810912022bf22b9c1db13b9159e0be81790fbd15960be817904a5158e40381fc8ab7133c4f7455180ee2cc4354405d95520172261c07f09850aae00b82aa8a970dc43d0412d806e04b221fc3a90eb508ae21f822a8a931c8458643c98cc201dc35840af815e1c4a1e3c0770e710dde3bf80770e21085e2d78377152e2b841e483c7183d07c610b85fe823b01942e785bb0aca04743224023804607c2183c85d10d20c1c40d453d84d62a22296c14d0e59131e13684c70a5914e608a8c7e80a7132c23d405180a2014c540452d876e141c31584f30ba91436241850c8a3301dc38445178eee01dc386451187662cca284c26d0ec113fe0a3876a89df0cdc3a040a38636028a26dc8fd03a223e2255c4ab10d913660138672893b127432f44d788f20bba261c791029d1306511888f05962872255c88503a221fa254c8c511ae21b42f688d2893b01dc3574481801a189a0ebc833107a075c4094029805220f209fc397027d11ae41c871f102511464cb88d703a226ea1e5c4c11169090612089dc86a30d4443d429d817e2262134c29d04d10f1648581cf11f90ebe14d8a9486f302040f385f286db26e45ba88d486bf0b141a54351916a02e447a433997ee16f204ec1c901390cb65f185308643221444981d510d90bf62a88848859f0b3c4c78233123d0b3e118823d1259074e0e98a24858f242c44e81dd11f10ac6512899503ba23520e9c9b903a62652155c00b013d09a613488c8854b178414c42418482223a151c61704c90a8601e80450649015605b8055155d00a60148812853b0a7443680bb10e90a7605e80bf1139015602a80b6850f2154425835b104509ee162834484bb11ac23789aa84b70b141554241817a241a0f8c11f01d506465078a1082af055c51b4185863628aa0c0c16f12dd028e0f880a28283096c0a0415b85ba2aa20acc1850b19055e51984cf147105560d282ea82a3237c05f89e6828309741d140a183920282092c1d111bd036e2cb83ea8127290418b8a9c808f050404980db0236011c0e481510e0604920a8c93901c201dc3e281570f85050604980db008e046c06f89390e060724092cbc70249024e0a080db008e01dc3e2811b02a2024c07f415180ee046c04987c301c2246c20989308127024c0e4815900c7018c45a414181b6037c08d804702a2037c08d815501fe046c0a0415581be046c0e4832102b205540ad811b02ca25ac3fa894482b70ee41a784010a4e14ac6518a4112b6033c2cf824082ab319c295815482af072404988df0d76028a0a8c1c902de024c48d81511169055648f893503ba22920a8c703178d036e06d8ca701b605aa092c09311bd036e092804702b6036c04981c9014622d404981c90146237c20980930392028c46a40db82a2051c19b83f500ee05541e080db0d161a3c348868d0126086c28383a902ae15b42b88573152e17642e786150bde1f0408a833f053a1ef42418b090a22136c26c827109de13ac25484c30c1105560a3807711521b8a0a8c1c906420ee40a8818102aa024c10d8191153a251445a894f063629f41d7419180ee0ee43db8c5d183a04142b682cf0b6e1ef20aac3b902a20ee420081c90126064420c8a9d116a0c640aa8ac48323024c0e48321077210040c88791158a09ec29086bb045a1b820c8c8df117e104c0c8852b18ce2374099823f119d06460e48b0b15420c8a0a8c07702ca086c0a8415b824a011c151815b00ee1d842bb877c82b70f0414381c902b601dc0c880a30ef2024c25588d90a56328c0c1874d11b62d2c60b419187820a1c03b8b77190e1dec0c88776850f0f040e48093050e))))) (q (q (q (ReplayFast.packedGroup 6 0x192c01e806b0c9e18242e384610c65193e0c486468c9701ac5e542e78c8e00a41c4839305ce191c0d180288c8f0d4c1a7878f0d56191c1a781a70c960a1c277464b875a09ac424464787120e4c176845b06a60d3c28086ab072e191c53b834f050e0bf4320464787120e4c0d482ec85cf0694176406b80d60b9c1a183df07260e2432383250c960bb403982e88c9706940e68839090a1b22323c06b05ce0c6c32381a50c89192642886bd1079191e173831b00d60e4c1c482ed034619161bc8608839b204c0e6883c80d70f7c03584b9064901ae0bc835507260e5c1c484430c8a01ac1768647035229da323c34f06aa0624561464585ce190e1a182e982de2092173c39307120ba40d582e68c831bb437b463f869e332a31ec3ad0dc518ee4dd81cd13bd18de49081d1123d17ae06a80cf04a90df6042837d0bd6053a31ac2f7117918ce0c182128c5712544c38527157d189e50681d5119d18961228c4c857f0afc05a8334871b0e341c8805888ff11fc4be44db89b6227230bc09d0a4e230230ac3ad0e51184618d815c8c1b0eb40238728875b01dc395821d19361772181c3ad169903461ef83028027004c0684567845e1c6a119c56700b9008e11980228c17017415d449b82f6126a0fac83103e915962b2805c8af705f4271828e83fb15ec0fe4609907220f40e788508c0f0cdc39a45ff813617fa302c2450b3117fe0c581fc8bb7176c44745f39126221c0ec887e8bd7035412a45e589720c9a0e0c48f00f6070209fc389027d126e238849a89a7134c2f289d3139208cc49445e58bca179c119892b099e249a2f3c9d1099e27522f2c9cb099e271a269c4d309a213544a08a050466285a269ca150bca08cc49f84d31285179650184d3140d178e098816e8177254445b80bb11ed1786078801c8bbf01dc36345dd8e4e01dc3db45db8f0e227c05c88ca8baf1f5c03b873686bb11ec147425194e60d720e4c1c91031008612880208bab07243d444b7896e0082248c4910041110e22180208ac7158c01043ab87560082094c1c90251130e0e484c28ba7072457b45d183922f1a0c9c1930041023e04780208a8b151401045cf8faa00822e4c8ab0041171e0e48baa8b8b0724400441d839210722dcc1c90e3916de0e48ac88813072420445b5839217ca278c1c909e116ce0e48790814f072405344218392108228ec51d0041107e0e4841e830707240c14559839215622d8c1c9171516be45880208b5b317c01045ab90ce00822ccc1c91885165e0e488a08b170724624458183922e42216c42d004115f661880208aef07243d14555839216aa2a8c1c91541152e0e48a9e85270a4c01044b389660082258c4b1004107ce0f9802083df07bc010418b831600820cac1c90329079e0f3802083db07b401041eb83d6008204dc09b004107860f0802083c7078c01041c5838a00820e1c1c30041026604c80208313062401041c78392071a0fec1fd004106360c6802083eb07d40104541987e008225cc4b9004114f619b84830e8d072e41c883d039620ca10cc219199e152c506850f145908666678219139909460c4827304a112ee512899503b2277224ec96b128a07644a7449b893e0a3a005c00b0aed12460058c588167002c059444380161662151c00b054511060058674886f002c635439d80160e7221ac00b19a910be0058cb2885b002c625440b801612421e4c00b0c2d0e6e005849a8733002c5ec437d8016102a1a2c00b06f90aee0058b5e8557002c52942938016293a147c00b08850076005801c851b1164468428b845e011a11bc77900ee1c3a092c39507362afa06dc1bf01b50296092899e80bb017405284050689085e03b864e80bb017403b80a50cc6085c32041358eba0082052c135046e029403b864105162b7431d428b80ee190402e821502f205f41358a8909d20e6210fc21f004108de35980770cc504d60238652814b0a2c220817b02f210bc0be805d093a07dc09a82370a56140413f8009002a1aec052413584fe05e40bd81f7087a10bc42d8135153a0c6c2aa84ba8517127413f817902f607dc200817d051a01742f18529051e04d41dc828b15890a3e0bc817d059d0a3602e817902f62024010817d0516178a052c55501490a2e005817902f607dc2208437085e14ac15d427f82f605e46228831004107de0fb88710041050e005817b0ba5006e1248c4d09ca14ca008c371008d002e14780110afa004432a828d00160a2c316858106e2150432584e90a790046146850700ee051c00d814300220f220a1c077001609fc21a842d02860aac5a586a909121a9404a84831171006e03b800b04fe0a2c00d816502d60dc42a087a502861e3427480d918ca1544352885f0ae10a3635a80770cc9005e18d83ca8017002c03b828d079219bc35a801196ba1a62005c28d0016006c00b80110cca196c321866107da180c328428d84fe0a2c005801b002e10d42168011051a0cfc1a084890b2e196c32c865717920a4c2c5459780ee09fc14683410d4a01dc216843504fe0a341a08489067e0a2c24186ad0b1725c42098a3c851f19bc03b8642851b09fc147828d0421160631f80770c7907e634281f9004115f610e865483f707ec5858020842f085c52a455b89961f72026c4d514310086010807700990086010872317e217e457087251762) (ReplayFast.packedGroup 6 0x2ac04880770e9502ae04880770e5e2c84048c1db080a1cec02387cf0a2e0a2c1b887e707521cec1fa834d045e051c3f5850707fa1a8c34f8c1d14b22e1c5d8851f008215b405580ad021a18c4048860f0a8e16a42cd85a3053a28ec0bb827c853b11f42d5428b8f9e1bc461a87ea83b71cec0ed83f10a2e1f3c30187ea83b7076c3f442618312094e10f81fc83b701dc3a441cb882622620d6c8df053a2da20c2c2bd0ab505f60b58424829f05e40bd8032824b20bc16780f481ff14a41f540f381e6289207ec1db053103ce2b988d480b3279c1e888de80770aec1558530806700cc29f80ff030a2cac1ac403386b200cc595803301fe0c6c20d4033829e03fc293852b096a12bc00b8c0f045e0d6402c831d01e618ac09281cb01fa00ec2bb803281fb09640be81af06b903ce02c84c306b101661ac814f08d603fc293852b095e005c60782730aca096412983b5086a0164006800504c203cc2398b83037601d409883ca81e70f041dc80fc80b307d4102826101e60b0402c81b117c103ce00e80f30515053e0a781ac851705941e5414f86b2053c10381ca829f0d6460780ff062a149c2d983eb1182053a0d6c20703e903fe1ad8c3b06b1005e07f8017079903fe00b80ff172a14bc12b8359080218fc59585b70b66047e5518a0081ff0d6400b82570a4230ec59585290f1216cc116401784ae0d641ad852b0a4e005c08f821b131a17844154017871e095c00b835b0a5606b40d78409063a14fc13b840505160f1407f816505d613043b987468857336c1df84d7099910261ac801717190f16520853e823f047c0fa438f86b614ac00b8b6b04ad0d6e1ac81d3002f0d6429f8413095a0d6429f8413002d014e15e805284af095c29f83cd04af1014306417d82fa095a174c42708660ba21acc4b9043e07da164c8c503aa268a152c525118204a214cca37141214fa138c2c51831097622b857a84470aec29941f195522c341c78ab6823f304c0e585b68197303c27340339066212c40e8853006620da064c3c511fd01ee03d89df007a02f4064407b804e01ec4d5804b019628c422781f10236047c49985d102ba2db41828357054a065a0f8c07b1356032c518844f00960854133802700b60a44117825d048a05744fe8305032e16342c885a10b7e169c1118295053209c426082c906b2064403b81f11936104c3aa425d80f626ac0658a310096099c0138291045e24cc1ad825d01da2fdc2ae425d80f609543118336819708bc2aa8247126627f4011c11f019615742d2802300ee09c203dc03d0eb210242ea81950b6228c421584450ca2068c448807b019315dc484407b943e26ac0258027051229f44d58173145a26ec246807b040e28bc12e8bf90b1a150c2f880c909ba08b44fe46518baa1d6451689df039e0de44dd464f82d61272325c64b148e291426889f28c9729244fa84cf09aa27da314c43308560aec2a0438f871e18a22c0c319007e1602324c0d507d516662cc89e68c8f115c1cd4553908a154c42184cf108d190e27a84f9051d18ee51184d513b914e650d85388c4f18ec46b425784ae017230bc03d0c2d1896044800507d6189c03583490c491096212894e8c8325ac4a781db116918ce5868b77154d189e18983170b3e139c035891c87d30fa41ee83e3014d18960408bac83b3076451a45e18486248a0ecc99d03b22792296c0f5077a101a1aec39306a60d7227fc52d029613fa296c52d0e1503d607a85e08bab00f422d81948b93033c56145c784d609b4360459991be076c51b454983f607e42aa821e8a7b0224546449389f213d402a828e88f713a404743d78b9212e45f14397937e074446e4235939a08d44e2438982f205ec0fb422984520a4a183c52b03f90bf6270860b05d3015428042e782d60f2a167c2c118590a1e31389b484970b3c62b41cd93b6221c4ef85ed134d04fe24f849303ed01060a6851f07ae2ec2015c1a3005607b40d281a10082092c09f40418056069434d804103420d3c0358aa71096203c17e884f05961bfa015c1cd00820d3c0358aa707be0c943ed802b050e06941738413069e14f441642e7869e0f7c19283070fb50a1e0e68041069e0f7c0358aa7064a1f6c1a5802b8056205a0e6c395072e06840f781cd0346068417e81a1034604fc020834f0c81073656b859880830d3c1aa81cd008207341a7806b154e0b9c123828685cf06fc0e6424f881207b2020c041048a0402125c5550dbd07360d086c280d70b9c0e6824f00d6119c1a9824a849f01ac1a7846706a6062428041cd85ce01ac1a78b0d02f20f7c1aa8389049e073425c832300da110a0e6c39307120bbc035834f161a0f7c0d18073039a0de4191852b082a0ba2127c2e700d60b7c23d83970a92093c53b806b069e190c5864549869e01ac2338cca88f70d3c1a98ba685cf0b9c0d4806b05ce0d3c58683930712171c2d88279034e190c17742e787c214cc173834f00d60e4c1ca83890a92171c0e6820d8d92083423d45c780d60d3c58683e10a810b9e361834f00d60d4c1aa83930712189411682e70a920abc01442e786aa01ac02283970dae0b9c0f385d50416337a173c1a50c120d543618353031208b2125c485034a0734364849b0c9107361a788390c120abc0e6406b8c8e01ac12582450d8501ae2e382e700d605740f645c785ce)) (q (ReplayFast.packedGroup 6 0xb140188455035e23144678339052a0a5c18283570b2e174c46d8985045e08fc28088dc8063008c46b8031009e16f2018c02d004a008c00180270946234c45f88d70062237422e80eb01520e041828c53130e060c24b80ca8063114c01881870b0a013e2c7819d118900c64628b850b1a16fc27984d8805b009c15880270046009401681fb01720804163402d8006009c14c802d0046009401882c5117e07ec14c8203118a01b40ac8bf4806300c400186768063009c05081fa805b234c0ee8992804f009410a817f005a129c01881df0b3a172c01188c5009605cc00188d3004e0a2423081a50342235c46784a9033a0b2c2368447060a16342c989870b7e153c24584d900ce15fc2f883f309d60d82018c025004600c40d28003004a013c10288fa809f013c1028908809f025c2f68205120900c605c8022805b008c0018031004a0a64016804f00c6234a027c203009e236c26788d6809f080402780b9084623ea031c0b904022412027c0b904022422018c1a5004900b601281a500060a6401882c90046108c016403191a607544db402d9376075446b4023804a008c10288748047009401184ab034a2244441846d00062234223886d012e221403c817506420a240168a9b009e16342a18031040e2252018c5bf155605d4001888d0512123c0e085f104422224302854b10ee00c444b402380062234436802d004a080443a80230406225444181a5035e21fc4458453130a08fc11e8231112e21dc12488888047009410083511132000c219828a8007009400180930046018c190820106a2072c00f40638046024c0428062814300941008351003e104c46f4085817202140118093004a08041a8801f08262442042c0030532075401180930f320db420988408047024c0128003053202840fd83210b62068411782c9050e02142aa824710ae008c4d981d5119902860ff80248127024c012815d063200fc0018a7d03a5024e0ae8319004a0694001820710e50216001807d8a7e14d2036c8db03ba266a017c48308a1000e036800300fa117c0428351005e060c4c38093092e16c405284aa81270dc40b2408580da000c03e808506e213f43838165116a024c17b4085869e117c02e85b1002e02842dc898716560aec24a852b180e02142b58c66816f2e3420983ca814b136c07580b90ea6231c20980a480db01f422f802504020794017c317003d000e03e845f004a000c55382a9062e00cc100801f911e03ac483400380fa117c01282c500da0c5c16e81e519761e7458684510956000c002801f005e22fc05c84db128a262405b819d00960d042c9816d0a9e046c033402f804a079405e88a5004a079422884ab118a06742c68b2b0b0e14ac017839681971d4c1a88413165502f622884ab0c6e074405e89bf019314ac59540bd83a200bc2c2858f033a268a050c8151076074441a406d817a01b4050852706260e2c03e896717da032c2cf817b09320322036c0bd00da028429383dd07c6029c019406d88be02f40508527053e01f4036819481d702e446a406d804a06940d08179014214ac2f5806d053a10ba036c4af004a03b4075806c81db009400e808506a210ac0b540eb84120e32065c2ab08d6167a064c39306a60d1417740bd80fa117c01281e5161a2e32050cbe7079901f601f831d08be0abc2e280a100fe020c2dc82bb019500f61768090804b103c012861102a1009603e803d004a19140a8407d843620fa01ec151004a00f403e838902ba16d41bc8577060a0c6446080eb08b602f424282ba817b0a640a8807d0632073c06480bd13b6112c14489b1091a05d4012830501d617540d489a708b601241c480ed04aa0e6c10940ed88b6155412289e5138a13740cb858d0be211a424440eb84360732012c21b02a201f40fb8581010217cc4d3841b012201941c785d1036a009407680eb08720722076c7a509ee05bc24e40eb88ae09cc2804025924626340ec83731856090c19b8923131a00940fb8299089a16142c4858f0abe03b40758c2b138a115c271849b17ea278a20dc15100fa05741a1864e80fb0544120807d0b6a12ea207c21b13b9073e44381cf11090df628789cc84d30df40ca41f3981e029a0bec1e9176505460f981510762106c0f98269084a05f424c840e884b104c61980bf817e22d220dc3b1083610cc320441b82a207ca207c087038d07ce10d888680f707cc01581a103da00f420d82990ab20de4103840f1122282c23f807b143d106e18d8b430a4e2ef2207c4cf112a26b42118a2083e7106c0dc803d03ce07cc14c843513be269c4d8846d091a103c47f807d193a109404f4435883606e40f9829909aa25a4219c41302d5106e10d841a884b0c140e6441b82ba0c1418c81cc86bb0d744f184d5145d0e3e443838f13bd10260b7864087a3302c1f543b1911e277405f88d4849b09341d843c593ba1344513438f8596276a1aec4d1099e277a193ca9d0c6508d611a89d683df07bc193435b856e0242197c47d09060cbc0484359877e0242175c20f041207d2167c75100ee1fe2160c389063a09fa155c06b181e167a14ec821157901ae1a7806b154d095627084e504a90a2e260827d85d602420b0c73300ee1f4a0a6c14d02c1076e1f2853082ef01cc048405580aa14fc248410d96ee0242056c483012102ae2418a328123) (ReplayFast.packedGroup 6 0x190c27a829309220eec02a807280d72c3401a8aa9077601ac12f8b82808b00d40118b0d008a068455483bb00d605e4006840100ea007c65e80811706059433c8119022e14ac015408189ea0014321829300e5007e586804508ce00d4126802315520eec0358179000a29e43818715003e2e0c15d822b00f70a4c299407580462c3455483bb00ea059420c4075961a2aa40118035049a10041dd805480e318ec14c4055856a1e0c29288e8806b008c5868aa90776119c0358179000a015423e82d500e213a427a84fd090a0a4c147860b09222fec01a81e700ea0e8c281807b028a0f9c25284bd0a7e101426480810a26186454b85d915c214ec34182cf015e0bd463b8328810300a431e83ad0bba1f1c61a850880f700340bc8aa900aa01c42428005161a119c27e860b092200d403a806b17f6230453c8b0d15520eec16a806b17f60e8c0ad804502f2098c06b801d17fa30a203ac06b17f6119c30588c102f201141e44035961a01c4554805508ce05e4002848509ea0a3c149803500e707140fc407180aa119c5548179000a01c424282bb0a6612c42208aa908ce2c340bc8005090a12445fd8023077601ac00f8a7a80e300140c44059942a179c26884d5142d015601a800d0379014e002842c806b001410f4029808e171a011c00d161a2aa40118028805707e40a180e480530eec6374023804604ac5868a7908ce2aa41dd806b02f20014014800b0a6614bc5fd842d14f500a60118133161a29e42338029000a05e402a40298322218c22484130a1e28a2011c10315510036006802300e62aa2011c00d005201cc262400d80460034014c039000a087c2b14023804609cc34e84c5004613f416f897f02ca13b2011c4c505ae0b7c01c869d005214ac011402980ba00142168029156e20141e4400d807200140bc8b0d15522f5416b800d031200a42168ab7079200ac017c165153900ae0b6896f0a562012014c3d907b60f740b38828803f0ccc65e400d834600345548bd5161a007c014802b0a4a2eec0b7402b82ce0eec15a40299552007c58681a3001a0eec4b78525104e0ad200fc1a3001a2f5458680050a6a32f400f83270a7d007e2f187830312256a006caa90072119c5ea8b0d00d605e44bf800d003e1494011cbbb02de25ea00fc1f90a620eec5fd853d07922e0c321849f031d00361dd8179000a14cc65e83db0576062407d80cd170500160018023000a007c006802900e6102401580f28053008c002801f03fa000c0d580ad0125007e0178005004607dc00181a7001a2fec0018005004607dc0d58609001a0a9410c400d80460014006841d0875003600280230b310016011803500e212640e3808700b200140388499038e02242a8801f004600d4293800d03e6303c0f483950d92014c312400d83ae0f42002c071003e00d40118401000a149c0538395072608340eb4005800601c424c81c700f600140068023006a10540148075068605f2014c00300e212640e3807b083204dc0988401003e00d4011819108ba14a405380290c7d01ee1df83c1090101c601a8023094214ac011803503ea000c0d3801f0c4e1ecc10d837c803f00d401180030356302c0eb801f176500d60018421000600d4011815d00660c6c18a81ab034e303c426809d0c2e01fc07f821b0f5900ae2098640804707fc015807b004500ae05c81ff012e01ec0ff802b00e205741a38b8c80e301c40ff815d016d01c60ff8b2b014628aa017c0810252000a015c02b014200bc0428071000502160ae834b03fe01ec5c6402f8056001c0048005005e030c0d88002805f11f420580ac805702840ff815d014a02840ff802b02ba02442dc807b18b600ba015c1ff014205740158b8d06820b9a015c0a1017a162c0ae82b703fe100c015808508c206841a08183130e125419d80b504d205ac2958634817b02840ae80b983fe029603d81fa814307fc04bc07b0065021615b8403010a068c0d281f107222b6a049c9df01fa235a042c1a302a901ee0d1800280f315345a8406d81b211ea033c341012101260e2804880c7087c0d5820b03ed013e1e18090809715a443e4049827e07d40fb8049042629d427884b2809310e4218843d03ee000c149403183ee0714016c1fd03ee00b421085f2805b016c001402787da2e8a012c35d0531007e0fa81fd0a4e029a001c031005a0094013801f00060694145807b02ad00c600f80250006009c0d28611051500b61038024804f00940ff801f004700cc0ae401f8062008c0248027003e02e447c401f809e00b40258499009200c40118027004a02e4101801f11f6207440f8903121a06ec0cc841f0b1a0c3c2c383f9121e0fa407f404f8096012401880230006009403180b9012e06bc47d85ed1211012e01880230092009c05c84da809308140124031804a00c444e8201118e000c4698027117e114c0b882890046128c462804b0092235c165846d0412236c5fa84a9091e16342c985870b7e17c42a7818709b2019c28286d88093008c01388bf118a012c01680250062227410082eb11b611bc0cf858d0b0e06bc46783f901922372018c00311a6009c45f8453005a008c25180250062024416588d708aa06bc46288cf0092261446d82030066060a024c23f047a08c446e88a504922332018c0250046012400188d3004e22fc229802d0946))) (q (q (ReplayFast.packedGroup 6 0xca001c21f0022000c25f80110006002407b8165153a03e40c483ab004d00260018cab0021000e014807700061b3c3be80090ef231ec036867c8013000c03b878100521b3c3be80c9000213fc28f804105a21dea001c147002209cc02a83c100060024064814f066e0624016841301ca14d427d821f036e06d4097800a805b062401983f50022120c0a780c907820ecc2008415005a13a429285e9052203fc18f81e301360e741ef82fb086e11cc0c9402d8192023c5f780d9005901061fa801109060ecc19f82f916ca00b414880d908f617a2004c2730312010410f8483036a016c004404180aa051c19b8c7b00da0e9a001c05504e6000a004c0770fe60104000400380220f040018c8517be100464b8407043e01840a7800880c3087c0c4801d038600cc2e781f704f6020c03f852701da0fac1a980f280ab00a403a8483028a000402d8041971230742e18b04805300a4020837b066e01dc27f80110052010408e8571101a2cc2020c029008201541e783f700ee1e041fd800080ab01dc27f404f80ce259a020c01106b2046c0b2804f00ce0102027c417002100a608d8165009e00a44b3404f823605944b38055070e004403b8041067e013a02ac065076e046c0b2801100ee1de44b3833f0ef614340574053878a0a62027c0370fe5010603b877b059e00de61a8000804f00441dc825b043e009a016c31f07aa0c8a013cca308ce00b42b140158386027a004c0150012027c13f40118022010452685fd0b7617ec53883a500d6001402a83f500ee000427f802700c214fc08a8275006e01bc11984e90a6a04cc029837f015e0dd4181804f0112121c297406f949a17ec53885f718f20364027816b1921009e03b804109fe004401380d90192053c020806b000a0154008853f01d614d40ed84e904a20a44192816b04ea300c09c80690885010603b87ff00d6001402a801107ea0d341d48001029614fc01b83770a0e1abc52c8041147602a417984e90a6a032409987f1008a0fec3fb406b808e00441fa8077149a17ec5388b3b0ec21f1c30180008023004402ac07702d21be4367800116ba1bea008c07700aa00443fd4061846e2d743414055844a00042fa85fb0ade0fc457a80d90501009e52685fb0ade0fc40a9808d004d01464a780bf10f500860fb831d03e9000e077811102790006002800100060874010811b02da087c017c53f12b1000e001872d005e014400085d701020fc401080650ae9014601080e10c0e037c2ee80d90002175c040814507e2016c0848267025100be03980010bae1cb401080810c0217e42ec8a9709fe17bc0b0809102a9000601783590002105c010811b02c900060178005000200a62d5809d0b59000602885610c3200bc033816100420edc0008073080a046c2ee84c70052181c1d0898302410146039802f00ce0cac0b0402f890601cc283800100aa008408d886503360584137826d0e5a1774001833f010e0dec30383b9023a155c30980c718a208540c485ad0b56012430f8681018a110402840038042046c0b2896680030004303805b000601cc0108507005e1cb413785ad0bba131c0718719087e0584043829109722d92017c0030042043c0ac400180b6000c02a80210002021c1dc805b00ca00d40568afb04fa028c25c8bc50c850006000872d00e6008410e862d01010006039850700420edc1dc8357080a01ac08d83f7005e1e9457d80d909d213f42ee8029165a145408581070c3615bc2e0806500c2025459883d302920002017c29100e6008408d8065005e0584091832b0b9900be033802e80bf0624024402180e6056c037872d0042011a01bc47d090609dc10f817703790086042802108fa120c2d581770005008601b8507010a04540ad85d707821d3c13a8055000a0dc42d681890c0e016c098806902ee09641d4802109d201e40b0403782ba0014042815b0bae0f0402f8c91006e03645b0860700b603bc13a8055080e05dc0c4801d184e070c0ab415d80de056c023872c80df0204042815d02b6175c037817700d201541e08163043a120c0b089cf04d617740028021026203dc6438607198e021a010c5ab011e008422b8bc3044e03b400e415d810a056c2eb800302c608740b0832f139e09ac0ac415b880a1c1a0acc5ad0bb9055e019808682ab1034043415185660ecc1534145800616b2013c5f7004e13a414880fc80030c2c184844b051200020a1c093015a0dba09fc35b066901061ff8040826f053c1cc413584ee14e2099c0050451009e1d28026807703241114019829e00ea009c019002504ae0028490825300142a24119800a18a208bc4e10c8d040e00283d681ff00142f240fd800a16ba079c005052503b62658a6681d7001409a40e5819214c206bc0050a81032e00284b68193001425c40c3858a0d2205ec2c5055102e616282ac81230cf404840b785ba024205ac2df012102b614d8090814f0b8404840a585aa0242051c485012102861718090813b0b94048409785b60242049c3bb0121022615c8090810f1f4403b8730810b1bac03b86be810314643b5407b8dea01dc36240758bbe1bea039c3c70fb101ae34a80770c99015610b8696808b0af423a403586860242011c005057601ea00fc0450046007c0b68826803f05e45868aa908ce008c01a824d03420014035801f197a) (ReplayFast.packedGroup 6 0xa8c3cb8013088601a430e8165104d004e0098b9f0015005601c8a75002a084a014c45f08b2063a003c007016a02dc00f821f0371009e0fb82af03e9009633f825904ad001e10f8007003e0eac1af4007803e087c1d58025003e087c1d5845f04b602f4003803f0086319c6558307023e095a012c1fd03ee00fc537401f8312002c00f40038006194a011c0030e7d006e00187428033000c39e401780061b02008c0030e89003e001870a8017001410f800a80130014004400b8016032402e800f01ae14d4468853f0022061401d845900e1004600580c901ae148c00b8070801f000c30a800b0192001402e85ff001e099c2e3826b05d20454008840305f22dfc15f831f0132110c2318355026e0354151839f0421004600187450016032402e873f00220bec214831f015a0a440a84011899a063c22b844104ba0992007c0c90016003c18f82f905f6004400bcb4100a500460648070801f003c064800b00e1003e06480050bfe002c00781a9036600cc029820f0481003e001847d08c618fc14884e90c2a002c064805d001e045c23880e517860ebc5fd80a70142029421485010a2615ec26f861b074629c401387b1043a1d041d4836301d20e741d8400f878a284a005c003002e185400c8011001e0324002805d003603942908a01004a09c42418be30136078c011802906d2002a014c50108ae28ca005c1db09f204ac02284cb0166192c066800a80470394290851b07c2006400880c3004600b41dc8419043a2da2012c0030036003c00b86151402039429083e100320044064800500ba024401180ad09f20da40958be30146022401e809b03c6192c0bb80fb08ee165200dc005043e006400b80c9003600141d5853f067e1e944178429099a00a422b80248053006400b80c9000a14fc01a833f00360eac3d28429105e13345e180248037003c00c8017019207f400285ff01320c4400d8bfb0a4a2dbc1f582770661006e0018bfb0a4a185402e824b16de0fac2e480cf06621e5429640178006006400d81a703560324008800503ce005c19282f907ce0f64408818b08ca1854007802b0b8e00a4020803480570174034801d185e03c4417850105b2137c09640298006012c30a401b802200140f380170206006c01a853e8037004400281e703c2005c08180c9064a0be4061841300a1005e0018005031600440f3801908ca078430a84e9001e0324148801b005602e41b283b3002e0cfc24180470052171c289862115060b4c1668065056601ea014c0c90052104c0d64047800600140f0861500ba06ac0d384d31416127c24985c6802f000c00281e703c2005c0d38047009705bc2e3895c808f05ac09a401798de005a015c035012e02d400b816b00532dc409d81110055006e00c846506d609c401a801a8033000c06b851b001e00140148035067e1854016821d043e011c4f289c50472263200bc16f00a10046001800f0192001401980170022006429a8bef0542063405c80fd03da185429f804781ae146c19f8483005a087413589df035208d2016c0030e8a0b4439f401980661194008801701920174214882f0576039400c833f08262f0c2668047049e0b0a00cc03308ca006c008c003006600441dc83bd0c2a171c00c81a902de257200cc0030022006430a801700060ef42e383b9006605bc4ae81a707720ef41b2816f0a7e012a00cc011077200a2008c0c9000a004457d8319005900461a780170066001402e846509ea004402380990632093c1b780f500d2044c00c804d17862fec239404d80660044002805d008e0264127831906de03d40348c6c8033044c064805d01ca00641ed800b024a192c23b8056808f0324002802c8023000c01980c9002e18542e3801106de0c640fc81a1034a01062418a0a80230324008833101f603341a78549000618542e3801700660174127803308ca13a42418041080215e4292800b14650106001816f129e049c10e86c0802f000c01980c9006a005c04980ad15f6119427a853f00320cb4051803d0c2a093c0bb81a70532279c2e3804c807b0224051803c804f0334080401b803614fc072401b8a42140200bc0350a7e00cc06480e50f3614d2007c0c9008e003c00d8143004e011c00b81bf001e0244271802381ca0f6c06481db01d60014280882f08ae2ee43ab82f103c6192a00bc0230a7d003e02380230a7e03240028aa3001e001c027845717721194196801703c60102027c0e505fa0602023c023005101060dc808b018900a6064807c8047000c064805d080200d419f80290232035c00d8535045a319c20884130906001c30a802301fa02e431984590081008e0018615045a034c0078523037e006c0028023084e1334073814115a6159c2e381ed08b60162011c0030c2a001402e80230016142c1d18479008207b40124041952228c2014c0350802032402e8029077213e400d8aa30f4a0354069830d09ce149400580aa805b087c0fc40299526100401482fb0a46036a014c017067e0324002882f04ba133412984010192001418881e30aa6192c29286491545009e5498016802326a447081fa800700440018405008d000e00280270022000c0868165043e05dc28e40278006087c0c4802702ee2fca013c273043e000c014801100ee059436786f3009e1bd4060818900b606d2004c1e303da)) (q (ReplayFast.packedGroup 4 0x51412b40078192004c005800901fe001400681fb0406001a005c0c9002601c40a7800b000a0054238801d00be10da00ec0c9029e004c299828d0075005600980c900a5004e0098021003a00d400f800080270084002800b0312004c004814f0636030c0188015014616aa010c005001606240098009029e0c6c19f8031002a14fc010401f843a004428f802c803b007400980090636001400581890062053c00a801f0049007600e833f006a008c0588010803b002c002801d0b5500960098009000a002c0c481b704f205bc017401d8026002418d800500160624018814f003a005400fc0a300260c6c1888005003e018c02280c2803b002c009831b000a00240c48031181e053c04d8099067e00d42be81b3050a00941e0811500d200741aa83b508e610da012c075016201ea010c4cb02d608ea00fc0050b5a002a00ac00b00260c6c21b807c8027001406482610015003600f81ee800f087c0038029003e0034013820b002600e457480b9155a063c0bb831d02ca02ea009c01f004e082c0038240801b001c00f800d0026008410582408027007c0068007002a004c029401583ea2a14109401383d6082c2ed400d801a007c00980c903f9004e0038029003e012400a831d031e06cc009836506ce0092009c1b301320b0401c834f0882) (q (ReplayFast.packedGroup 2 0x4c0af8385070604140a680a90c5e008c1e084010006147c1fe8c1d0a6e170c318800900ce0d6c09f8c7305e60f9417f8301000e197414780cb09dd00262888c7d00b60022009c0010b0618e45d8400d806e003a005c00b000b003410e800501b900360b58005043e0a0a003c00701a1002e00380188013) (ReplayFast.packedGroup 1 0x50022002c000851f0006006c1f7800f09fe2b52001c00b0002003400b84ff001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18280 : (runProg 6 (evenMask 217) (s18280,get4 s18280 0) p18280).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2172 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4647 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 15] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 54] [40] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h30 h40 h56 h60 h64 h72 h78 h84 h87 h91 h94 h95 h110 h120 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u83 := (R u91 (R u87 (R u84 Z967 84) 87) 91)
  have u20 := (R u84 Z989 84)
  have u23 := (R u87 Z1148 87)
  have u27 := (R u91 Z1360 91)
  have u31 := (R u95 Z1572 95)
  have u96 := (R u95 (R u91 (R u87 Z1603 87) 91) 95)
  have u93 := (R u95 (R u91 (R u87 Z1609 87) 91) 95)
  have u79 := (R u95 (R u91 (R u87 Z1615 87) 91) 95)
  have u127 := (R u95 (R u91 (R u87 Z1616 87) 91) 95)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s18280 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5795 u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u87 Z1177 87),(R (R (R Z7704 u30 30) u64 64) u94 94),(R u87 Z1177 87),(R u87 Z1177 87)⟩,(R u109 (R u107 Z2409 107) 109),Z3762⟩,⟨⟨(R u65 Z226 65),Z6786,(R u65 Z226 65),(R u65 Z226 65)⟩,(R (R (R (R Z1648 u16 16) u30 30) u31 31) u64 64),(R u60 (R u56 Z2639 56) 60),Z4335⟩,⟨⟨(R Z510 u78 78),(R Z7112 u40 40),(R Z510 u78 78),(R Z510 u78 78)⟩,(R u109 Z1931 109),(R Z2996 u124 124),(R Z5028 u127 127)⟩,⟨⟨(R Z904 u20 20),(R (R Z7391 u16 16) u64 64),(R Z904 u20 20),(R Z904 u20 20)⟩,(R u43 Z2222 43),Z3465,(R (R (R Z5276 u79 79) u96 96) u127 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z6174,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1273,(R (R Z7779 u30 30) u94 94),Z1273,Z1273⟩,(R u49 Z2495 49),Z3862⟩,⟨⟨(R Z296 u72 72),(R Z6900 u64 64),(R Z296 u72 72),(R Z296 u72 72)⟩,Z1771,(R u113 Z2725 113),(R Z4554 u96 96)⟩,⟨⟨(R Z586 u16 16),(R (R Z7218 u30 30) u94 94),(R Z586 u16 16),(R Z586 u16 16)⟩,(R Z1991 u110 110),(R u126 (R u109 Z3137 109) 126),(R Z5096 u78 78)⟩,⟨⟨(R u84 Z1026 84),(R Z7474 u40 40),(R u84 Z1026 84),(R u84 Z1026 84)⟩,(R u107 Z2239 107),Z3555,(R Z5467 u96 96)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z6470 u40 40),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1323,(R Z7834 u40 40),Z1323,Z1323⟩,(R u113 Z2519 113),(R (R Z4122 u78 78) u79 79)⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),Z6939,(R (R (R u8 Z375 8) u16 16) u40 40),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,(R u107 Z1830 107),(R u56 Z2790 56),(R (R Z4911 u78 78) u96 96)⟩,⟨⟨Z616,Z7284,Z616,Z616⟩,Z2080,Z3317,(R (R Z5151 u78 78) u96 96)⟩,⟨⟨(R Z1068 u23 23),(R (R (R Z7604 u30 30) u64 64) u94 94),(R Z1068 u23 23),(R Z1068 u23 23)⟩,(R u107 Z2275 107),Z3641,(R Z5610 u96 96)⟩⟩,⟨⟨⟨(R u8 Z152 8),(R (R Z6672 u40 40) u64 64),(R u8 Z152 8),(R u8 Z152 8)⟩,(R u95 (R u91 Z1398 91) 95),(R u113 Z2555 113),(R Z4172 u78 78)⟩,⟨⟨Z472,(R Z7016 u40 40),Z472,Z472⟩,Z1877,(R u113 Z2924 113),(R Z4965 u127 127)⟩,⟨⟨(R (R Z748 u16 16) u31 31),(R (R Z7356 u16 16) u40 40),(R (R Z748 u16 16) u31 31),(R (R Z748 u16 16) u31 31)⟩,Z2178,Z3432,(R (R Z5237 u79 79) u96 96)⟩,⟨⟨Z1122,(R (R Z7656 u30 30) u94 94),Z1122,Z1122⟩,(R u109 Z2323 109),Z3688,(R (R Z5742 u93 93) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5831 u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u87 Z1184 87),(R (R (R Z7735 u30 30) u40 40) u94 94),(R u87 Z1184 87),(R u87 Z1184 87)⟩,(R (R Z2457 u16 16) u40 40),Z3771⟩,⟨⟨(R u65 Z237 65),(R (R Z6830 u30 30) u94 94),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u49 (R u1 Z1688 1) 49),(R (R Z2675 u120 120) u124 124),(R Z4428 u93 93)⟩,⟨⟨(R u43 Z519 43),(R (R Z7140 u30 30) u94 94),(R u43 Z519 43),(R u43 Z519 43)⟩,(R Z1965 u40 40),(R u107 (R u91 Z3041 91) 107),(R (R (R Z5062 u78 78) u79 79) u93 93)⟩,⟨⟨(R u84 Z920 84),(R (R (R Z7402 u30 30) u83 83) u94 94),(R u84 Z920 84),(R u84 Z920 84)⟩,(R u107 Z2226 107),Z3493,(R Z5433 u96 96)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z6270 u16 16) u40 40),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u91 Z1284 91),(R (R (R Z7785 u30 30) u40 40) u94 94),(R u91 Z1284 91),(R u91 Z1284 91)⟩,(R u113 Z2507 113),Z3868⟩,⟨⟨Z300,(R Z6916 u64 64),Z300,Z300⟩,Z1778,(R u56 Z2738 56),(R Z4560 u96 96)⟩,⟨⟨(R Z591 u16 16),Z7234,(R Z591 u16 16),(R Z591 u16 16)⟩,(R Z2017 u40 40),(R u126 Z3189 126),(R (R Z5117 u78 78) u96 96)⟩,⟨⟨(R u84 Z1030 84),(R (R Z7525 u40 40) u83 83),(R u84 Z1030 84),(R u84 Z1030 84)⟩,(R u60 (R u43 Z2245 43) 60),Z3591,(R Z5480 u127 127)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z6534 u30 30) u94 94),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1343,(R Z7850 u64 64),Z1343,Z1343⟩,(R u49 Z2526 49),(R Z4138 u78 78)⟩,⟨⟨Z406,(R (R Z6973 u30 30) u94 94),Z406,Z406⟩,Z1852,(R u87 Z2829 87),(R Z4922 u79 79)⟩,⟨⟨(R u45 Z627 45),(R (R (R Z7323 u16 16) u30 30) u94 94),(R u45 Z627 45),(R u45 Z627 45)⟩,(R (R Z2100 u72 72) u120 120),Z3327,(R Z5160 u78 78)⟩,⟨⟨Z1095,Z7639,Z1095,Z1095⟩,(R u45 Z2301 45),Z3656,(R Z5624 u127 127)⟩⟩,⟨⟨⟨(R u84 Z175 84),(R Z6698 u64 64),(R u84 Z175 84),(R u84 Z175 84)⟩,Z1425,Z2575,(R (R Z4210 u79 79) u93 93)⟩,⟨⟨Z478,(R Z7025 u40 40),Z478,Z478⟩,Z1885,Z2946,(R Z4990 u127 127)⟩,⟨⟨(R (R (R Z826 u78 78) u79 79) u96 96),(R (R (R Z7365 u16 16) u30 30) u94 94),(R (R (R Z826 u78 78) u79 79) u96 96),(R (R (R Z826 u78 78) u79 79) u96 96)⟩,Z2197,Z3437,(R (R Z5246 u79 79) u127 127)⟩,⟨⟨Z1128,(R Z7667 u40 40),Z1128,Z1128⟩,(R u109 Z2327 109),Z3712,(R Z5756 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z6039 u16 16),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u95 (R u87 Z1194 87) 95),(R (R (R Z7740 u30 30) u64 64) u94 94),(R u95 (R u87 Z1194 87) 95),(R u95 (R u87 Z1194 87) 95)⟩,Z2478,Z3826⟩,⟨⟨(R u8 Z258 8),(R (R Z6851 u30 30) u94 94),(R u8 Z258 8),(R u8 Z258 8)⟩,Z1731,(R u49 Z2700 49),(R Z4432 u96 96)⟩,⟨⟨(R u107 Z542 107),(R (R (R Z7144 u30 30) u64 64) u94 94),(R u107 Z542 107),(R u107 Z542 107)⟩,Z1973,(R (R u60 Z3073 60) u64 64),(R (R Z5068 u78 78) u79 79)⟩,⟨⟨(R u84 Z924 84),(R (R Z7444 u30 30) u94 94),(R u84 Z924 84),(R u84 Z924 84)⟩,(R u107 Z2230 107),Z3503,(R Z5455 u93 93)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z6292 u16 16) u64 64),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1309,(R (R Z7789 u30 30) u94 94),Z1309,Z1309⟩,(R u113 Z2511 113),Z3882⟩,⟨⟨(R Z326 u23 23),(R Z6921 u16 16),(R Z326 u23 23),(R Z326 u23 23)⟩,Z1784,(R u126 Z2769 126),(R Z4572 u96 96)⟩,⟨⟨Z602,(R (R (R Z7259 u30 30) u40 40) u94 94),Z602,Z602⟩,Z2022,(R u126 (R (R Z3208 u94 94) u110 110) 126),(R (R Z5140 u78 78) u93 93)⟩,⟨⟨(R u84 Z1034 84),(R (R Z7569 u30 30) u94 94),(R u84 Z1034 84),(R u84 Z1034 84)⟩,(R u43 Z2249 43),Z3615,(R Z5493 u127 127)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z6586 u30 30) u94 94),(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1354 u94 94),(R u49 Z2531 49),(R (R Z4148 u78 78) u93 93)⟩,⟨⟨(R u65 Z440 65),(R Z7000 u64 64),(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1862 u40 40),(R u56 Z2844 56),(R Z4928 u79 79)⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (R Z7337 u16 16) u40 40),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,(R u109 (R u107 Z2139 107) 109),Z3385,(R (R Z5177 u78 78) u127 127)⟩,⟨⟨Z1101,Z7647,Z1101,Z1101⟩,(R u45 Z2309 45),Z3674,(R (R Z5709 u93 93) u96 96)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z6730 u64 64),(R u84 Z183 84),(R u84 Z183 84)⟩,(R (R Z1434 u20 20) u27 27),(R u113 Z2602 113),(R (R Z4252 u79 79) u127 127)⟩,⟨⟨Z489,(R Z7036 u64 64),Z489,Z489⟩,Z1889,(R u60 Z2961 60),(R Z5012 u96 96)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z7378 u16 16),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R Z2204 u110 110),Z3454,(R (R Z5261 u79 79) u93 93)⟩,⟨⟨Z1137,(R Z7676 u40 40),Z1137,Z1137⟩,(R u45 Z2333 45),Z3719,(R Z5763 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6089,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u56 Z1216 56),(R Z7762 u64 64),(R u56 Z1216 56),(R u56 Z1216 56)⟩,(R Z2484 u110 110),Z3858⟩,⟨⟨Z283,(R (R (R Z6855 u30 30) u64 64) u94 94),Z283,Z283⟩,Z1756,(R u113 Z2714 113),(R (R Z4516 u93 93) u96 96)⟩,⟨⟨(R u107 (R u91 Z558 91) 107),(R Z7171 u64 64),(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,Z1982,(R (R u60 Z3078 60) u64 64),(R (R Z5092 u78 78) u96 96)⟩,⟨⟨(R (R (R Z958 u20 20) u23 23) u27 27),(R (R Z7457 u30 30) u94 94),(R (R (R Z958 u20 20) u23 23) u27 27),(R (R (R Z958 u20 20) u23 23) u27 27)⟩,(R u107 Z2235 107),Z3521,(R (R Z5463 u93 93) u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z6414 u30 30) u94 94),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1316,(R (R (R Z7795 u30 30) u64 64) u94 94),Z1316,Z1316⟩,(R u113 Z2515 113),Z3886⟩,⟨⟨(R u8 Z354 8),(R Z6927 u16 16),(R u8 Z354 8),(R u8 Z354 8)⟩,(R u107 Z1818 107),(R u126 Z2780 126),(R Z4647 u127 127)⟩,⟨⟨Z612,(R (R (R Z7264 u30 30) u64 64) u94 94),Z612,Z612⟩,Z2047,(R (R Z3235 u31 31) u64 64),(R (R (R Z5147 u78 78) u93 93) u127 127)⟩,⟨⟨(R u84 (R Z1038 u83 83) 84),(R (R (R Z7599 u30 30) u40 40) u94 94),(R u84 (R Z1038 u83 83) 84),(R u84 (R Z1038 u83 83) 84)⟩,(R u107 Z2269 107),Z3619,(R Z5600 u93 93)⟩⟩,⟨⟨⟨(R Z139 u83 83),(R (R (R Z6600 u30 30) u64 64) u94 94),(R Z139 u83 83),(R Z139 u83 83)⟩,(R Z1359 u94 94),(R u113 Z2551 113),(R Z4160 u78 78)⟩,⟨⟨Z459,(R (R Z7005 u30 30) u94 94),Z459,Z459⟩,Z1870,(R (R u56 (R Z2865 u40 40) 56) u64 64),(R Z4956 u96 96)⟩,⟨⟨(R Z696 u30 30),(R (R Z7342 u16 16) u64 64),(R Z696 u30 30),(R Z696 u30 30)⟩,Z2172,Z3395,(R (R Z5212 u79 79) u96 96)⟩,⟨⟨Z1108,(R Z7651 u64 64),Z1108,Z1108⟩,(R u109 Z2319 109),Z3680,(R (R (R Z5716 u93 93) u96 96) u127 127)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z6767 u16 16),(R u1 Z200 1),(R u1 Z200 1)⟩,(R u84 Z1453 84),(R u113 Z2613 113),(R Z4330 u96 96)⟩,⟨⟨Z505,(R (R Z7073 u30 30) u94 94),Z505,Z505⟩,(R u109 Z1918 109),(R u126 Z2989 126),(R Z5016 u96 96)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z7386 u16 16) u40 40),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u43 Z2214 43),Z3460,(R (R Z5269 u79 79) u96 96)⟩,⟨⟨(R Z1145 u94 94),(R Z7687 u64 64),(R Z1145 u94 94),(R Z1145 u94 94)⟩,(R u45 (R u43 Z2383 43) 45),Z3758,(R (R Z5773 u96 96) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5806 u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u87 Z1178 87),Z7723,(R u87 Z1178 87),(R u87 Z1178 87)⟩,(R u109 (R u107 Z2419 107) 109),Z3763⟩,⟨⟨(R u65 Z227 65),(R (R (R Z6797 u30 30) u83 83) u94 94),(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R (R (R Z1649 u16 16) u30 30) u31 31) u64 64),(R u60 (R u56 Z2645 56) 60),(R Z4366 u127 127)⟩,⟨⟨(R Z511 u78 78),(R (R Z7128 u30 30) u94 94),(R Z511 u78 78),(R Z511 u78 78)⟩,Z1939,Z2999,(R Z5035 u127 127)⟩,⟨⟨(R Z905 u20 20),(R Z7392 u16 16),(R Z905 u20 20),(R Z905 u20 20)⟩,(R u43 Z2223 43),Z3467,(R (R Z5291 u79 79) u127 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z6198 u30 30) u94 94),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1276 u27 27),(R (R (R Z7782 u30 30) u40 40) u94 94),(R Z1276 u27 27),(R Z1276 u27 27)⟩,(R u49 Z2496 49),Z3863⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R Z6901 u16 16),(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,Z1772,(R u113 Z2726 113),(R Z4555 u96 96)⟩,⟨⟨(R Z587 u16 16),(R (R Z7229 u30 30) u94 94),(R Z587 u16 16),(R Z587 u16 16)⟩,(R Z1993 u110 110),(R u126 (R u109 Z3139 109) 126),(R Z5097 u78 78)⟩,⟨⟨(R u84 Z1027 84),(R (R (R Z7492 u30 30) u83 83) u94 94),(R u84 Z1027 84),(R u84 Z1027 84)⟩,(R u107 Z2241 107),Z3560,(R Z5468 u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6474,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1327,(R Z7837 u40 40),Z1327,Z1327⟩,(R u113 Z2521 113),(R (R Z4124 u78 78) u79 79)⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u40 40),(R Z6945 u64 64),(R (R (R u8 Z377 8) u16 16) u40 40),(R (R (R u8 Z377 8) u16 16) u40 40)⟩,Z1833,(R u56 Z2792 56),(R Z4913 u78 78)⟩,⟨⟨Z617,Z7287,Z617,Z617⟩,Z2086,Z3319,(R (R Z5152 u78 78) u96 96)⟩,⟨⟨(R u87 Z1071 87),(R Z7618 u40 40),(R u87 Z1071 87),(R u87 Z1071 87)⟩,(R u107 Z2277 107),Z3652,(R Z5611 u96 96)⟩⟩,⟨⟨⟨(R u8 Z154 8),Z6674,(R u8 Z154 8),(R u8 Z154 8)⟩,(R u95 (R u91 Z1399 91) 95),(R u113 Z2556 113),(R (R Z4186 u78 78) u127 127)⟩,⟨⟨Z475,(R Z7021 u64 64),Z475,Z475⟩,Z1879,(R u113 Z2928 113),(R Z4981 u96 96)⟩,⟨⟨(R (R Z749 u16 16) u31 31),(R Z7360 u16 16),(R (R Z749 u16 16) u31 31),(R (R Z749 u16 16) u31 31)⟩,Z2179,Z3433,(R Z5238 u79 79)⟩,⟨⟨Z1124,(R (R Z7657 u30 30) u94 94),Z1124,Z1124⟩,(R u109 Z2324 109),Z3707,(R Z5753 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5842 u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u95 (R u87 Z1188 87) 95),(R (R Z7736 u30 30) u94 94),(R u95 (R u87 Z1188 87) 95),(R u95 (R u87 Z1188 87) 95)⟩,(R (R Z2458 u16 16) u64 64),Z3773⟩,⟨⟨(R u65 Z239 65),(R (R Z6839 u30 30) u94 94),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u113 (R u65 Z1714 65) 113),Z2681,(R Z4429 u96 96)⟩,⟨⟨(R u43 Z521 43),(R (R Z7141 u30 30) u94 94),(R u43 Z521 43),(R u43 Z521 43)⟩,(R Z1967 u40 40),(R u107 (R u91 Z3045 91) 107),(R (R (R Z5063 u78 78) u79 79) u96 96)⟩,⟨⟨(R u84 Z921 84),(R (R Z7414 u30 30) u94 94),(R u84 Z921 84),(R u84 Z921 84)⟩,(R u107 Z2227 107),Z3498,Z5438⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z6272 u16 16) u40 40),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u91 Z1296 91),(R (R (R (R Z7786 u30 30) u40 40) u64 64) u94 94),(R u91 Z1296 91),(R u91 Z1296 91)⟩,(R u113 Z2508 113),Z3875⟩,⟨⟨(R u8 Z302 8),(R Z6917 u16 16),(R u8 Z302 8),(R u8 Z302 8)⟩,Z1780,(R u56 Z2750 56),(R Z4564 u96 96)⟩,⟨⟨Z592,Z7235,Z592,Z592⟩,(R Z2018 u40 40),(R u126 Z3195 126),(R (R Z5126 u78 78) u127 127)⟩,⟨⟨(R u84 Z1031 84),(R (R (R Z7534 u30 30) u83 83) u94 94),(R u84 Z1031 84),(R u84 Z1031 84)⟩,(R u43 Z2246 43),Z3595,Z5483⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z6574 u30 30) u94 94),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1347,(R u49 Z2528 49),(R Z4140 u78 78)⟩,⟨⟨(R u1 Z414 1),(R Z6976 u40 40),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1853,(R u87 Z2832 87),(R Z4924 u79 79)⟩,⟨⟨(R u45 Z628 45),(R Z7328 u16 16),(R u45 Z628 45),(R u45 Z628 45)⟩,(R (R Z2101 u72 72) u120 120),Z3339,(R (R Z5164 u78 78) u127 127)⟩,⟨⟨Z1096,Z7640,Z1096,Z1096⟩,(R u45 Z2306 45),Z3660,(R Z5631 u127 127)⟩⟩,⟨⟨⟨Z176,(R Z6715 u16 16),Z176,Z176⟩,(R u60 Z1426 60),(R u49 Z2576 49),(R (R Z4212 u79 79) u93 93)⟩,⟨⟨Z480,(R Z7030 u64 64),Z480,Z480⟩,Z1886,(R u60 Z2949 60),(R (R Z5002 u93 93) u96 96)⟩,⟨⟨(R (R (R (R Z827 u72 72) u78 78) u79 79) u96 96),(R (R (R Z7366 u16 16) u30 30) u94 94),(R (R (R (R Z827 u72 72) u78 78) u79 79) u96 96),(R (R (R (R Z827 u72 72) u78 78) u79 79) u96 96)⟩,Z2201,Z3439,(R (R (R Z5258 u79 79) u93 93) u96 96)⟩,⟨⟨Z1131,(R Z7673 u40 40),Z1131,Z1131⟩,(R (R u109 Z2328 109) u110 110),Z3713,(R (R Z5760 u96 96) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z6066 u30 30) u94 94),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u87 (R Z1197 u83 83) 87),(R Z7755 u40 40),(R u87 (R Z1197 u83 83) 87),(R u87 (R Z1197 u83 83) 87)⟩,Z2481,Z3828⟩,⟨⟨(R u8 Z261 8),(R (R Z6852 u30 30) u94 94),(R u8 Z261 8),(R u8 Z261 8)⟩,Z1742,(R u113 Z2708 113),(R Z4466 u127 127)⟩,⟨⟨(R u107 Z547 107),(R Z7158 u40 40),(R u107 Z547 107),(R u107 Z547 107)⟩,Z1975,(R (R u60 Z3074 60) u64 64),(R (R (R Z5072 u78 78) u79 79) u127 127)⟩,⟨⟨Z927,(R (R Z7454 u30 30) u94 94),Z927,Z927⟩,(R u107 Z2232 107),Z3505,(R Z5456 u93 93)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z6314 u30 30) u94 94),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1310,(R (R (R Z7790 u30 30) u64 64) u94 94),Z1310,Z1310⟩,(R u113 Z2512 113),Z3883⟩,⟨⟨(R u87 Z342 87),(R Z6922 u16 16),(R u87 Z342 87),(R u87 Z342 87)⟩,(R u43 Z1789 43),Z2770,(R (R Z4586 u96 96) u127 127)⟩,⟨⟨Z603,(R (R Z7260 u30 30) u94 94),Z603,Z603⟩,Z2043,(R u126 (R (R Z3209 u94 94) u110 110) 126),(R (R Z5141 u78 78) u93 93)⟩,⟨⟨(R u84 Z1035 84),(R (R Z7579 u30 30) u94 94),(R u84 Z1035 84),(R u84 Z1035 84)⟩,(R u60 (R u43 Z2250 43) 60),Z3616,(R Z5498 u127 127)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z6590 u30 30) u94 94),(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1355 u94 94),(R u49 Z2532 49),(R (R Z4150 u78 78) u96 96)⟩,⟨⟨(R u65 Z446 65),(R (R Z7002 u30 30) u94 94),(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1863 u40 40),(R u56 Z2847 56),(R Z4929 u79 79)⟩,⟨⟨(R Z693 u16 16),(R Z7338 u16 16),(R Z693 u16 16),(R Z693 u16 16)⟩,(R u109 (R u107 Z2140 107) 109),Z3392,(R (R Z5182 u78 78) u127 127)⟩,⟨⟨Z1102,Z7648,Z1102,Z1102⟩,(R u45 Z2310 45),Z3675,(R (R Z5710 u93 93) u96 96)⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z6732 u16 16),(R u84 Z187 84),(R u84 Z187 84)⟩,(R u91 (R u84 Z1441 84) 91),(R u113 Z2603 113),(R Z4326 u93 93)⟩,⟨⟨Z499,(R Z7056 u16 16),Z499,Z499⟩,Z1890,(R u60 Z2962 60),(R Z5013 u96 96)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z7381 u16 16),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R Z2206 u110 110),Z3455,(R (R Z5262 u79 79) u93 93)⟩,⟨⟨Z1140,(R Z7681 u64 64),Z1140,Z1140⟩,(R u45 Z2334 45),Z3735,(R (R Z5767 u96 96) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z6098 u64 64),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u56 (R u8 Z1217 8) 56),Z7763,(R u56 (R u8 Z1217 8) 56),(R u56 (R u8 Z1217 8) 56)⟩,(R Z2485 u110 110),Z3859⟩,⟨⟨Z292,(R Z6885 u16 16),Z292,Z292⟩,Z1768,(R u113 Z2718 113),(R Z4528 u93 93)⟩,⟨⟨Z565,(R (R (R Z7179 u16 16) u30 30) u94 94),Z565,Z565⟩,Z1985,Z3105,(R Z5093 u78 78)⟩,⟨⟨(R (R Z959 u20 20) u23 23),(R (R Z7458 u30 30) u94 94),(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,(R u107 Z2236 107),Z3524,(R Z5464 u96 96)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z6416 u30 30) u94 94),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1317,(R (R (R Z7796 u30 30) u64 64) u94 94),Z1317,Z1317⟩,(R u113 Z2516 113),(R Z4050 u78 78)⟩,⟨⟨(R u8 Z356 8),(R Z6929 u16 16),(R u8 Z356 8),(R u8 Z356 8)⟩,(R u107 Z1819 107),(R Z2783 u120 120),(R Z4672 u127 127)⟩,⟨⟨Z613,(R Z7278 u40 40),Z613,Z613⟩,Z2048,(R (R Z3236 u31 31) u64 64),(R (R Z5148 u78 78) u96 96)⟩,⟨⟨(R u84 (R Z1039 u83 83) 84),(R (R Z7600 u30 30) u94 94),(R u84 (R Z1039 u83 83) 84),(R u84 (R Z1039 u83 83) 84)⟩,(R u107 Z2270 107),Z3620,(R Z5601 u93 93)⟩⟩,⟨⟨⟨Z141,(R Z6630 u40 40),Z141,Z141⟩,(R u91 Z1389 91),(R u113 Z2552 113),(R Z4166 u78 78)⟩,⟨⟨Z465,(R (R Z7006 u30 30) u94 94),Z465,Z465⟩,Z1874,(R (R u56 (R Z2866 u40 40) 56) u64 64),Z4957⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R (R (R Z7344 u16 16) u30 30) u94 94),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,Z2175,Z3399,(R Z5213 u79 79)⟩,⟨⟨Z1111,(R (R Z7653 u30 30) u94 94),Z1111,Z1111⟩,(R u109 Z2320 109),Z3682,(R Z5726 u93 93)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R (R Z6770 u16 16) u30 30) u94 94),(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R Z1489 u30 30) u31 31),(R Z2626 u83 83),(R Z4331 u96 96)⟩,⟨⟨(R Z506 u78 78),(R (R (R Z7086 u30 30) u83 83) u94 94),(R Z506 u78 78),(R Z506 u78 78)⟩,(R u109 Z1924 109),(R u126 Z2990 126),(R (R Z5020 u96 96) u127 127)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z7387 u16 16) u40 40) u64 64),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u43 Z2216 43),Z3462,(R (R Z5270 u79 79) u96 96)⟩,⟨⟨(R Z1146 u94 94),(R (R Z7688 u30 30) u94 94),(R Z1146 u94 94),(R Z1146 u94 94)⟩,(R u45 (R u43 Z2393 43) 45),Z3759,(R Z5774 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z5822 u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u95 (R u87 Z1182 87) 95),Z7724,(R u95 (R u87 Z1182 87) 95),(R u95 (R u87 Z1182 87) 95)⟩,Z2435,Z3765⟩,⟨⟨(R u65 Z231 65),(R (R Z6809 u30 30) u94 94),(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R (R Z1650 u16 16) u31 31) u64 64),(R u84 Z2664 84),(R Z4368 u127 127)⟩,⟨⟨Z512,(R (R Z7138 u30 30) u94 94),Z512,Z512⟩,Z1943,(R u60 (R u43 Z3002 43) 60),(R Z5041 u127 127)⟩,⟨⟨(R Z906 u20 20),(R (R Z7394 u16 16) u64 64),(R Z906 u20 20),(R Z906 u20 20)⟩,(R u43 Z2224 43),Z3488,(R (R Z5302 u79 79) u127 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z6258 u16 16) u30 30) u94 94),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1278 u27 27),(R (R (R Z7783 u30 30) u40 40) u94 94),(R Z1278 u27 27),(R Z1278 u27 27)⟩,(R u49 Z2505 49),Z3864⟩,⟨⟨(R Z298 u78 78),(R (R Z6908 u30 30) u94 94),(R Z298 u78 78),(R Z298 u78 78)⟩,Z1774,Z2731,(R Z4556 u96 96)⟩,⟨⟨(R Z588 u16 16),(R Z7232 u40 40),(R Z588 u16 16),(R Z588 u16 16)⟩,(R Z1994 u110 110),(R u126 Z3185 126),(R (R Z5101 u78 78) u127 127)⟩,⟨⟨(R u84 Z1028 84),(R Z7502 u83 83),(R u84 Z1028 84),(R u84 Z1028 84)⟩,(R u43 Z2243 43),Z3581,(R (R Z5472 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6478,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1341,(R Z7845 u64 64),Z1341,Z1341⟩,Z2522,(R Z4129 u78 78)⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u40 40),(R (R (R Z6950 u30 30) u83 83) u94 94),(R (R (R u8 Z378 8) u16 16) u40 40),(R (R (R u8 Z378 8) u16 16) u40 40)⟩,Z1837,(R u56 Z2793 56),(R Z4914 u78 78)⟩,⟨⟨Z618,(R (R (R Z7298 u16 16) u30 30) u94 94),Z618,Z618⟩,(R (R Z2098 u72 72) u120 120),Z3322,(R (R (R Z5156 u78 78) u96 96) u127 127)⟩,⟨⟨(R u87 Z1072 87),(R (R Z7634 u30 30) u94 94),(R u87 Z1072 87),(R u87 Z1072 87)⟩,(R u45 Z2299 45),Z3653,(R Z5612 u96 96)⟩⟩,⟨⟨⟨(R u8 Z159 8),Z6678,(R u8 Z159 8),(R u8 Z159 8)⟩,(R u91 (R Z1410 u83 83) 91),(R u113 Z2557 113),(R (R Z4188 u78 78) u127 127)⟩,⟨⟨Z476,(R Z7022 u40 40),Z476,Z476⟩,Z1882,(R u113 Z2937 113),Z4983⟩,⟨⟨(R (R (R (R Z824 u72 72) u78 78) u79 79) u96 96),(R (R (R Z7363 u16 16) u30 30) u94 94),(R (R (R (R Z824 u72 72) u78 78) u79 79) u96 96),(R (R (R (R Z824 u72 72) u78 78) u79 79) u96 96)⟩,Z2195,Z3434,(R Z5239 u79 79)⟩,⟨⟨Z1125,(R (R Z7658 u30 30) u94 94),Z1125,Z1125⟩,(R u109 Z2325 109),Z3708,(R Z5754 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5856 u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u95 (R u87 Z1189 87) 95),(R (R Z7737 u30 30) u94 94),(R u95 (R u87 Z1189 87) 95),(R u95 (R u87 Z1189 87) 95)⟩,(R (R (R Z2459 u16 16) u40 40) u64 64),Z3810⟩,⟨⟨Z247,(R (R Z6849 u30 30) u94 94),Z247,Z247⟩,(R u113 (R u65 Z1720 65) 113),(R u49 Z2688 49),(R Z4430 u96 96)⟩,⟨⟨(R u43 Z525 43),(R (R Z7142 u30 30) u94 94),(R u43 Z525 43),(R u43 Z525 43)⟩,Z1970,(R u60 Z3061 60),(R (R Z5064 u78 78) u79 79)⟩,⟨⟨(R u84 Z922 84),(R (R Z7425 u30 30) u94 94),(R u84 Z922 84),(R u84 Z922 84)⟩,(R u107 Z2228 107),Z3500,(R Z5442 u127 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z6274 u16 16),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1305 u93 93),(R (R Z7787 u30 30) u94 94),(R Z1305 u93 93),(R Z1305 u93 93)⟩,(R u113 Z2509 113),Z3880⟩,⟨⟨(R u8 Z305 8),(R (R Z6918 u16 16) u83 83),(R u8 Z305 8),(R u8 Z305 8)⟩,Z1781,(R Z2759 u62 62),(R Z4568 u96 96)⟩,⟨⟨Z593,(R (R Z7239 u30 30) u94 94),Z593,Z593⟩,(R Z2020 u40 40),(R u126 (R Z3205 u110 110) 126),(R (R (R Z5138 u78 78) u93 93) u96 96)⟩,⟨⟨(R u84 Z1032 84),(R (R (R Z7536 u30 30) u83 83) u94 94),(R u84 Z1032 84),(R u84 Z1032 84)⟩,(R u43 Z2247 43),Z3613,(R Z5487 u127 127)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z6578 u30 30) u40 40) u94 94),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1348,(R u49 Z2529 49),(R (R Z4145 u78 78) u93 93)⟩,⟨⟨(R u65 Z434 65),(R (R Z6983 u30 30) u94 94),(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1858 u40 40),(R (R Z2834 u120 120) u127 127),(R (R Z4926 u79 79) u93 93)⟩,⟨⟨(R u45 Z634 45),(R Z7333 u16 16),(R u45 Z634 45),(R u45 Z634 45)⟩,(R u45 (R u43 Z2103 43) 45),Z3352,(R Z5166 u78 78)⟩,⟨⟨Z1098,(R (R Z7643 u30 30) u94 94),Z1098,Z1098⟩,(R u45 Z2307 45),Z3671,(R Z5637 u127 127)⟩⟩,⟨⟨⟨(R u84 Z177 84),(R (R Z6722 u30 30) u94 94),(R u84 Z177 84),(R u84 Z177 84)⟩,(R u60 Z1429 60),(R u49 Z2579 49),(R (R Z4214 u79 79) u96 96)⟩,⟨⟨Z485,(R Z7033 u64 64),Z485,Z485⟩,Z1887,(R u60 Z2950 60),(R Z5006 u93 93)⟩,⟨⟨(R (R (R Z828 u72 72) u79 79) u96 96),(R (R (R Z7368 u16 16) u30 30) u94 94),(R (R (R Z828 u72 72) u79 79) u96 96),(R (R (R Z828 u72 72) u79 79) u96 96)⟩,(R Z2202 u110 110),Z3451,(R (R Z5259 u79 79) u93 93)⟩,⟨⟨Z1133,(R Z7674 u40 40),Z1133,Z1133⟩,(R u45 Z2330 45),Z3715,(R Z5761 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z6068 u30 30) u94 94),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1201,Z7759,Z1201,Z1201⟩,(R Z2482 u110 110),Z3829⟩,⟨⟨(R u8 Z262 8),(R (R Z6853 u30 30) u94 94),(R u8 Z262 8),(R u8 Z262 8)⟩,Z1754,(R u113 Z2712 113),(R (R Z4513 u93 93) u96 96)⟩,⟨⟨(R u107 (R u91 Z548 91) 107),(R Z7166 u64 64),(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,Z1979,(R (R u60 Z3075 60) u64 64),(R Z5089 u78 78)⟩,⟨⟨Z934,(R (R (R Z7455 u30 30) u40 40) u94 94),Z934,Z934⟩,(R u107 Z2233 107),Z3517,(R Z5457 u93 93)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z6316 u30 30) u94 94),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1311,(R (R Z7792 u30 30) u94 94),Z1311,Z1311⟩,(R u113 Z2513 113),Z3884⟩,⟨⟨(R u87 Z345 87),(R (R (R Z6923 u16 16) u30 30) u94 94),(R u87 Z345 87),(R u87 Z345 87)⟩,(R u43 Z1802 43),(R u126 Z2777 126),(R (R Z4588 u96 96) u127 127)⟩,⟨⟨Z606,(R (R Z7261 u30 30) u94 94),Z606,Z606⟩,Z2044,(R u126 (R (R Z3210 u94 94) u110 110) 126),(R (R Z5142 u78 78) u93 93)⟩,⟨⟨(R u84 (R Z1036 u83 83) 84),(R (R Z7588 u30 30) u94 94),(R u84 (R Z1036 u83 83) 84),(R u84 (R Z1036 u83 83) 84)⟩,(R u43 Z2251 43),Z3617,(R Z5502 u127 127)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z6594 u30 30) u94 94),(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1356 u94 94),(R u113 Z2549 113),(R (R Z4152 u78 78) u96 96)⟩,⟨⟨(R u65 Z449 65),(R (R (R Z7003 u30 30) u40 40) u94 94),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1866,(R u56 Z2853 56),(R (R Z4936 u79 79) u127 127)⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z7339 u16 16),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,(R u109 (R u107 Z2141 107) 109),Z3393,(R (R Z5186 u78 78) u127 127)⟩,⟨⟨Z1105,Z7649,Z1105,Z1105⟩,(R u45 Z2311 45),Z3677,(R (R Z5711 u93 93) u96 96)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z6739 u30 30) u94 94),(R Z189 u72 72),(R Z189 u72 72)⟩,(R u91 Z1442 91),(R u113 Z2604 113),(R Z4328 u93 93)⟩,⟨⟨Z500,(R (R (R Z7059 u16 16) u30 30) u94 94),Z500,Z500⟩,(R u45 Z1892 45),(R u126 Z2978 126),(R Z5014 u96 96)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z7382 u16 16) u64 64),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R u43 Z2212 43),Z3456,(R (R (R Z5267 u79 79) u93 93) u127 127)⟩,⟨⟨(R Z1142 u94 94),(R Z7684 u64 64),(R Z1142 u94 94),(R Z1142 u94 94)⟩,(R u45 Z2336 45),Z3739,(R Z5768 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z6134 u30 30) u94 94),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u56 (R u8 Z1221 8) 56),(R (R (R Z7776 u30 30) u40 40) u94 94),(R u56 (R u8 Z1221 8) 56),(R u56 (R u8 Z1221 8) 56)⟩,(R u49 Z2490 49),Z3860⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R (R Z6892 u30 30) u94 94),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,Z1769,(R u113 Z2719 113),(R (R Z4552 u93 93) u127 127)⟩,⟨⟨Z573,(R (R Z7187 u16 16) u64 64),Z573,Z573⟩,Z1988,(R u45 Z3117 45),(R Z5094 u78 78)⟩,⟨⟨(R (R Z960 u20 20) u27 27),(R (R Z7459 u30 30) u94 94),(R (R Z960 u20 20) u27 27),(R (R Z960 u20 20) u27 27)⟩,(R u107 Z2237 107),Z3533,(R Z5465 u96 96)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z6458 u30 30) u94 94),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1321,(R Z7826 u64 64),Z1321,Z1321⟩,(R u113 Z2517 113),(R Z4052 u78 78)⟩,⟨⟨(R u8 Z359 8),(R (R Z6931 u16 16) u64 64),(R u8 Z359 8),(R u8 Z359 8)⟩,(R u107 Z1827 107),Z2787,(R Z4906 u78 78)⟩,⟨⟨Z614,(R Z7281 u40 40),Z614,Z614⟩,Z2076,(R Z3237 u31 31),(R (R Z5149 u78 78) u96 96)⟩,⟨⟨(R u84 (R Z1040 u83 83) 84),(R (R Z7601 u30 30) u94 94),(R u84 (R Z1040 u83 83) 84),(R u84 (R Z1040 u83 83) 84)⟩,(R u107 Z2272 107),Z3632,(R Z5608 u96 96)⟩⟩,⟨⟨⟨(R u8 Z146 8),(R Z6650 u64 64),(R u8 Z146 8),(R u8 Z146 8)⟩,(R u91 Z1390 91),(R u113 Z2553 113),(R Z4168 u78 78)⟩,⟨⟨Z466,(R (R Z7007 u30 30) u94 94),Z466,Z466⟩,Z1875,(R u49 Z2902 49),Z4958⟩,⟨⟨(R Z746 u16 16),(R (R (R Z7353 u16 16) u30 30) u94 94),(R Z746 u16 16),(R Z746 u16 16)⟩,Z2176,Z3412,(R (R Z5221 u79 79) u127 127)⟩,⟨⟨Z1114,(R (R (R Z7654 u30 30) u40 40) u94 94),Z1114,Z1114⟩,(R u109 Z2321 109),Z3683,(R Z5732 u93 93)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z6778 u16 16) u64 64),(R u65 Z221 65),(R u65 Z221 65)⟩,(R Z1492 u31 31),Z2628,(R Z4332 u96 96)⟩,⟨⟨(R Z507 u78 78),(R (R Z7098 u30 30) u94 94),(R Z507 u78 78),(R Z507 u78 78)⟩,(R u109 Z1925 109),(R u126 Z2991 126),Z5021⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z7388 u16 16),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u43 Z2218 43),Z3463,(R (R Z5271 u79 79) u96 96)⟩,⟨⟨(R Z1147 u94 94),(R (R Z7700 u30 30) u94 94),(R Z1147 u94 94),(R Z1147 u94 94)⟩,(R u45 (R u43 Z2394 43) 45),Z3760,(R (R Z5778 u96 96) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z5827 u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u95 (R u87 Z1183 87) 95),Z7727,(R u95 (R u87 Z1183 87) 95),(R u95 (R u87 Z1183 87) 95)⟩,(R (R Z2456 u40 40) u64 64),Z3767⟩,⟨⟨(R u65 Z232 65),(R (R Z6820 u30 30) u94 94),(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R (R Z1651 u16 16) u30 30) u64 64),(R u84 Z2670 84),(R Z4426 u93 93)⟩,⟨⟨(R u43 Z516 43),(R (R (R Z7139 u30 30) u40 40) u94 94),(R u43 Z516 43),(R u43 Z516 43)⟩,Z1962,(R u60 (R u43 Z3005 43) 60),(R Z5046 u127 127)⟩,⟨⟨(R Z907 u20 20),(R (R Z7396 u16 16) u64 64),(R Z907 u20 20),(R Z907 u20 20)⟩,(R u43 Z2225 43),Z3489,(R Z5432 u93 93)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z6260 u16 16) u30 30) u94 94),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u91 Z1283 91),(R (R (R Z7784 u30 30) u40 40) u94 94),(R u91 Z1283 91),(R u91 Z1283 91)⟩,(R u113 Z2506 113),Z3866⟩,⟨⟨(R (R Z299 u72 72) u78 78),(R Z6911 u40 40),(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,Z1775,Z2734,(R Z4558 u96 96)⟩,⟨⟨(R Z590 u16 16),Z7233,(R Z590 u16 16),(R Z590 u16 16)⟩,(R Z1995 u110 110),(R u126 Z3186 126),(R (R Z5116 u78 78) u93 93)⟩,⟨⟨(R u84 Z1029 84),(R (R (R Z7503 u30 30) u83 83) u94 94),(R u84 Z1029 84),(R u84 Z1029 84)⟩,(R u43 Z2244 43),Z3585,Z5476⟩⟩,⟨⟨⟨Z87,Z6482,Z87,Z87⟩,⟨Z1342,(R Z7847 u64 64),Z1342,Z1342⟩,(R u49 Z2525 49),(R Z4131 u78 78)⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u40 40),(R (R Z6962 u30 30) u94 94),(R (R (R u8 Z379 8) u16 16) u40 40),(R (R (R u8 Z379 8) u16 16) u40 40)⟩,Z1841,(R u56 Z2795 56),(R (R Z4920 u78 78) u127 127)⟩,⟨⟨(R u45 Z622 45),(R (R (R (R Z7311 u16 16) u30 30) u83 83) u94 94),(R u45 Z622 45),(R u45 Z622 45)⟩,(R (R Z2099 u72 72) u120 120),Z3325,(R Z5159 u78 78)⟩,⟨⟨(R Z1093 u93 93),Z7638,(R Z1093 u93 93),(R Z1093 u93 93)⟩,(R u45 Z2300 45),Z3654,(R (R Z5616 u96 96) u127 127)⟩⟩,⟨⟨⟨(R Z165 u20 20),Z6690,(R Z165 u20 20),(R Z165 u20 20)⟩,Z1413,(R u113 Z2558 113),(R (R Z4209 u79 79) u93 93)⟩,⟨⟨Z477,(R Z7024 u40 40),Z477,Z477⟩,Z1884,Z2942,Z4984⟩,⟨⟨(R (R (R Z825 u72 72) u78 78) u79 79),(R (R (R (R Z7364 u16 16) u30 30) u40 40) u94 94),(R (R (R Z825 u72 72) u78 78) u79 79),(R (R (R Z825 u72 72) u78 78) u79 79)⟩,Z2196,Z3436,(R Z5240 u79 79)⟩,⟨⟨Z1127,(R (R (R Z7659 u30 30) u64 64) u94 94),Z1127,Z1127⟩,(R u109 Z2326 109),Z3710,(R Z5755 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5994 u30 30) u94 94),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u87 Z1190 87),(R (R Z7739 u30 30) u94 94),(R u87 Z1190 87),(R u87 Z1190 87)⟩,(R (R (R Z2460 u16 16) u40 40) u64 64),Z3823⟩,⟨⟨(R u8 Z249 8),(R (R (R Z6850 u30 30) u40 40) u94 94),(R u8 Z249 8),(R u8 Z249 8)⟩,(R u113 (R u65 Z1723 65) 113),(R u49 Z2694 49),(R Z4431 u96 96)⟩,⟨⟨(R u43 Z530 43),(R (R Z7143 u30 30) u94 94),(R u43 Z530 43),(R u43 Z530 43)⟩,Z1972,(R u60 Z3067 60),(R (R Z5065 u78 78) u79 79)⟩,⟨⟨(R u84 Z923 84),(R (R Z7435 u30 30) u94 94),(R u84 Z923 84),(R u84 Z923 84)⟩,(R u107 Z2229 107),Z3501,(R (R Z5454 u93 93) u96 96)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z6290 u16 16) u64 64),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1307,(R (R Z7788 u30 30) u94 94),Z1307,Z1307⟩,(R u113 Z2510 113),Z3881⟩,⟨⟨(R u8 Z309 8),(R Z6920 u16 16),(R u8 Z309 8),(R u8 Z309 8)⟩,Z1782,(R u126 Z2768 126),(R Z4570 u96 96)⟩,⟨⟨Z596,(R (R Z7248 u30 30) u94 94),Z596,Z596⟩,(R Z2021 u40 40),(R u126 (R (R Z3207 u94 94) u110 110) 126),(R (R Z5139 u78 78) u93 93)⟩,⟨⟨(R u84 Z1033 84),(R (R Z7552 u40 40) u83 83),(R u84 Z1033 84),(R u84 Z1033 84)⟩,(R u60 (R u43 Z2248 43) 60),Z3614,Z5489⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z6582 u30 30) u94 94),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1353,(R u49 Z2530 49),(R (R Z4146 u78 78) u93 93)⟩,⟨⟨(R u65 Z437 65),(R (R Z6992 u30 30) u94 94),(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1859 u40 40),(R u56 Z2841 56),(R (R Z4927 u79 79) u96 96)⟩,⟨⟨(R (R (R Z665 u78 78) u79 79) u93 93),(R (R (R Z7334 u16 16) u30 30) u94 94),(R (R (R Z665 u78 78) u79 79) u93 93),(R (R (R Z665 u78 78) u79 79) u93 93)⟩,(R u109 (R u107 Z2129 107) 109),Z3357,(R (R Z5171 u78 78) u127 127)⟩,⟨⟨Z1099,(R Z7646 u40 40),Z1099,Z1099⟩,(R u45 Z2308 45),Z3672,(R (R Z5708 u93 93) u96 96)⟩⟩,⟨⟨⟨(R u84 Z181 84),Z6724,(R u84 Z181 84),(R u84 Z181 84)⟩,(R u60 Z1432 60),(R u49 Z2588 49),(R (R Z4216 u79 79) u96 96)⟩,⟨⟨Z488,(R Z7035 u64 64),Z488,Z488⟩,Z1888,(R u60 Z2960 60),(R (R Z5011 u93 93) u127 127)⟩,⟨⟨(R (R (R Z829 u72 72) u78 78) u96 96),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u94 94),(R (R (R Z829 u72 72) u78 78) u96 96),(R (R (R Z829 u72 72) u78 78) u96 96)⟩,(R Z2203 u110 110),Z3452,(R (R Z5260 u79 79) u93 93)⟩,⟨⟨Z1134,(R Z7675 u40 40),Z1134,Z1134⟩,(R u45 Z2331 45),Z3716,(R Z5762 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z6078 u40 40),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u8 Z1215 8),Z7760,(R u8 Z1215 8),(R u8 Z1215 8)⟩,(R Z2483 u110 110),Z3830⟩,⟨⟨(R u8 Z263 8),(R (R Z6854 u30 30) u94 94),(R u8 Z263 8),(R u8 Z263 8)⟩,Z1755,(R u113 Z2713 113),(R (R Z4514 u93 93) u96 96)⟩,⟨⟨(R u107 (R u91 Z554 91) 107),(R Z7169 u64 64),(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,Z1981,(R (R u60 Z3077 60) u64 64),(R (R Z5091 u78 78) u93 93)⟩,⟨⟨(R (R (R Z957 u20 20) u23 23) u27 27),(R (R Z7456 u30 30) u94 94),(R (R (R Z957 u20 20) u23 23) u27 27),(R (R (R Z957 u20 20) u23 23) u27 27)⟩,(R u107 Z2234 107),Z3519,(R Z5458 u93 93)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z6366 u30 30) u83 83) u94 94),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1315,(R (R (R Z7793 u30 30) u64 64) u94 94),Z1315,Z1315⟩,(R u113 Z2514 113),Z3885⟩,⟨⟨(R (R Z348 u72 72) u79 79),(R (R Z6926 u16 16) u40 40),(R (R Z348 u72 72) u79 79),(R (R Z348 u72 72) u79 79)⟩,(R u107 Z1815 107),(R u126 Z2778 126),(R Z4645 u127 127)⟩,⟨⟨Z608,(R (R Z7263 u30 30) u94 94),Z608,Z608⟩,Z2046,(R (R Z3234 u31 31) u64 64),(R (R Z5143 u78 78) u93 93)⟩,⟨⟨(R u84 (R Z1037 u83 83) 84),(R (R Z7598 u30 30) u94 94),(R u84 (R Z1037 u83 83) 84),(R u84 (R Z1037 u83 83) 84)⟩,(R u60 (R u43 Z2252 43) 60),Z3618,(R (R Z5598 u93 93) u96 96)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z6598 u30 30) u64 64) u94 94),(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1358 u94 94),(R u113 Z2550 113),(R Z4156 u78 78)⟩,⟨⟨Z455,(R (R Z7004 u30 30) u94 94),Z455,Z455⟩,Z1867,(R (R u56 (R Z2864 u40 40) 56) u64 64),(R Z4955 u93 93)⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z7340 u16 16),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,Z2155,Z3394,(R (R Z5211 u79 79) u93 93)⟩,⟨⟨Z1107,Z7650,Z1107,Z1107⟩,(R u45 Z2312 45),Z3679,(R (R Z5712 u93 93) u96 96)⟩⟩,⟨⟨⟨Z194,(R (R Z6755 u30 30) u94 94),Z194,Z194⟩,(R u91 (R u84 Z1447 84) 91),(R u113 Z2612 113),(R Z4329 u96 96)⟩,⟨⟨Z501,(R (R Z7062 u16 16) u40 40),Z501,Z501⟩,(R u45 Z1905 45),(R u126 Z2979 126),(R Z5015 u96 96)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z7383 u16 16) u40 40),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R u43 Z2213 43),Z3458,(R (R Z5268 u79 79) u96 96)⟩,⟨⟨(R Z1143 u94 94),(R Z7686 u64 64),(R Z1143 u94 94),(R Z1143 u94 94)⟩,(R u45 Z2338 45),Z3756,(R Z5769 u96 96)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z6136 u30 30) u94 94),Z35,Z35⟩,⟨(R u87 (R u84 Z1228 84) 87),(R (R Z7777 u30 30) u94 94),(R u87 (R u84 Z1228 84) 87),(R u87 (R u84 Z1228 84) 87)⟩,(R u49 Z2491 49),Z3861⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R Z6895 u40 40),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,Z1770,(R u113 Z2720 113),(R Z4553 u96 96)⟩,⟨⟨Z579,(R (R Z7193 u30 30) u94 94),Z579,Z579⟩,(R Z1990 u110 110),(R u45 Z3121 45),(R Z5095 u78 78)⟩,⟨⟨(R (R Z962 u23 23) u27 27),(R (R (R Z7460 u30 30) u64 64) u94 94),(R (R Z962 u23 23) u27 27),(R (R Z962 u23 23) u27 27)⟩,(R u107 Z2238 107),Z3553,(R Z5466 u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z6460 u30 30) u94 94),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1322,(R Z7833 u40 40),Z1322,Z1322⟩,(R u113 Z2518 113),(R Z4084 u96 96)⟩,⟨⟨(R u8 Z365 8),(R (R Z6937 u30 30) u94 94),(R u8 Z365 8),(R u8 Z365 8)⟩,(R u107 Z1828 107),(R u56 Z2789 56),(R (R Z4910 u78 78) u93 93)⟩,⟨⟨Z615,Z7283,Z615,Z615⟩,Z2077,(R (R (R (R Z3315 u96 96) u120 120) u124 124) u127 127),(R (R Z5150 u78 78) u96 96)⟩,⟨⟨(R Z1065 u23 23),(R (R Z7603 u30 30) u94 94),(R Z1065 u23 23),(R Z1065 u23 23)⟩,(R u107 Z2273 107),Z3633,(R Z5609 u96 96)⟩⟩,⟨⟨⟨(R u8 Z148 8),(R Z6658 u40 40),(R u8 Z148 8),(R u8 Z148 8)⟩,(R u95 (R u91 Z1392 91) 95),(R u113 Z2554 113),(R Z4170 u78 78)⟩,⟨⟨Z471,(R (R (R Z7008 u30 30) u64 64) u94 94),Z471,Z471⟩,Z1876,(R u113 Z2921 113),Z4959⟩,⟨⟨(R (R Z747 u16 16) u31 31),(R Z7355 u16 16),(R (R Z747 u16 16) u31 31),(R (R Z747 u16 16) u31 31)⟩,Z2177,Z3417,(R (R Z5236 u79 79) u93 93)⟩,⟨⟨(R Z1121 u30 30),(R (R Z7655 u30 30) u94 94),(R Z1121 u30 30),(R Z1121 u30 30)⟩,(R u109 Z2322 109),Z3684,(R Z5738 u93 93)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z6784 u30 30) u94 94),(R u65 Z225 65),(R u65 Z225 65)⟩,(R (R (R Z1647 u30 30) u31 31) u64 64),(R u60 (R u56 Z2633 56) 60),Z4333⟩,⟨⟨(R Z508 u78 78),(R (R Z7109 u30 30) u94 94),(R Z508 u78 78),(R Z508 u78 78)⟩,(R u109 Z1930 109),Z2992,Z5023⟩,⟨⟨Z883,(R Z7389 u16 16),Z883,Z883⟩,(R u43 Z2221 43),Z3464,(R (R Z5272 u79 79) u96 96)⟩,⟨⟨(R u95 (R u87 Z1176 87) 95),(R (R Z7703 u30 30) u94 94),(R u95 (R u87 Z1176 87) 95),(R u95 (R u87 Z1176 87) 95)⟩,(R u45 (R u43 Z2395 43) 45),Z3761,(R (R Z5782 u96 96) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18280 ok18280)
