import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s22344 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1135030264486920288) (lf 57349) (lf 57349)) (node (lf 59926672416781) (lf 1004399484933111844) (lf 59926672416781) (lf 59926672416781)) (node (lf 581655) (lf 16375873652) (lf 581655) (lf 581655)) (lf 208915598835820)) (node (node (lf 2885804043) (lf 6641584558137745408030) (lf 2885804043) (lf 2885804043)) (node (lf 133052988022946) (lf 666609714423037964) (lf 133052988022946) (lf 133052988022946)) (node (lf 1013431976446263456) (lf 97867943788586) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3211559)) (node (node (lf 954862087250813074) (lf 954855485617045544) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12685025441) (lf 738678309348737038) (lf 12685025441) (lf 12685025441)) (node (lf 1925227) (lf 15972810808) (lf 1925227) (lf 1925227)) (lf 3342697)) (node (node (lf 29140078370853) (lf 954873077803089992) (lf 29140078370853) (lf 29140078370853)) (node (lf 61028197556239) (lf 801730904363253796) (lf 61028197556239) (lf 61028197556239)) (lf 132507192074449) (lf 1008913529518686238))) (node (node (node (lf 1335443) (lf 9371657641756916432920) (lf 1335443) (lf 1335443)) (node (lf 6936768500368374268044) (lf 14161428530) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5973385241) (lf 7010555471708161441828) (lf 5973385241) (lf 5973385241)) (lf 115457101795695841518534718)) (node (node (lf 5167751181) (lf 7379508364282998194206) (lf 5167751181) (lf 5167751181)) (node (lf 134702859460787) (lf 1062937482385784844) (lf 134702859460787) (lf 134702859460787)) (node (lf 1597603) (lf 97868346441776) (lf 1597603) (lf 1597603)) (lf 3440955)) (node (node (lf 1253401) (lf 8264952087519248678956) (lf 1253401) (lf 1253401)) (node (lf 125908377215173) (lf 855771900063236116) (lf 125908377215173) (lf 125908377215173)) (node (lf 68727060930637) (lf 130857453863016) (lf 68727060930637) (lf 68727060930637)) (lf 3187075)) (node (node (lf 1035920284480454790) (lf 1135020364117164108) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 62127843434569) (lf 1062940782262845478) (lf 62127843434569) (lf 62127843434569)) (lf 68727329169461) (lf 107213927055404))) (node (node (node (lf 11074084997) (lf 7379508360984463310872) (lf 11074084997) (lf 11074084997)) (node (lf 12819193999) (lf 720657313366704136) (lf 12819193999) (lf 12819193999)) (node (lf 1558312547588390986) (lf 1098968476816965668) (lf 1558312547588390986) (lf 1558312547588390986)) (lf 3293449)) (node (node (lf 1006739465) (lf 1080950779504328734) (lf 1006739465) (lf 1006739465)) (node (lf 4228325415) (lf 846770197829599244) (lf 4228325415) (lf 4228325415)) (node (lf 16443613413) (lf 129754184122416) (lf 16443613413) (lf 16443613413)) (lf 3457357)) (node (node (lf 10671579283) (lf 8265096202707324796972) (lf 10671579283) (lf 10671579283)) (node (lf 57729259970569) (lf 8707628896098669903892) (lf 57729259970569) (lf 57729259970569)) (lf 1135039063399415980) (lf 878288798956634136)) (node (node (lf 31339370061833) (lf 9371954909019137376334) (lf 31339370061833) (lf 31339370061833)) (node (lf 132506252353743) (lf 1044931881311469616) (lf 132506252353743) (lf 132506252353743)) (lf 134705544077493) (lf 1135014320561684532))) (node (node (node (lf 1122313) (lf 1134990677303197720) (lf 1122313) (lf 1122313)) (node (lf 7583703085) (lf 765686707202113544) (lf 7583703085) (lf 7583703085)) (node (lf 1040479) (lf 11140530214) (lf 1040479) (lf 1040479)) (lf 3440925)) (node (node (lf 7748434236364146507923) (lf 6641602578033813061672) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16980091061) (lf 1062926485121597452) (lf 16980091061) (lf 16980091061)) (node (lf 108807456308923179341512744) (lf 8781713126461723738162) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3490139)) (node (node (lf 8191210140627843104910) (lf 1135006070465986612) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1663051) (lf 936830091722686484) (lf 1663051) (lf 1663051)) (lf 17114718443) (lf 1080971123154092056)) (node (node (lf 1044931881915957384) (lf 1004392886252634124) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 12544308436063486623812) (lf 134151156957240) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 2056315) (lf 139651063988300)))) (node (node (node (node (lf 1106053) (lf 1135039060579942512) (lf 1106053) (lf 1106053)) (node (lf 95119232770189) (lf 1062972118612672548) (lf 95119232770189) (lf 95119232770189)) (node (lf 1777863) (lf 8560036937906308562980) (lf 1777863) (lf 1777863)) (lf 139104664395965)) (node (node (lf 10403029131) (lf 8264898036627138740254) (lf 10403029131) (lf 10403029131)) (node (lf 1482805) (lf 81373255860236) (lf 1482805) (lf 1482805)) (node (lf 106994141370981130044981282) (lf 936852087995236394) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3162411)) (node (node (lf 1237015) (lf 1144006672785178664) (lf 1237015) (lf 1237015)) (node (lf 12752126112) (lf 87970460139534) (lf 12752126112) (lf 12752126112)) (node (lf 7181262891) (lf 13960183888) (lf 7181262891) (lf 7181262891)) (lf 3162479)) (node (node (lf 99517413531813) (lf 1144024264971223112) (lf 99517413531813) (lf 99517413531813)) (node (lf 100949364644900102929432590) (lf 882795697656070180) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 1085498367919587504) (lf 1144021518340046878))) (node (node (node (lf 872488965) (lf 756688305382555672) (lf 872488965) (lf 872488965)) (node (lf 8707709974640019669132) (lf 1826872) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15101272277) (lf 9002803831672416895012) (lf 15101272277) (lf 15101272277)) (lf 1148555360443547838)) (node (node (lf 94567463469188) (lf 8264952079822667284510) (lf 94567463469188) (lf 94567463469188)) (node (lf 103915996881045) (lf 6493992581253686394892) (lf 103915996881045) (lf 103915996881045)) (node (lf 7852597349) (lf 1062946276330897456) (lf 7852597349) (lf 7852597349)) (lf 3547567)) (node (node (lf 10330573028832560988180) (lf 7822320301741961707564) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 8412670170696942895236) (lf 1098966279941685268) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 110016824881924623630630956) (lf 3416479)) (node (node (lf 57727112241189) (lf 1135023662652096588) (lf 57727112241189) (lf 57727112241189)) (node (lf 7583965263) (lf 801734202898137130) (lf 7583965263) (lf 7583965263)) (lf 13724936101521842143284) (lf 1008900885470511148))) (node (node (node (lf 13221601413) (lf 8264952076524132401176) (lf 13221601413) (lf 13221601413)) (node (lf 16040583335) (lf 792721504474628104) (lf 16040583335) (lf 16040583335)) (node (lf 2056415) (lf 12617809956) (lf 2056415) (lf 2056415)) (lf 3440913)) (node (node (lf 3288440841) (lf 8855364983772758523934) (lf 3288440841) (lf 3288440841)) (node (lf 3825639465) (lf 6567833600744187363340) (lf 3825639465) (lf 3825639465)) (node (lf 16443547813) (lf 936846584397103154) (lf 16443547813) (lf 16443547813)) (lf 3539279)) (node (node (lf 19059081228) (lf 8855446056262632734764) (lf 19059081228) (lf 19059081228)) (node (lf 99135754527527676485861384) (lf 7010555462912068419604) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 69826572574799) (lf 878296495538143256)) (node (node (lf 97318121824421) (lf 8855446078252865290324) (lf 97318121824421) (lf 97318121824421)) (node (lf 131956429430990) (lf 97867272749106) (lf 131956429430990) (lf 131956429430990)) (lf 2023667) (lf 927851487487967304))) (node (node (node (lf 40134926082057) (lf 9371873814539030609944) (lf 40134926082057) (lf 40134926082057)) (node (lf 1450157) (lf 96766150443016) (lf 1450157) (lf 1450157)) (node (lf 2089183) (lf 129753513033766) (lf 2089183) (lf 2089183)) (lf 3359007)) (node (node (lf 5704458261) (lf 8264916056523206393896) (lf 5704458261) (lf 5704458261)) (node (lf 1564735) (lf 936852085981970444) (lf 1564735) (lf 1564735)) (node (lf 16175145191) (lf 104466221613112) (lf 16175145191) (lf 16175145191)) (lf 3408225)) (node (node (lf 123705863954585) (lf 9371873829932193398836) (lf 123705863954585) (lf 123705863954585)) (node (lf 44535388921925) (lf 12617678868) (lf 44535388921925) (lf 44535388921925)) (lf 9372026984762366017742) (lf 756694358199435294)) (node (node (lf 11611234443) (lf 1004407179904008204) (lf 11611234443) (lf 11611234443)) (node (lf 134704470204565) (lf 1540256) (lf 134704470204565) (lf 134704470204565)) (lf 1040507) (lf 1135020368882270286)))) (node (node (node (node (lf 1597573) (lf 6641539518842936737816) (lf 1597573) (lf 1597573)) (node (lf 130303739125901) (lf 1004400585250062384) (lf 130303739125901) (lf 130303739125901)) (node (lf 1826967) (lf 765702100364902436) (lf 1826967) (lf 1826967)) (lf 1139548161054572732)) (node (node (lf 11476787339) (lf 7379472335485979164702) (lf 11476787339) (lf 11476787339)) (node (lf 29140480991253) (lf 792721504743063564) (lf 29140480991253) (lf 29140480991253)) (node (lf 1876163) (lf 104465013653546) (lf 1876163) (lf 1876163)) (lf 3211569)) (node (node (lf 253975) (lf 8855446054063609479208) (lf 253975) (lf 253975)) (node (lf 1614019) (lf 12617629710) (lf 1614019) (lf 1614019)) (node (lf 15906726059) (lf 16376103028) (lf 15906726059) (lf 15906726059)) (lf 3457393)) (node (node (lf 125905692565637) (lf 8855446071655795523656) (lf 125905692565637) (lf 125905692565637)) (node (lf 8781650092566125297806) (lf 1098968479770247204) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 7852679219) (lf 1080956277062393896))) (node (node (node (lf 1409392645) (lf 9371702677753190219800) (lf 1409392645) (lf 1409392645)) (node (lf 16040468651) (lf 720652915320127496) (lf 16040468651) (lf 16040468651)) (node (lf 15101272265) (lf 7010564478907416199204) (lf 15101272265) (lf 15101272265)) (lf 3162371)) (node (node (lf 1171471) (lf 900806791993557022) (lf 1171471) (lf 1171471)) (node (lf 846776247694688404) (lf 7010501415318493364236) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 7315693637) (lf 936852088397889584) (lf 7315693637) (lf 7315693637)) (lf 3293509)) (node (node (lf 88520954929289) (lf 927836086473424940) (lf 88520954929289) (lf 88520954929289)) (node (lf 4899528711) (lf 738671706507608084) (lf 4899528711) (lf 4899528711)) (lf 139104127639725) (lf 3359103)) (node (node (lf 31338833174537) (lf 1144037459110920268) (lf 31338833174537) (lf 31338833174537)) (node (lf 62128917192781) (lf 1044928582776586282) (lf 62128917192781) (lf 62128917192781)) (lf 139104664576213) (lf 1144008874291871788))) (node (node (node (lf 1006706695) (lf 7600959361861928157208) (lf 1006706695) (lf 1006706695)) (node (lf 1071961176731369638) (lf 1062937482117349384) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 2056347) (lf 129753378816036) (lf 2056347) (lf 2056347)) (lf 3227925)) (node (node (lf 1225023082331226124) (lf 9298113863140357341214) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 1405154423310975000) (lf 8707655913298387664908) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 7449927719) (lf 12617924658) (lf 7449927719) (lf 7449927719)) (lf 3490133)) (node (node (lf 19059081228) (lf 9372026947921477763116) (lf 19059081228) (lf 19059081228)) (node (lf 128106595131529) (lf 96766955749396) (lf 128106595131529) (lf 128106595131529)) (lf 16175194347) (lf 107212584878104)) (node (node (lf 128104984289447) (lf 9372026969911710318676) (lf 128104984289447) (lf 128104984289447)) (node (lf 679955) (lf 1062947379332612146) (lf 679955) (lf 679955)) (lf 17114783975) (lf 1144024267454660680))) (node (node (node (lf 110511187370117) (lf 9371900836136794882072) (lf 110511187370117) (lf 110511187370117)) (node (lf 11879686313) (lf 12617580552) (lf 11879686313) (lf 11879686313)) (node (lf 1585320401457315920) (lf 7010555475006696325162) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3490079)) (node (node (lf 83418980840614172431630340) (lf 810740297004122152) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 8523341855) (lf 7674701295563557027852) (lf 8523341855) (lf 8523341855)) (node (lf 132506789388489) (lf 1062963868517138488) (lf 132506789388489) (lf 132506789388489)) (lf 3514795)) (node (node (lf 303139) (lf 9371900851529957670964) (lf 303139) (lf 303139)) (node (lf 59928820162573) (lf 8781695095570539806740) (lf 59928820162573) (lf 59928820162573)) (lf 62129856946225) (lf 810737553727979550)) (node (node (lf 26941055131685) (lf 122606285127700) (lf 26941055131685) (lf 26941055131685)) (node (lf 9002984002601856041108) (lf 1062957274937262148) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 17114816755) (lf 1135023665269669972)))) (node (node (node (node (lf 1597575) (lf 7822131139562495524888) (lf 1597575) (lf 1597575)) (node (lf 130304007577741) (lf 14161412144) (lf 130304007577741) (lf 130304007577741)) (node (lf 9076798002143725928598) (lf 93469494558756) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 14093884496544902529118)) (node (node (lf 106507) (lf 8264916051025648255006) (lf 106507) (lf 106507)) (node (lf 64325255864357) (lf 855771899526365196) (lf 64325255864357) (lf 64325255864357)) (node (lf 1990891) (lf 8560090987698906873904) (lf 1990891) (lf 1990891)) (lf 3178809)) (node (node (lf 10268893319) (lf 9372026945722454507560) (lf 10268893319) (lf 10268893319)) (node (lf 46734412161093) (lf 792721505279934484) (lf 46734412161093) (lf 46734412161093)) (node (lf 16846250155) (lf 134153170223166) (lf 16846250155) (lf 16846250155)) (lf 3277173)) (node (node (lf 8412526037914533249156) (lf 9372081006510169096264) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 44535523156041) (lf 801732003874881574) (lf 44535523156041) (lf 44535523156041)) (lf 9224480056519836713138) (lf 1144021519011135528))) (node (node (node (lf 4630683653) (lf 8264916047727113371672) (lf 4630683653) (lf 4630683653)) (node (lf 12819243151) (lf 846753704886501384) (lf 12819243151) (lf 12819243151)) (node (lf 14564270233) (lf 97867541135396) (lf 14564270233) (lf 14564270233)) (lf 3285391)) (node (node (lf 10671480967) (lf 9298059819944828796958) (lf 10671480967) (lf 10671480967)) (node (lf 1098981675319459988) (lf 7010510422517748121612) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 15906709733) (lf 8707718983484380266544) (lf 15906709733) (lf 15906709733)) (lf 3244363)) (node (node (lf 972865490711134356) (lf 1135001672419475500) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 15503843527) (lf 6567788569145960087572) (lf 15503843527) (lf 15503843527)) (lf 139104127590573) (lf 3473791)) (node (node (lf 26940786647049) (lf 8855392031758801862734) (lf 26940786647049) (lf 26940786647049)) (node (lf 6510223433) (lf 801737501433020464) (lf 6510223433) (lf 6510223433)) (lf 16443547861) (lf 954862087988478004))) (node (node (node (lf 11208302727) (lf 9371846792941266337816) (lf 11208302727) (lf 11208302727)) (node (lf 1071961176328683662) (lf 6494001586253917896712) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 16980353237) (lf 8560081975002093977638) (lf 16980353237) (lf 16980353237)) (lf 3408153)) (node (node (lf 10109185075051545919507) (lf 9371954882630858309662) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 172631513350186) (lf 7010564465713276665868) (lf 172631513350186) (lf 172631513350186)) (node (lf 15638257831) (lf 8707800049377184710706) (lf 15638257831) (lf 15638257831)) (lf 3539287)) (node (node (lf 1288081174635470862) (lf 927840484519936052) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 8560226109437932765320) (lf 7674647256766074994708) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 140203907735759) (lf 954870333587488792)) (node (node (lf 128104447385737) (lf 9372081019704308629600) (lf 128104447385737) (lf 128104447385737)) (node (lf 1728659) (lf 104464342564920) (lf 1728659) (lf 1728659)) (lf 16510779608) (lf 116561319460940))) (node (node (node (lf 900812293645844612) (lf 9298239960631389061144) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 434227) (lf 720657313635139596) (lf 434227) (lf 434227)) (node (lf 123709622460577) (lf 846774597889441834) (lf 123709622460577) (lf 123709622460577)) (lf 3227941)) (node (node (lf 117110136316053) (lf 9371756729744811786280) (lf 117110136316053) (lf 117110136316053)) (node (lf 17114325151) (lf 129751768203276) (lf 17114325151) (lf 17114325151)) (node (lf 16175145129) (lf 15570108472) (lf 16175145129) (lf 16175145129)) (lf 3178857)) (node (node (lf 1351843) (lf 9298239976024551850036) (lf 1351843) (lf 1351843)) (node (lf 12249124497688531337228) (lf 134150351650836) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 13577312605488510992464) (lf 927848736225869854)) (node (node (lf 59926403964965) (lf 116012436684880) (lf 59926403964965) (lf 59926403964965)) (node (lf 974937) (lf 1099005863165591656) (lf 974937) (lf 974937)) (lf 1711436586065756268) (lf 1080987068958376032))))) (node (node (node (node (node (lf 90117) (lf 1144037461594194016) (lf 90117) (lf 90117)) (node (lf 59926403915789) (lf 950363985986175012) (lf 59926403915789) (lf 59926403915789)) (node (lf 974871) (lf 6494001601647080685604) (lf 974871) (lf 974871)) (lf 139105067245757)) (node (node (lf 5033287691) (lf 7379454321087469649950) (lf 5033287691) (lf 5033287691)) (node (lf 1089970077883973778) (lf 7674512144379207122956) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 843877) (lf 1062942977796014122) (lf 843877) (lf 843877)) (lf 3227943)) (node (node (lf 7822230218758660702340) (lf 1008898681950797864) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 104466222547104) (lf 747685508603494414) (lf 104466222547104) (lf 104466222547104)) (node (lf 7449976939) (lf 16375513144) (lf 7449976939) (lf 7449976939)) (lf 3178861)) (node (node (lf 88253503491431971867082756) (lf 1008916274136842312) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 100949364644900102929465414) (lf 90170691354660) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 132507192074417) (lf 1080953531370700830))) (node (node (node (lf 1597587) (lf 6346436649659320827928) (lf 1597587) (lf 1597587)) (node (lf 8707709976289488486564) (lf 14966734898) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6510288969) (lf 7674638258362913259556) (lf 6510288969) (lf 6510288969)) (lf 140204578889967)) (node (node (lf 5167751181) (lf 810734799445983262) (lf 5167751181) (lf 5167751181)) (node (lf 99517816152213) (lf 1098966279404814348) (lf 99517816152213) (lf 99517816152213)) (node (lf 8929278100447367282850) (lf 855780690384846896) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3506491)) (node (node (lf 31337759285257) (lf 9297969755648862617644) (lf 31337759285257) (lf 31337759285257)) (node (lf 1026937276696404162) (lf 1044923084413141012) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 68727060930605) (lf 130857722298476) (lf 68727060930605) (lf 68727060930605)) (lf 3219847)) (node (node (lf 1384489) (lf 1144027563506122828) (lf 1384489) (lf 1384489)) (node (lf 5436465225) (lf 1098969579281874982) (lf 5436465225) (lf 5436465225)) (lf 13724936101522781798452) (lf 927848737165393964))) (node (node (node (lf 13221568645) (lf 810731500911099928) (lf 13221568645) (lf 13221568645)) (node (lf 16040583339) (lf 738678308946083848) (lf 16040583339) (lf 16040583339)) (node (lf 1810635) (lf 11006312484) (lf 1810635) (lf 1810635)) (lf 3326217)) (node (node (lf 3288457229) (lf 1134993975838081054) (lf 3288457229) (lf 3288457229)) (node (lf 7986470969) (lf 7010528436916257636364) (lf 7986470969) (lf 7986470969)) (node (lf 15906676933) (lf 130853695766576) (lf 15906676933) (lf 15906676933)) (lf 3359055)) (node (node (lf 10671579275) (lf 8855392013067104190508) (lf 10671579275) (lf 10671579275)) (node (lf 99135754527527676485877828) (lf 9002776801278559600660) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 1135037413930598572) (lf 756694357796782104)) (node (node (lf 57728186064937) (lf 9298239990318203011150) (lf 57728186064937) (lf 57728186064937)) (node (lf 132506252353737) (lf 1062946279820984368) (lf 132506252353737) (lf 132506252353737)) (lf 9298262528114529304756) (lf 1144013272338382900))) (node (node (node (lf 2751668233) (lf 1143997876692156440) (lf 2751668233) (lf 2751668233)) (node (lf 7583703081) (lf 792708304966385672) (lf 7583703081) (lf 7583703081)) (node (lf 778271) (lf 12617826342) (lf 778271) (lf 778271)) (lf 3473693)) (node (node (lf 1220629) (lf 7379472340983537303592) (lf 1220629) (lf 1220629)) (node (lf 16980091053) (lf 1098955282677432332) (lf 16980091053) (lf 16980091053)) (node (lf 13282128667113555558440) (lf 9003074055346641010738) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3539291)) (node (node (lf 8191210140627843072142) (lf 1144013269854945332) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 5302231115) (lf 1062930883168108564) (lf 5302231115) (lf 5302231115)) (lf 140203773452495) (lf 1134996726496591896)) (node (node (lf 1044931881915941000) (lf 116007872430092) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 12544182333624451366932) (lf 1310776) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 8523849851) (lf 954876383787122766)))) (node (node (node (node (lf 1138821) (lf 1144052856904466556) (lf 1138821) (lf 1138821)) (node (lf 130303739125925) (lf 14966620196) (lf 130303739125925) (lf 130303739125925)) (node (lf 2023641) (lf 91270471270436) (lf 2023641) (lf 2023641)) (lf 139104127525053)) (node (node (lf 11476770955) (lf 9297915704756752678942) (lf 11476770955) (lf 11476770955)) (node (lf 31339638579237) (lf 738678309214519308) (lf 31339638579237) (lf 31339638579237)) (node (lf 1892581) (lf 1062952877561839658) (lf 1892581) (lf 1892581)) (lf 3244331)) (node (node (lf 2080579607) (lf 8855364989270316662824) (lf 2080579607) (lf 2080579607)) (node (lf 12617908384) (lf 855771899660582926) (lf 12617908384) (lf 12617908384)) (node (lf 16040960235) (lf 15570796648) (lf 16040960235) (lf 16040960235)) (lf 3285391)) (node (node (lf 125905692598437) (lf 8855365006862502707272) (lf 125905692598437) (lf 125905692598437)) (node (lf 131405666967695) (lf 936838893184614436) (lf 131405666967695) (lf 131405666967695)) (lf 1085498367919390896) (lf 774711505823563816))) (node (node (node (lf 1409359877) (lf 7822176175558769311768) (lf 1409359877) (lf 1409359877)) (node (lf 8707709976289488437388) (lf 1540179) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14564368585) (lf 96768029491236) (lf 14564368585) (lf 14564368585)) (lf 1148555359906676926)) (node (node (lf 11543879818) (lf 8855247890182446678046) (lf 11543879818) (lf 11543879818)) (node (lf 134702859460773) (lf 6567779557548658819084) (lf 134702859460773) (lf 134702859460773)) (node (lf 7047258181) (lf 1071953475719856176) (lf 7047258181) (lf 7047258181)) (lf 3178821)) (node (node (lf 10330573028832560988168) (lf 8265042159511796252716) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1026937276495052932) (lf 10738630676) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 110016382146554406048989228) (lf 3441021)) (node (node (lf 31339370061863) (lf 1144030862041055308) (lf 31339370061863) (lf 31339370061863)) (node (lf 53331750395977) (lf 93469226237994) (lf 53331750395977) (lf 53331750395977)) (lf 16980549875) (lf 1008913530458210348))) (node (node (node (lf 11074183301) (lf 8855247886883911794712) (lf 11074183301) (lf 11074183301)) (node (lf 16040386703) (lf 87970057486344) (lf 16040386703) (lf 16040386703)) (node (lf 2056403) (lf 8707718976887310499876) (lf 2056403) (lf 2056403)) (lf 3457297)) (node (node (lf 5436219401) (lf 9298086841542593069086) (lf 5436219401) (lf 5436219401)) (node (lf 3825639449) (lf 792710503989641228) (lf 3825639449) (lf 3825639449)) (node (lf 15369543845) (lf 1062947375842525234) (lf 15369543845) (lf 15369543845)) (lf 3375445)) (node (node (lf 2326548) (lf 9298167914032467279916) (lf 2326548) (lf 2326548)) (node (lf 128106595147913) (lf 8560081965106489327636) (lf 128106595147913) (lf 128106595147913)) (lf 13503521126143666995278) (lf 810737553325326360)) (node (node (lf 92919941079177) (lf 9298167936022699835476) (lf 92919941079177) (lf 92919941079177)) (node (lf 1080987069898670280) (lf 855781796473192498) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 2089207) (lf 1008916280780783688))) (node (node (node (lf 79791760605869319544422404) (lf 8265096191712208519192) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 16174686381) (lf 97865662087176) (lf 16174686381) (lf 16174686381)) (node (lf 1826975) (lf 6567833617236861780010) (lf 1826975) (lf 1826975)) (lf 3408159)) (node (node (lf 46732801155093) (lf 8855211866882985787432) (lf 46732801155093) (lf 46732801155093)) (node (lf 516127) (lf 1062952875548573708) (lf 516127) (lf 516127)) (node (lf 15638257865) (lf 1540152) (lf 15638257865) (lf 15638257865)) (lf 3440993)) (node (node (lf 15100813471) (lf 8265096207105371308084) (lf 15100813471) (lf 15100813471)) (node (lf 44535388921869) (lf 8707718968091217477652) (lf 44535388921869) (lf 44535388921869)) (lf 1974385) (lf 878294296917508126)) (node (node (lf 15772000427) (lf 9395920908) (lf 15772000427) (lf 15772000427)) (node (lf 9003002018649834406084) (lf 1062953976402378814) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 17114833147) (lf 1144027568137027662)))) (node (node (node (node (lf 1138823) (lf 7379409281792660979736) (lf 1138823) (lf 1138823)) (node (lf 103915728511141) (lf 122607358115888) (lf 103915728511141) (lf 103915728511141)) (node (lf 2023623) (lf 846770199440212004) (lf 2023623) (lf 2023623)) (lf 1139548160517701820)) (node (node (lf 11476885643) (lf 774706002426953758) (lf 11476885643) (lf 11476885643)) (node (lf 64324987412517) (lf 801728703997820940) (lf 64324987412517) (lf 64324987412517)) (node (lf 1876131) (lf 129753781469226) (lf 1876131) (lf 1876131)) (lf 3244337)) (node (node (lf 188423) (lf 9298167911833444024360) (lf 188423) (lf 188423)) (node (lf 1630403) (lf 738678309751390228) (lf 1630403) (lf 1630403)) (node (lf 16846282987) (lf 8707800055974254477374) (lf 16846282987) (lf 16846282987)) (lf 3482023)) (node (node (lf 6641602578041397330052) (lf 9298167929425630068808) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8781650092566125265038) (lf 11007164452) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 16443662515) (lf 1134999476013858856))) (node (node (node (lf 2483134469) (lf 6641602569237720039448) (lf 2483134469) (lf 2483134469)) (node (lf 12819243175) (lf 6051162634893771505672) (lf 12819243175) (lf 12819243175)) (node (lf 1843417) (lf 7674647265562168016932) (lf 1843417) (lf 1843417)) (lf 3187075)) (node (node (lf 5301854223) (lf 7600959365160463040542) (lf 5301854223) (lf 5301854223)) (node (lf 1098981675319574692) (lf 8707601870102859120652) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 7315693605) (lf 1062952877964492848) (lf 7315693605) (lf 7315693605)) (lf 3342661)) (node (node (lf 88520954912905) (lf 954857684640301100) (lf 88520954912905) (lf 88520954912905)) (node (lf 6912794631) (lf 7674584206371291693076) (lf 6912794631) (lf 6912794631)) (lf 139104396091621) (lf 3383707)) (node (node (lf 57728185999399) (lf 1135039055815114828) (lf 57728185999399) (lf 57728185999399)) (node (lf 6510223437) (lf 1062942981286101034) (lf 6510223437) (lf 6510223437)) (lf 16980549861) (lf 1144021519279570988))) (node (node (node (lf 2617319431) (lf 7822320290746845429784) (lf 2617319431) (lf 2617319431)) (node (lf 1071953479747289230) (lf 1098966279136378888) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 9224371956932425629850) (lf 134151425392676) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3277077)) (node (node (lf 1225023082331226120) (lf 9371900839435329765406) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 4228276267) (lf 9002803818478277361676) (lf 4228276267) (lf 4228276267)) (node (lf 16040927463) (lf 8707718984583891894322) (lf 16040927463) (lf 16040927463)) (lf 3539285)) (node (node (lf 1302559) (lf 900818886621462580) (lf 1302559) (lf 1302559)) (node (lf 128107132035209) (lf 801722101290909716) (lf 128107132035209) (lf 128107132035209)) (lf 140203907735783) (lf 927831143637172248)) (node (node (lf 128104447402121) (lf 9372081013107238862932) (lf 128104447402121) (lf 128104447402121)) (node (lf 1745107) (lf 1098976176351641650) (lf 1745107) (lf 1745107)) (lf 16577896681) (lf 1144024269602144328))) (node (node (node (lf 110512261243017) (lf 8855446045267516456984) (lf 110512261243017) (lf 110512261243017)) (node (lf 16174686381) (lf 104462731952136) (lf 16174686381) (lf 16174686381)) (node (lf 193520556818520) (lf 8707655929791062081578) (lf 193520556818520) (lf 193520556818520)) (lf 3522847)) (node (node (lf 99516071190675) (lf 7822230227550390878248) (lf 99516071190675) (lf 99516071190675)) (node (lf 1564831) (lf 8707718963693170966540) (lf 1564831) (lf 1564831)) (node (lf 15638241481) (lf 13959299128) (lf 15638241481) (lf 15638241481)) (lf 3539297)) (node (node (lf 319523) (lf 8855446060660679245876) (lf 319523) (lf 319523)) (node (lf 59928551661581) (lf 8781713109969049321492) (lf 59928551661581) (lf 59928551661581)) (lf 62129856913457) (lf 878300893987373086)) (node (node (lf 26941055131661) (lf 116009483894820) (lf 26941055131661) (lf 26941055131661)) (node (lf 9003002017000365523092) (lf 13154648132) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 17114816747) (lf 1135023667417153620)))) (node (node (node (node (lf 1204363) (lf 8264852997332330070040) (lf 1204363) (lf 1204363)) (node (lf 103915460010125) (lf 14966718512) (lf 103915460010125) (lf 103915460010125)) (node (lf 1777753) (lf 6567833613938326896676) (lf 1777753) (lf 1777753)) (lf 14093884496544902398014)) (node (node (lf 106501) (lf 8855211861385427648542) (lf 106501) (lf 106501)) (node (lf 64325255864341) (lf 882793497290637324) (lf 64325255864341) (lf 64325255864341)) (node (lf 1925315) (lf 8707664940288851722288) (lf 1925315) (lf 1925315)) (lf 3227961)) (node (node (lf 10671546515) (lf 9372080988917983051816) (lf 10671546515) (lf 10671546515)) (node (lf 97926681079912863791333380) (lf 801728704534691860) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15772246187) (lf 130855037943876) (lf 15772246187) (lf 15772246187)) (lf 3309941)) (node (node (lf 8412526040113556504708) (lf 954876376337989708) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 53331750412365) (lf 91270202982438) (lf 53331750412365) (lf 53331750412365)) (lf 2007157) (lf 810742501865848876))) (node (node (node (lf 4630814725) (lf 8855211858086892765208) (lf 4630814725) (lf 4630814725)) (node (lf 16040468623) (lf 76974940848136) (lf 16040468623) (lf 16040468623)) (node (lf 1777817) (lf 936838887815708708) (lf 1777817) (lf 1777817)) (lf 3318163)) (node (node (lf 113810124955783) (lf 9371846796239801221150) (lf 113810124955783) (lf 113810124955783)) (node (lf 4228325427) (lf 6494019602851450667020) (lf 4228325427) (lf 4228325427)) (node (lf 16443580645) (lf 9002866888664269963312) (lf 16443580645) (lf 16443580645)) (lf 3342667)) (node (node (lf 972861642219094152) (lf 1144008871808434220) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 8486430125394151096454) (lf 6494019607249497178132) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1135039063399416036) (lf 3506559)) (node (node (lf 57727649128485) (lf 9371900865823608832078) (lf 57727649128485) (lf 57727649128485)) (node (lf 7583965257) (lf 96767761121328) (lf 7583965257) (lf 7583965257)) (lf 16443547829) (lf 1008905283517022260))) (node (node (node (lf 13355786375) (lf 954846689524023320) (lf 13355786375) (lf 13355786375)) (node (lf 1450033) (lf 747672308692598792) (lf 1450033) (lf 1450033)) (node (lf 138553499295956) (lf 96768163708966) (lf 138553499295956) (lf 138553499295956)) (lf 3424537)) (node (node (lf 10134659219) (lf 9298239963929923944478) (lf 10134659219) (lf 10134659219)) (node (lf 172631513251882) (lf 8707664920497642422284) (lf 172631513251882) (lf 172631513251882)) (node (lf 1908841) (lf 114361155321906) (lf 1908841) (lf 1908841)) (lf 3359067)) (node (node (lf 10551960982613777367054) (lf 954862082686812212) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8560262138234951729288) (lf 8707664924895688933396) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 17114734831) (lf 1008895936929988632)) (node (node (lf 128104984289417) (lf 9372081028500401651824) (lf 128104984289417) (lf 128104984289417)) (node (lf 1744981) (lf 114359947362360) (lf 1744981) (lf 1744981)) (lf 135256306680024) (lf 123158389325900))) (node (node (node (lf 900812294652502150) (lf 9372026936926361485336) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 417811) (lf 6272559594774731063308) (lf 417811) (lf 417811)) (node (lf 1013431976714764496) (lf 7010564482205951082538) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3309861)) (node (node (lf 117110136283269) (lf 900812289551695912) (lf 117110136283269) (lf 117110136283269)) (node (lf 12819341489) (lf 130851279847436) (lf 12819341489) (lf 12819341489)) (node (lf 132506789159081) (lf 1071986461069115448) (lf 132506789159081) (lf 132506789159081)) (lf 3211625)) (node (node (lf 1368227) (lf 9372026952319524274228) (lf 1368227) (lf 1368227)) (node (lf 1695823) (lf 747687708834709540) (lf 1695823) (lf 1695823)) (lf 13577312604388730732592) (lf 954852741804097566)) (node (node (lf 59926403964941) (lf 122609506451536) (lf 59926403964941) (lf 59926403964941)) (node (lf 729111) (lf 15570567272) (lf 729111) (lf 729111)) (lf 208915598884980) (lf 1135030259721961507))))) (node (node (node (node (node (lf 90119) (lf 1144037463741677664) (lf 90119) (lf 90119)) (node (lf 103915728511147) (lf 1004407181514620964) (lf 103915728511147) (lf 103915728511147)) (node (lf 103367511432038938879508502) (lf 747687701855387684) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 139105067180221)) (node (node (lf 5033517067) (lf 756691603917439006) (lf 5033517067) (lf 5033517067)) (node (lf 1089970077883973778) (lf 8707529812508821061644) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 876647) (lf 1098971775351849002) (lf 876647) (lf 876647)) (lf 3309863)) (node (node (lf 954862087049461892) (lf 1080956277062467624) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12752224432) (lf 765699907113009166) (lf 12752224432) (lf 12752224432)) (node (lf 7315742763) (lf 12752224318) (lf 7315742763) (lf 7315742763)) (lf 3195245)) (node (node (lf 88255274378863047984037892) (lf 1080973869248512072) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 100948774286038799349235726) (lf 103365100175396) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 132507057856721) (lf 1134996726899245086))) (node (node (node (lf 7158066364012550996100) (lf 6641584554839210524696) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8707655931444491223180) (lf 129757338239032) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6510288921) (lf 8560081973902582349860) (lf 6510288921) (lf 6510288921)) (lf 140204578824383)) (node (node (lf 94567463469188) (lf 7600869293167915466782) (lf 94567463469188) (lf 94567463469188)) (node (lf 134702322573477) (lf 10738565132) (lf 134702322573477) (lf 134702322573477)) (node (lf 1876069) (lf 936845484885475376) (lf 1876069) (lf 1876069)) (lf 3522875)) (node (node (lf 10330428896601853558792) (lf 9371756731943835041836) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 954873085387358340) (lf 1062937482922655764) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 62129722466349) (lf 134156257230956) (lf 62129722466349) (lf 62129722466349)) (lf 3375485)) (node (node (lf 26940786663461) (lf 1008922871206674508) (lf 26940786663461) (lf 26940786663461)) (node (lf 62128917192783) (lf 11141382182) (lf 62128917192783) (lf 62128917192783)) (lf 13724904574675183108148) (lf 954857689941966892))) (node (node (node (lf 10000375941) (lf 7600869289869380583448) (lf 10000375941) (lf 10000375941)) (node (lf 16040419471) (lf 747685508200841224) (lf 16040419471) (lf 16040419471)) (node (lf 2056413) (lf 936852087592583204) (lf 2056413) (lf 2056413)) (lf 3375377)) (node (node (lf 3288457225) (lf 1144001175227039774) (lf 3288457225) (lf 3288457225)) (node (lf 4228276263) (lf 8707628891700623392780) (lf 4228276263) (lf 4228276263)) (node (lf 15906676901) (lf 134152230699056) (lf 15906676901) (lf 15906676901)) (lf 3408207)) (node (node (lf 86871821664394) (lf 9298113870836938735660) (lf 86871821664394) (lf 86871821664394)) (node (lf 99135164195684672269221896) (lf 6567833605142233874452) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 1135039063399366828) (lf 878294296514854936)) (node (node (lf 57727649128457) (lf 9372026966613175435342) (lf 57727649128457) (lf 57727649128457)) (node (lf 123159329751240) (lf 1098975076840013872) (lf 123159329751240) (lf 123159329751240)) (lf 2023543) (lf 1144021519816441908))) (node (node (node (lf 4899151881) (lf 8855364980474223640600) (lf 4899151881) (lf 4899151881)) (node (lf 1369155862660481064) (lf 7010555456314998652936) (lf 1369155862660481064) (lf 1369155862660481064)) (node (lf 1843423) (lf 8707718977986822127654) (lf 1843423) (lf 1843423)) (lf 3490077)) (node (node (lf 5704425491) (lf 774711499985092648) (lf 5704425491) (lf 5704425491)) (node (lf 139100905971885) (lf 9395699724) (lf 139100905971885) (lf 139100905971885)) (node (lf 13282160193960348811304) (lf 129754318340146) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3318163)) (node (node (lf 8191210140077751713934) (lf 8855364995867386429492) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 99740291179273090748661770) (lf 1098959680723943444) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 17114718439) (lf 1135014318682636312)) (node (node (lf 1400875) (lf 122604942196748) (lf 1400875) (lf 1400875)) (node (lf 12544308436063486623764) (lf 107764757299268) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 8389615731) (lf 1008919579315667022)))) (node (node (node (node (lf 1204357) (lf 6198817661073102192664) (lf 1204357) (lf 1204357)) (node (lf 103915460059277) (lf 122606955462698) (lf 103915460059277) (lf 103915460059277)) (node (lf 1777815) (lf 6494019616045590200356) (lf 1777815) (lf 1777815)) (lf 1139548161054703836)) (node (node (lf 13624254603) (lf 9371702681051725103134) (lf 13624254603) (lf 13624254603)) (node (lf 31339638579221) (lf 747685508469276684) (lf 31339638579221) (lf 31339638579221)) (node (lf 1925349) (lf 12617859114) (lf 1925349) (lf 1925349)) (lf 3326251)) (node (node (lf 204823) (lf 8265096200508301541416) (lf 204823) (lf 204823)) (node (lf 565315) (lf 10738581518) (lf 565315) (lf 565315)) (node (lf 16846266603) (lf 15839232108) (lf 16846266603) (lf 16846266603)) (lf 3342703)) (node (node (lf 99517413499013) (lf 9371873840927309676616) (lf 99517413499013) (lf 99517413499013)) (node (lf 8781650092566125297862) (lf 1062939682751217700) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1085498367650955440) (lf 878296496611885096))) (node (node (node (lf 2483101701) (lf 8264898033328603856920) (lf 2483101701) (lf 2483101701)) (node (lf 11879669927) (lf 14966833214) (lf 11879669927) (lf 11879669927)) (node (lf 1777877) (lf 801730897383931940) (lf 1777877) (lf 1777877)) (lf 1148553160883421374)) (node (node (lf 94567463469188) (lf 9297969747952281223198) (lf 94567463469188) (lf 94567463469188)) (node (lf 134702859460757) (lf 738667308461096972) (lf 134702859460757) (lf 134702859460757)) (node (lf 7047258149) (lf 1098975073886732336) (lf 7047258149) (lf 7047258149)) (lf 3195205)) (node (node (lf 10330573028832560971784) (lf 9298059827641410191404) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1630279) (lf 6493992585651732906004) (lf 1630279) (lf 1630279)) (lf 139104396091627) (lf 3506557)) (node (node (lf 26940786663433) (lf 1080987063388209228) (lf 26940786663433) (lf 26940786663433)) (node (lf 62127843418185) (lf 103365502828586) (lf 62127843418185) (lf 62127843418185)) (lf 16443662549) (lf 1080971124496269356))) (node (node (node (lf 13221666949) (lf 9297969744653746339864) (lf 13221666949) (lf 13221666949)) (node (lf 16040583311) (lf 855771899257929736) (lf 16040583311) (lf 16040583311)) (node (lf 1728667) (lf 104464611000356) (lf 1728667) (lf 1728667)) (lf 3522833)) (node (node (lf 1225023080049508360) (lf 8265096195010743402526) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 3825541145) (lf 846773496364531724) (lf 3825541145) (lf 3825541145)) (node (lf 7449944167) (lf 1098976173398360114) (lf 7449944167) (lf 7449944167)) (lf 3391829)) (node (node (lf 2326540) (lf 9371954890327439704108) (lf 2326540) (lf 2326540)) (node (lf 128107132035269) (lf 8707655917696434176020) (lf 128107132035269) (lf 128107132035269)) (lf 140203907735787) (lf 900809545872900120)) (node (node (lf 128104447402149) (lf 9371954912317672259668) (lf 128104447402149) (lf 128104447402149)) (node (lf 131956429430984) (lf 936846589766008882) (lf 131956429430984) (lf 131956429430984)) (lf 2023655) (lf 1080973872671359048))) (node (node (node (lf 92919001325703) (lf 8855392002071987912728) (lf 92919001325703) (lf 92919001325703)) (node (lf 1450153) (lf 1044909887320424456) (lf 1450153) (lf 1450153)) (node (lf 1843297) (lf 792726996664057898) (lf 1843297) (lf 1843297)) (lf 3440927)) (node (node (lf 5704425477) (lf 9297933724652820332584) (lf 5704425477) (lf 5704425477)) (node (lf 1040447) (lf 12617613324) (lf 1040447) (lf 1040447)) (node (lf 15638257833) (lf 1062953972912341048) (lf 15638257833) (lf 15638257833)) (lf 3473761)) (node (node (lf 15100813465) (lf 8855392017465150701620) (lf 15100813465) (lf 15100813465)) (node (lf 42336231399437) (lf 104463537258516) (lf 42336231399437) (lf 42336231399437)) (lf 62129856946281) (lf 774708756708950046)) (node (node (lf 1053936882281627786) (lf 116009215361044) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8117540287063797563540) (lf 1098982773421408318) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 16980599027) (lf 1008922875703066708)))) (node (node (node (node (lf 1204359) (lf 711652309108768792) (lf 1204359) (lf 1204359)) (node (lf 97318390243469) (lf 950363986791481392) (lf 97318390243469) (lf 97318390243469)) (node (lf 1630359) (lf 7010528450110397169700) (lf 1630359) (lf 1630359)) (lf 1139544861982818492)) (node (node (lf 13624500363) (lf 7600833264370896437278) (lf 13624500363) (lf 13624500363)) (node (lf 64324987412501) (lf 87970325921804) (lf 64324987412501) (lf 64324987412501)) (node (lf 1892547) (lf 801737494453698608) (lf 1892547) (lf 1892547)) (lf 3408183)) (node (node (lf 10268893331) (lf 9371954888128416448552) (lf 10268893331) (lf 10268893331)) (node (lf 1663171) (lf 747685509006147604) (lf 1663171) (lf 1663171)) (node (lf 16040943819) (lf 114361960628286) (lf 16040943819) (lf 16040943819)) (lf 3178869)) (node (node (lf 8412526040113757855906) (lf 9371954905720602493000) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8781650092016033906830) (lf 765703206855852070) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16577880243) (lf 1135014319756378152))) (node (node (node (lf 4630618117) (lf 774702703892070424) (lf 4630618117) (lf 4630618117)) (node (lf 11879637135) (lf 6493884492663606050824) (lf 11879637135) (lf 11879637135)) (node (lf 15101272217) (lf 8707664933691781955620) (lf 15101272217) (lf 15101272217)) (lf 3227907)) (node (node (lf 10671480971) (lf 8265042151815214858270) (lf 10671480971) (lf 10671480971)) (node (lf 1098981675319574676) (lf 9002749775282748817420) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 7852564549) (lf 12617908272) (lf 7852564549) (lf 7852564549)) (lf 3408201)) (node (node (lf 720660063086346376) (lf 1008900880974053420) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 13893181639) (lf 9002749779680795328532) (lf 13893181639) (lf 13893181639)) (lf 132507057823917) (lf 3408255)) (node (node (lf 57727112241161) (lf 1144046255204073548) (lf 57727112241161) (lf 57727112241161)) (node (lf 7583965261) (lf 1098971778305130538) (lf 7583965261) (lf 7583965261)) (lf 16980549845) (lf 107214463926324))) (node (node (node (lf 2617368583) (lf 8855337958876459368472) (lf 2617368583) (lf 2617368583)) (node (lf 1071961176731369614) (lf 10738532360) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 15101305045) (lf 792724797640802342) (lf 15101305045) (lf 15101305045)) (lf 3293461)) (node (node (lf 1225023082331209736) (lf 8855446048566051340318) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 8254906411) (lf 96766418878476) (lf 8254906411) (lf 8254906411)) (node (lf 16577798375) (lf 9002866889763781591090) (lf 16577798375) (lf 16577798375)) (lf 3359063)) (node (node (lf 1288081172555022350) (lf 8855337974269622157364) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 8560262142083443769540) (lf 846774596413046804) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 132507192058063) (lf 927848735823216664)) (node (node (lf 97318121808009) (lf 9298240000213807661152) (lf 97318121808009) (lf 97318121808009)) (node (lf 1728707) (lf 11946688562) (lf 1728707) (lf 1728707)) (lf 135256306680024) (lf 113262784528460))) (node (node (node (lf 756688309476966532) (lf 9298167903037351002136) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 16174686377) (lf 114358336749576) (lf 16174686377) (lf 16174686377)) (node (lf 193520556818512) (lf 96768432144426) (lf 193520556818512) (lf 193520556818512)) (lf 3178789)) (node (node (lf 117108257235091) (lf 8264952085320225423400) (lf 117108257235091) (lf 117108257235091)) (node (lf 2089151) (lf 104463000387596) (lf 2089151) (lf 2089151)) (node (lf 15638241449) (lf 1062977062656868408) (lf 15638241449) (lf 15638241449)) (lf 3195235)) (node (node (lf 352291) (lf 9298167918430513791028) (lf 352291) (lf 352291)) (node (lf 12248998395249496195084) (lf 9003074038853966594068) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 62129722695729) (lf 89620801486878)) (node (node (lf 59926672416811) (lf 122606553661476) (lf 59926672416811) (lf 59926672416811)) (node (lf 729171) (lf 13959954512) (lf 729171) (lf 729171)) (lf 1144052860663513322) (lf 1144030864524427348)))) (node (node (node (node (lf 1335435) (lf 8855148807692109463576) (lf 1335435) (lf 1335435)) (node (lf 130304812884133) (lf 855781791305809970) (lf 130304812884133) (lf 130304812884133)) (node (lf 6510288981) (lf 792723698129174564) (lf 6510288981) (lf 6510288981)) (lf 14093884496544365527102)) (node (node (lf 368653) (lf 9297933719155262193694) (lf 368653) (lf 368653)) (node (lf 64324987297813) (lf 936836692819181580) (lf 64324987297813) (lf 64324987297813)) (node (lf 1925283) (lf 8781451916583824146480) (lf 1925283) (lf 1925283)) (lf 3359035)) (node (node (lf 10671546503) (lf 810742496027377708) (lf 10671546503) (lf 10671546503)) (node (lf 97926681115941660810297348) (lf 87970862792724) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1941613) (lf 130855843250256) (lf 1941613) (lf 1941613)) (lf 3252619)) (node (node (lf 10847144904496058220550) (lf 1008919572671742028) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5436465229) (lf 855775199403425830) (lf 5436465229) (lf 5436465229)) (lf 68727329415253) (lf 878300894926897196))) (node (node (node (lf 9463472261) (lf 9297933715856727310360) (lf 9463472261) (lf 9463472261)) (node (lf 12819194023) (lf 720654014831771656) (lf 12819194023) (lf 12819194023)) (node (lf 680011) (lf 1044925280483213348) (lf 680011) (lf 680011)) (lf 3178761)) (node (node (lf 13892837519) (lf 927828389892030494) (lf 13892837519) (lf 13892837519)) (node (lf 3825623079) (lf 6567806579146423091212) (lf 3825623079) (lf 3825623079)) (node (lf 15638241477) (lf 104465416306736) (lf 15638241477) (lf 15638241477)) (lf 3375437)) (node (node (lf 972865490711134344) (lf 9298086849239174463532) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1646665) (lf 6567806583544469602324) (lf 1646665) (lf 1646665)) (lf 9298240007368016167084) (lf 3539327)) (node (node (lf 31338833158153) (lf 8855446074954330406990) (lf 31338833158153) (lf 31338833158153)) (node (lf 7584096337) (lf 855780696961564720) (lf 7584096337) (lf 7584096337)) (lf 16443416757) (lf 1008913530995081268))) (node (node (node (lf 10134610055) (lf 1008889885857775640) (lf 10134610055) (lf 10134610055)) (node (lf 3288703017) (lf 8560036922513145774088) (lf 3288703017) (lf 3288703017)) (node (lf 794719) (lf 936839987327336486) (lf 794719) (lf 794719)) (lf 3375389)) (node (node (lf 10403094675) (lf 9372026940224896368670) (lf 10403094675) (lf 10403094675)) (node (lf 1414197357364789290) (lf 97865930522636) (lf 1414197357364789290) (lf 1414197357364789290)) (node (lf 13282160193960349040712) (lf 8707908135768241799218) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3391835)) (node (node (lf 8191075032088930599054) (lf 1008905279020564532) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8560262142083443769480) (lf 9002812830075578630164) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 16175194319) (lf 1008913529116033048)) (node (node (lf 792726454291169416) (lf 87970326142988) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 64327403610181) (lf 127554087092280) (lf 64327403610181) (lf 64327403610181)) (lf 16510681304) (lf 131954482479180))) (node (node (node (lf 900812294652502148) (lf 9372080980121890029592) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 133602810945683) (lf 6493920523659648335884) (lf 133602810945683) (lf 133602810945683)) (node (lf 1013431976714764448) (lf 8707664936990316838954) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3326245)) (node (node (lf 810731505810817156) (lf 7822320299542938452008) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12819341473) (lf 134149814779916) (lf 12819341473) (lf 12819341473)) (node (lf 15638012073) (lf 1099008059235991608) (lf 15638012073) (lf 15638012073)) (lf 3228009)) (node (node (lf 1400995) (lf 9372080995515052818484) (lf 1400995) (lf 1400995)) (node (lf 61028331806791) (lf 765702107344224292) (lf 61028331806791) (lf 61028331806791)) (lf 132507192107241) (lf 954870333990141982)) (node (node (lf 26941055082509) (lf 129757338665068) (lf 26941055082509) (lf 26941055082509)) (node (lf 680007) (lf 15839002732) (lf 680007) (lf 680007)) (lf 208915598884972) (lf 1135030262339436640))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1135039058432458864) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 103915460059301) (lf 1062965521542905892) (lf 103915460059301) (lf 103915460059301)) (node (lf 1827033) (lf 7674593222366639472676) (lf 1827033) (lf 1827033)) (lf 139104664527037)) (node (node (lf 9597722763) (lf 7822176178857304195102) (lf 9597722763) (lf 9597722763)) (node (lf 133052920774802) (lf 9002677717688710758412) (lf 133052920774802) (lf 133052920774802)) (node (lf 942183) (lf 11408965674) (lf 942183) (lf 942183)) (lf 3326247)) (node (node (lf 954862087250813060) (lf 1134999473396219944) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12752224416) (lf 792721504877281294) (lf 12752224416) (lf 12752224416)) (node (lf 7449960491) (lf 13154877508) (lf 7449960491) (lf 7449960491)) (lf 3244397)) (node (node (lf 88255274414894044026257412) (lf 1135017065582264392) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 100949364644900102929465358) (lf 855774099891798052) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 132507057856689) (lf 1135014319085289502))) (node (node (node (lf 1089541) (lf 7379454317788934766616) (lf 1089541) (lf 1089541)) (node (lf 8707709976289488486540) (lf 1728568) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5973286937) (lf 8707655926492527198244) (lf 5973286937) (lf 5973286937)) (lf 1148555360443678942)) (node (node (lf 9463480452) (lf 7822230222052832739358) (lf 9463480452) (lf 9463480452)) (node (lf 134702322573461) (lf 6272631652368769122316) (lf 134702322573461) (lf 134702322573461)) (node (lf 7315726437) (lf 1044931877552980016) (lf 7315726437) (lf 7315726437)) (lf 3350935)) (node (node (lf 10330573011789929414664) (lf 900814488574951468) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1026930679425286276) (lf 1071944682177413140) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 68726792233005) (lf 3391869)) (node (node (lf 31338833174565) (lf 1080980466318344268) (lf 31338833174565) (lf 31338833174565)) (node (lf 6510223439) (lf 792727003643379754) (lf 6510223439) (lf 6510223439)) (lf 112434676543674628493180980) (lf 954870334929666092))) (node (node (node (lf 11074117765) (lf 7822230218754297856024) (lf 11074117765) (lf 11074117765)) (node (lf 12819161231) (lf 765699906710355976) (lf 12819161231) (lf 12819161231)) (node (lf 1810587) (lf 1062952877159186468) (lf 1810587) (lf 1810587)) (lf 3408145)) (node (node (lf 5436219407) (lf 7822347315643144585246) (lf 5436219407) (lf 5436219407)) (node (lf 11437512784544570687510) (lf 93467883945996) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 16443547845) (lf 855781789896474674) (lf 16443547845) (lf 16443547845)) (lf 3457359)) (node (node (lf 19059081228) (lf 9371900847131911159852) (lf 19059081228) (lf 19059081228)) (node (lf 99135754527527676485877768) (lf 792714902036152340) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 1957999) (lf 774708756306296856)) (node (node (lf 57728185999369) (lf 9372081009808703979598) (lf 57728185999369) (lf 57728185999369)) (node (lf 131955422773448) (lf 11812470832) (lf 131955422773448) (lf 131955422773448)) (lf 1040503) (lf 109964249628744))) (node (node (node (lf 4899282953) (lf 9298086838244058185752) (lf 4899282953) (lf 4899282953)) (node (lf 11879686313) (lf 8560081958509419560968) (lf 11879686313) (lf 11879686313)) (node (lf 1827023) (lf 104464745218086) (lf 1827023) (lf 1827023)) (lf 3522845)) (node (node (lf 3556974613) (lf 7822194198753371848744) (lf 3556974613) (lf 3556974613)) (node (lf 138551150149804) (lf 855787292689154060) (lf 138551150149804) (lf 138551150149804)) (node (lf 13282160193960214593576) (lf 134152364916786) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3375457)) (node (node (lf 10805829785) (lf 9298086853637220974644) (lf 10805829785) (lf 10805829785)) (node (lf 15772278987) (lf 9932570644) (lf 15772278987) (lf 15772278987)) (lf 17114718415) (lf 1144021517937393688)) (node (node (lf 10994736873683535806474) (lf 950363984375562252) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 134705007206549) (lf 129754989854828) (lf 134705007206549) (lf 134705007206549)) (lf 1024123) (lf 1080977173353726030)))) (node (node (node (node (lf 1335429) (lf 6346391613663047041048) (lf 1335429) (lf 1335429)) (node (lf 130304812884139) (lf 14161362986) (lf 130304812884139) (lf 130304812884139)) (node (lf 2023647) (lf 6567806592340562624548) (lf 2023647) (lf 2023647)) (lf 1139548161054703804)) (node (node (lf 10403045515) (lf 6641602572536254922782) (lf 10403045515) (lf 10403045515)) (node (lf 64325255864371) (lf 765699906978791436) (lf 64325255864371) (lf 64325255864371)) (node (lf 1990885) (lf 8707718980185845383210) (lf 1990885) (lf 1990885)) (lf 3178801)) (node (node (lf 188435) (lf 9371900844932887904296) (lf 188435) (lf 188435)) (node (lf 614467) (lf 96766553096206) (lf 614467) (lf 614467)) (node (lf 15906726091) (lf 15973449838) (lf 15906726091) (lf 15906726091)) (lf 3375473)) (node (node (lf 125906229502117) (lf 8265096218100487585864) (lf 125906229502117) (lf 125906229502117)) (node (lf 8191291231262545068174) (lf 1071946882005975076) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1085497268139327664) (lf 1008913530189774888))) (node (node (node (lf 4630585349) (lf 9297915701458217795608) (lf 4630585349) (lf 4630585349)) (node (lf 11879669903) (lf 13959323728) (lf 11879669903) (lf 11879669903)) (node (lf 14564368537) (lf 846774597486788644) (lf 14564368537) (lf 14564368537)) (lf 9408965512754617893054)) (node (node (lf 11543879812) (lf 9371756724247253647390) (lf 11543879812) (lf 11543879812)) (node (lf 134702322458773) (lf 846766899294666764) (lf 134702322458773) (lf 134702322458773)) (node (lf 7852630117) (lf 11811618864) (lf 7852630117) (lf 7852630117)) (lf 3260741)) (node (node (lf 88520954929301) (lf 9371846803936382615596) (lf 88520954929301) (lf 88520954929301)) (node (lf 5302198343) (lf 6567779561946705330196) (lf 5302198343) (lf 5302198343)) (lf 132507057873069) (lf 3539325)) (node (node (lf 57727649128487) (lf 1135030259721961548) (lf 57727649128487) (lf 57727649128487)) (node (lf 5436448841) (lf 882798996190953514) (lf 5436448841) (lf 5436448841)) (lf 16443662517) (lf 1135014320024813612))) (node (node (node (lf 13221798021) (lf 9371756720948718764056) (lf 13221798021) (lf 13221798021)) (node (lf 855780697633505422) (lf 1044923083607834632) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 2056395) (lf 9003074047650059616292) (lf 2056395) (lf 2056395)) (lf 3424531)) (node (node (lf 10035389090457404407816) (lf 8855392005370522796062) (lf 10035389090457404407816) (lf 10035389090457404407816)) (node (lf 31339638497305) (lf 7010555458514021908492) (lf 31339638497305) (lf 31339638497305)) (node (lf 7047274535) (lf 11945836594) (lf 7047274535) (lf 7047274535)) (lf 3424597)) (node (node (lf 19059081228) (lf 9298239971626505338924) (lf 19059081228) (lf 19059081228)) (node (lf 114912455598217) (lf 8781442893991406600212) (lf 114912455598217) (lf 114912455598217)) (lf 132507192090831) (lf 900827138058944536)) (node (node (lf 97318121824393) (lf 9298239993616737894484) (lf 97318121824393) (lf 97318121824393)) (node (lf 696403) (lf 1044932980823097394) (lf 696403) (lf 696403)) (lf 17114783987) (lf 1080973874818842696))) (node (node (node (lf 92919001325701) (lf 9298113859841822457880) (lf 92919001325701) (lf 92919001325701)) (node (lf 1974449) (lf 9127264264) (lf 1974449) (lf 1974449)) (node (lf 1585320401457315920) (lf 846773498377797674) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3473695)) (node (node (lf 5704687637) (lf 9371720700947792756776) (lf 5704687637) (lf 5704687637)) (node (lf 8523341855) (lf 7231979437793722482700) (lf 8523341855) (lf 8523341855)) (node (lf 16175145189) (lf 12751192120) (lf 16175145189) (lf 16175145189)) (lf 3490145)) (node (node (lf 123156108132504) (lf 9298113875234985246772) (lf 123156108132504) (lf 123156108132504)) (node (lf 59928820162629) (lf 8707908119275567382548) (lf 59928820162629) (lf 59928820162629)) (lf 62129856946257) (lf 878296495940796446)) (node (node (lf 1417261) (lf 87970863112212) (lf 1417261) (lf 1417261)) (node (lf 9003002018649834406036) (lf 12751994942) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16980599019) (lf 1008922877850550356)))) (node (node (node (node (lf 1335431) (lf 7600770210677578252312) (lf 1335431) (lf 1335431)) (node (lf 130304007577765) (lf 1004407182319927344) (lf 130304007577765) (lf 130304007577765)) (node (lf 2023575) (lf 8707628904894762926116) (lf 2023575) (lf 2023575)) (lf 2089087)) (node (node (lf 1155085) (lf 7822194193255813709854) (lf 1155085) (lf 1155085)) (node (lf 31339638464533) (lf 103364831576076) (lf 31339638464533) (lf 31339638464533)) (node (lf 1892515) (lf 7010564485504485965872) (lf 1892515) (lf 1892515)) (lf 3424567)) (node (node (lf 10671562903) (lf 9298239969427482083368) (lf 10671562903) (lf 10671562903)) (node (lf 1613893) (lf 765699907515662356) (lf 1613893) (lf 1613893)) (node (lf 16040943787) (lf 129755123646526) (lf 16040943787) (lf 16040943787)) (lf 3195253)) (node (node (lf 8412490009117514285188) (lf 9372026963314640552008) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1712209) (lf 792724804620124198) (lf 1712209) (lf 1712209)) (lf 16846315699) (lf 1144006675268616232))) (node (node (node (lf 2483200005) (lf 7822194189957278826520) (lf 2483200005) (lf 2483200005)) (node (lf 16040468647) (lf 630578718380752904) (lf 16040468647) (lf 16040468647)) (node (lf 1777865) (lf 9002812838871671652388) (lf 1777865) (lf 1777865)) (lf 3252619)) (node (node (lf 113810124955787) (lf 8855337962174994251806) (lf 113810124955787) (lf 113810124955787)) (node (lf 1098977826827436180) (lf 90169349013516) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 6778560549) (lf 7231979457584931782704) (lf 6778560549) (lf 6778560549)) (lf 3424585)) (node (node (lf 7969714099905612644488) (lf 1080958476085723180) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 15503794375) (lf 90169885884436) (lf 15503794375) (lf 15503794375)) (lf 139104396091565) (lf 3441023)) (node (node (lf 31339370061861) (lf 1144052852273938508) (lf 31339370061861) (lf 31339370061861)) (node (lf 62128917192777) (lf 11409817642) (lf 62128917192777) (lf 62128917192777)) (lf 16980549813) (lf 927848737702264884))) (node (node (node (lf 9597689991) (lf 9298059816646293913624) (lf 9597689991) (lf 9597689991)) (node (lf 1071961176731336846) (lf 90169080578056) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 16980386013) (lf 7674638259462424887334) (lf 16980386013) (lf 16980386013)) (lf 3375385)) (node (node (lf 3422724115) (lf 9298167906335885885470) (lf 3422724115) (lf 3422724115)) (node (lf 172631513350194) (lf 846774595876175884) (lf 172631513350194) (lf 172631513350194)) (node (lf 15638257863) (lf 104465550524466) (lf 15638257863) (lf 15638257863)) (lf 3424599)) (node (node (lf 1288081174635470870) (lf 9371846808334429126708) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 7969930299079227113608) (lf 7010564470111323176980) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 16175194343) (lf 954852741401444376)) (node (node (lf 128104984289445) (lf 9372026976508780085344) (lf 128104984289445) (lf 128104984289445)) (node (lf 1990867) (lf 12617777208) (lf 1990867) (lf 1990867)) (lf 16510779624) (lf 116559171977292))) (node (node (node (lf 900803497552822404) (lf 9371954879332323426328) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1466419) (lf 78074720927756) (lf 1466419) (lf 1466419)) (node (lf 123709890896033) (lf 801734195918815274) (lf 123709890896033) (lf 123709890896033)) (lf 3195173)) (node (node (lf 99516071190661) (lf 9297969753449839362088) (lf 99516071190661) (lf 99516071190661)) (node (lf 17114325151) (lf 114358605185036) (lf 17114325151) (lf 17114325151)) (node (lf 16175145161) (lf 1071984262045827128) (lf 16175145161) (lf 16175145161)) (lf 3228003)) (node (node (lf 417827) (lf 9371954894725486215220) (lf 417827) (lf 417827)) (node (lf 12249124497688531386380) (lf 129752305074196) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 62129722499121) (lf 107212987531294)) (node (node (lf 24741897609229) (lf 122607358967856) (lf 24741897609229) (lf 24741897609229)) (node (lf 729159) (lf 1062977066146562152) (lf 729159) (lf 729159)) (lf 2072701) (lf 1144030866671910996)))) (node (node (node (node (lf 1597579) (lf 9297870665461944008728) (lf 1597579) (lf 1597579)) (node (lf 130303739076749) (lf 1062972119552196658) (lf 130303739076749) (lf 130303739076749)) (node (lf 5973385289) (lf 846773497975144484) (lf 5973385289) (lf 5973385289)) (lf 14093884494345342271550)) (node (node (lf 630797) (lf 9371720695450234617886) (lf 630797) (lf 630797)) (node (lf 103915996995749) (lf 1044923083876270092) (lf 103915996995749) (lf 103915996995749)) (node (lf 1990851) (lf 9002812845468741419056) (lf 1990851) (lf 1990851)) (lf 3391803)) (node (node (lf 711652314142883974) (lf 7822230229749414133804) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 97926681115943859833552900) (lf 103364831641620) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 68727060930667) (lf 129757942218856) (lf 68727060930667) (lf 68727060930667)) (lf 3449251)) (node (node (lf 15503515783) (lf 1080977167783411788) (lf 15503515783) (lf 15503515783)) (node (lf 53331750412361) (lf 1044926383753330726) (lf 53331750412361) (lf 53331750412361)) (lf 68727329300565) (lf 94568939356204))) (node (node (node (lf 10000343173) (lf 9371720692151699734552) (lf 10000343173) (lf 10000343173)) (node (lf 16040419495) (lf 78074452492296) (lf 16040419495) (lf 16040419495)) (node (lf 1007691) (lf 1062939679261130788) (lf 1007691) (lf 1007691)) (lf 3211529)) (node (node (lf 927828394254614662) (lf 954849988058906654) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 7986421811) (lf 765688906225369100) (lf 7986421811) (lf 7986421811)) (node (lf 15638241445) (lf 127555160834096) (lf 15638241445) (lf 15638241445)) (lf 3391821)) (node (node (lf 972865490711117960) (lf 9371873825534146887724) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 44535120437257) (lf 765693304271880212) (lf 44535120437257) (lf 44535120437257)) (lf 1080994218402152620) (lf 734173610880778264)) (node (node (lf 57728185999397) (lf 9298167932724164952142) (lf 57728185999397) (lf 57728185999397)) (node (lf 123709085573321) (lf 882802294725836848) (lf 123709085573321) (lf 123709085573321)) (lf 139104664330421) (lf 1080962877555081268))) (node (node (node (lf 13355835527) (lf 1080947480969445400) (lf 13355835527) (lf 13355835527)) (node (lf 62125695672361) (lf 91268592222216) (lf 62125695672361) (lf 62125695672361)) (node (lf 778319) (lf 1044926379994841126) (lf 778319) (lf 778319)) (lf 3391773)) (node (node (lf 12013707411) (lf 9372080983420424912926) (lf 12013707411) (lf 12013707411)) (node (lf 12685058221) (lf 855760899175546892) (lf 12685058221) (lf 12685058221)) (node (lf 13282160193960349040680) (lf 8781695112063214223410) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3440987)) (node (node (lf 8191210140627843104918) (lf 1080962874132234292) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8560262142083443753096) (lf 97866467393556) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 140203773485263) (lf 1080953530968047640)) (node (node (lf 1044931881915957412) (lf 950349690724188172) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 64327135043605) (lf 129753110380600) (lf 64327135043605) (lf 64327135043605)) (lf 16376463576) (lf 138551552344140))) (node (node (node (lf 2885787659) (lf 6346436652957855711262) (lf 2885787659) (lf 2885787659)) (node (lf 98968060313746) (lf 6567707499954620760076) (lf 98968060313746) (lf 98968060313746)) (node (lf 1013431976714698912) (lf 9002812842170206535722) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3162407)) (node (node (lf 954846693886673028) (lf 9371846801737359360040) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12819243169) (lf 846758103335731214) (lf 12819243169) (lf 12819243169)) (node (lf 8855486620552901755048) (lf 15838576696) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3309929)) (node (node (lf 1466531) (lf 927851479636213832) (lf 1466531) (lf 1466531)) (node (lf 61028197556295) (lf 792723705108496420) (lf 61028197556295) (lf 61028197556295)) (lf 132507192107217) (lf 1008895937332641822)) (node (node (lf 59926672416805) (lf 950356289404665892) (lf 59926672416805) (lf 59926672416805)) (node (lf 974919) (lf 15973220462) (lf 974919) (lf 974919)) (lf 1711436586065756268) (lf 1135030259721961539))))))
set_option maxRecDepth 524288 in
private def p22344 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x36c40a54e1d85e60c1a70ccdf711de11842e285e905da186a70ac52d0bde1832702c4bf0329361e0a58d870e6123ae2f18e051a59238e70a887f080e37dc47782f10bae118469686690e661b9c70c816d11d2386c47184f711d60ef423a4e1b88460ee42384e199bee23bc2308e1510fe101c21d85d905e234b433487330cba105c09c8e1781c6052a70acdf711de059c709c2ed05e62fba708c45907dd35ce1e98d729c1f370408586f302ae19ce35486729c1b114430846978e3e1a5a705c4251b8204a4704c6eb0cb71c7c32d4e078b9a17242514e05827e370a701c46905ee057c22886289ba337443344e018be617c4251459987ae17c42cc465587a619526ffc3d307dd37f625c853c9bf7025c0a643eb87a60faa377c6f10ddd37de20385cb1bee17626bcc50b0afa35e26fcc0df04fd37de21d842d0866208c4738ded11d137d60a58df39b2a19626f8c10b1b16055a6f7cd39025137b669786e91bd71ca432f8de981d2052a03ec46905f2156c316407b80f6002403e4de788ae18426d0c4ef1b41101e20388e51bcb02ac04f8aec9bc73344624828b19d537862b085650945377e2cd8dd69bbb16bc2dd84a28a9b172c23485ab0b6617ac2a64ddb81d2368e1e78da29bb309e433882d70de21a8a6ebc5e70bf51536313854d0aa6128a6eac45d1a5e1b9c39986691a59374e21d8138880711842014dd18e661b9a201c4730dce1ccc33487310805373e2328dbe9b9b09e416b4dad88420f3c6d64dcb886e13dc2ee436d86da11026e4c6e71b8f1ccc3984dc5818205226e1c4610b8e0bc430d4407880e239c2da85bd05cd370621284729b7f10b422a847c9b7b179c6ddc463022209e417582d70d3e1ca4335815691c311946d2478b8e521c9a395c72b0d9e0f92203c59b080e1e2c47088e89b731b44378872d0bf523864708433079e1e341f28421083e208c471816d1b4a120447288ed078602ac4758541013e148455048e188660f3c07180e9104605b409c81350902105c030839711ca177426d835311c6107c18c83e106930d24366c6cd0d6b1ca435a478b879e166c20e878b07ca03bc47085b711da36de2f38db58bf636ce69f8d2e8f1710743c588ef0d9a1ca4374846108e536c607180e91046369e21d8da6880f0f3c2cd846511d210742038da28d9f1c7c367440788d621fc20884070f1623bc07180e9104604e417e82ef145936be1e7841d07ca139c6974dad87ca04a46d5c6cd0e521962201c1570806186a3c5c5cb08d20f3c2cd878b11da16dc30188e10c5203bc17482f705fa21fc2318da511d210741f28d2d1b531b34394866a9b4b10cc6c9478b879e166c2fb85e705ce0ab42d785bb0f16208c21080e91b470f943c6c6cf0e3e19840a5478b8b961e2c3c6843b0bba36846d288e91b4621fc6d3c167022e04e26d2c46902da120423e813506a6111427f84d30c4d368e231841d0bf611cc69fcd3f0e4d36862e5846909d2128c2f9854d0c4d14561e985b90a2a128a6cfc59b0bf536762d585b30945366e37886709b3334bc6cbcd4102953656394865e9b27115c23e4d91882e17626c7c4690b9618a26c6c5e30bf5362e0a58d898cd2361e399865c9b0b172c6c1c5bd1b0310b42ec4d7f8286057a0c2c03b030935f602280ac9af7022c0524d79897214fa108c511011608440f640af8c0e13042a140ab8156002c0574d77882e04ea153c17f054d11e62838d74881310242058478854f037c15382849aeb02040f34d7388aa0fba6b8c43709fa176a6b7c30d06e60c7a6b6cd5d0ce91ac637286b09ad70c341ef831c8d0719dc34182649a5705fc69545df897613fa2ebc5d70816177a37ec71d0df918c631880069ad3182c302808c8e2f1c5c39186fa8e370c3425a83df063d18ee0bc804b0552066a30ac63b0e35183e30784450c29017e02f841886570c441954d6789a613fa6b2c6af0e331c2c38c45298a52099434187048c7316442d2c6af0c721c642d2470382f2011c10d81928c6714140ba86328d131a2439086aa8d071c8c348463380fe0dcc319454582f21512319c52b0e0618cc34481e68cff1c8433f46378c6e1a0a6b1c53b0a1f143428784529ac3099433f87210d1d356e0bc8d5a9abf0c4402784cb064d195621683f08c7718ec32a4d5d8e421a22383c179009e132c0cb46798e0e146e38e8678830f12cc01b8186812b146c04a81ec850b164c1424d5b8992164c142800d03351bde31b86f70911356634487210e05151613f8281001a123c0cd45418a8212342a24d5782ea01540ce4d558e6619a26a9c4050cda1c7c36b497f9aa625fc4c2839d131525fe1da83a912fd354e1dd83af0746267a6a8c053099e067223cc46508f2189c227838c9a9f1194219847c8727119c1c94d4d8a2a15a21afc14300490d661af840906b1145628a851308a5352e21c813a9a9310e409e44e78dd2139639486cc8907139c24184e49a8f0f8c0a48d458d9e1c7c3304d43829211c46a0c65f1a7f1ca4374437586c60dd21c9c335072534f619a8465077e0e3a52cca5914c606cc5334d3b825634e633487330cad34de30d813f8ce21bc439d4135827e103409a4d35812607b2699c4cd0a0e152a698c5310a72128a697c45d083a11ca696c11102ad11be212846e811b022404684529a57037c1414d2982e20612693c045014d) (q (ReplayFast.packedGroup 6 0x197a6f8c3e309ca1ba42384dab8bc6186a6bac2f90b9d35be17581569aa3131c1934d47886612026a1c11b01c11cce25e83268e5336ac0934723809e132c0cd472186c60e0a38fc65d02951a6631886988e3b10dc27e835b0826176a389c4bd064516b621685ac88df0b34237470d89860c9a385c03f00860fb202dc05b083116b622a84668a2b16b428a415588be0552384c45d1c151c162318df08c730a3c31c4701879e351a37ac45d1a8518ce0fd86328de3117470d4185896e0612372c1731ae91b8e2588d6e8dc306d46a8418782e2061a0acc46302b106760b9819c83cf05d40f3431b861a0c6a18ec30d06390c7e186831e870b117c1c243e5879e0f921f0c3cf07c111d622e84748c37118430d46a988c605520adc46302b51876230861c8c33118430c462188c218821c4c45f07110e0e22f8382870f117c1c3418382e2060a352c6a90d491b5e37886d68ccb1bc433240078e3a001a328c71d0ca11a6e38e869a89131c8c24446ad8e461ab233bc7230ced1b0639187048d7f1c4c360464b8e26192a327c71f0c9d036638f80d88d731ca435c46bb8e521afa353c7330d751a76399869c8c6b1a9c31a46df8d4e1c3236ec6a70e011ace35386b28c831b9432046538e16194a318c7210c611b6e390870889131bd424444418dc6110236cc6df08811b5e37084408d771b6c22046b98dba1102202c6d90809193e36b840486cb1ae41b246358d760d9206cc64f01b1001e31a80069bf304440abc46302ad364e212847188ba11c26c7c01b050535fe08b815e8c3f118430f4d5b88d635fa69ac17f1bf11c6e2348d9288ff00e438d447982ea11e2142c17f05090a961528d5a833705e40cd419982f20662191c31106450ca6188832887b305f469a40e187b203820cac1790329065e0bc8196832705e40c941a182f6068223ec46508fd11ee232847c88cf119423d43f387a60fca1f6c3d307d90fc61e983f0864b0c44192432786220c9a1c7c467071d1206232848086770c4c19d41ed82fa07b21c8c46707210e36233838c872b119c1ca462f88d218ba313c4690c4d18ae234862a850f05fc143428382fe0a0a13fc17f04fd0a060bf828082c711ac0b1415d88d605720afc46b02bd058623581608c5311a4314462d88d218b22e7c5eb1b1d16662e78598842305f4108409582fa02526d0c4db0bad238e2ec85d71c72172447145538be617c42a98da11bba175a0b2c46b02c90cde19b841888df0434212845d025638242374e8189ee175273fc69f0cd538be166810d1b591ad62d086b48cd319a43998e2e9cfb119421b83c30901384622e82cd1c2111ce22e8d9708e51cae2d08da28d6b0f3c39543758da21cb21a2c32f06ea0d1435a86be9cf712fc27f472b8bf603bc3954e798b9617642ee85af1b41370622e8dc08cbf117423941518e52197c0a847278e521c9c2fd4e7788c6042c0ab4e0582f2381273ac5b70bb139ce0718dfe9ce317bc2f684a28d6f1c7c35b4e4d9c9a175a713c72901c6389a333c6a90ccd04966fa81249cdf115c6fb47318e661184398861a9cdb11946c94e6b813e28ea734c45d1cc63702733c50b0a7d399621d85d89cc71b9c730c7330e62397e2f4846105da397a201c5e905de100c1fd83f91a6d397e2e3861a9cbb052c32e87330d3a37362f482ed1b99396e2db85d6953b027c54e43ef885e0fba1f1c3cf07c5396639986691a59395e0718a59885a29626bccd790c1d39562db85b5123d394e0bc82b29ca3172c2ec4e4f81de052a722c2b31c8a0ad26d1c0ef1b45383e2318e0e87df16fc1f74e4d8afa183a725c09f127534b623182f11a5939261e780e307c9391e37487290cbe0532722c04b032d390e0718097029139066ca86468da31bc4368464d8d521932361c7330d8504b60468e22824b04b41fd81249c7f172c2a685d50b32368271dc4691c7529661e98a589c7b027c1ce80d09c77156c31547118e261c426c8c40d1b2138e62e684e90ba938460868e0a8a5b183c29685d894b316d470848ef884223ba1f7c3d308b20fba299cc59038e2962296c5330a5a381a71bc0e7104637cc0944e358bd20bbc69bc4611a6d38ce04f81489c6309bc182487f88ba178c43f4e2f8cba0532716c6650de21cb269bcd3702ad38ae21781389b7f11a46df4e298e52389e32f814a9c4b179c6dc46958d2a1a7e394869e9c4700f40544e1f8ac2385270cc32f0dab1ccc36a84049c2b173c2e884a29bef11941e1843108f51b1e38986c69b7f17ac3144da580ca04aa477c0e9025123b605588eb813e2a92474c46305e223aa473c09f15412396170830a90ff186c6e4847287df03e41f746718bda1842203c5e31b850db66fb88ef08c20db420388e902d621fc1788d2d0ce21bc439d85e91b85238e2778e150945208e073814a880f238c4118df711de118470f887f1b82238c411810b1bee23bc2308e1886db238c4118df711de1184203887f1c4623a42328dbf1b4a239c47683cf01d2108447285e305e234b4334866b0e661ca432e86cb0dba05241b683e29c47238c411840710fe042c6fb88ef1c4311846e08e198dce1ccc33482f102ad36c60328126880f101c2358e1f11d210cc6df85d911ce36c40a5865f0e521cd470c4e1f91c6208c6fb88ef08c2370437387330e62386437487290cbe101c2ec842d11ce) (ReplayFast.packedGroup 6 0x19a476044fb8e3a05ac3848da909f639bc22b842102d63a141cb83c10d962244449889500ca3ada365ce110d951b566fa81268d97115c0b584331d0a36b4369859b1c72175c72884ef0b0a1ec43d98eea89f71d1c230842101d20f3c219876d0b360f943658ef5021a171c71787290daa0db40308065065a13ec4484ef581d210841f28e590d951db60558f471126027c2eb84f909ee0db403d82cd00c628da3a3c4330e8e3cdc44f876d0ede39e23a3c0e91e6e22743a3888e9b5303a40b5889b1b523abc3358d950292027c49b4da982d6226c77a8da9129d3bd6369859b0866394447489508e631cc437341078cca1a8a080c107001a040237ac3b3013e1bd274dc5d709f213dc1b6806308de0ecc493412580c604926d6c89f0eda1dbc7974d6f886e13dc1aa4747821a16846d645538b9618a42a9862c8e131c243a388371ade05ac44b810b0f4a1e9c3098f09128d35be0b58897128a35bc47489469d2b375c6e2c78b0cd5367e3968665104535be0b58897128a10cc2e585e71d8219ac3c58d9f0bb11d1e3a387088da7042c21080e90e520f9436586d31aaa199c6e286a88e8f05ac6b78e95101e1d1c41f87498b8e3bd23a3cd6f1d2a1d243a386129d2b15ac6d480e91d75384607482f10e0936a60b58da90eda1dbc44f861388ae184a6d4c10b084203a422b8e851b52392c49d81490e020c6432e892f1aaa0efc49f86a89b53173c70882e90b36055c6d483e48c2710cc3094d6f9ade20f42b585411d3620d269ccd391a5935be0b58d6f1e8e22742b5854101563a544494f4781d23be677c81491cb2197277cc09f11d224e26b7c0e902d61e340a5889f021a35bc32e478d88661084074878d1e1a0f9272ac66702951c2677c87091ca93c6678c865c9cab250441b8efb0ad6197c37386e91b8e365472a8e5f128d395670888231ca93d1602380a49ccf12e43074e118b9e0bf42eb860f0972183c2f585cb1cce189a384cef91df61c24708883901d235d44a68ebb9b0e397a708cd2f0dce371c6ba8ded1cbe20fa6f8c4db04b615ea384c709107236fe79b88988e1334bc37486eb09ca196c6df880f01d2043470883e50e12049c1b6859b1d7622446f888929b7f34bc3738ded1aaa34b46df85cb107d3d0e05e83949e7b1a340f34ef99e7a1c7444b8941077a20dc6e086e90f161b9c6e389450f4a1e9c77c836d1cbe375c4a3859b0b960bdc31686290bae17cc2f884d31d951c7638e88391a5e1ba46ca814d013e20d27a0c5e30d69122624484e28e3b3bec6f6810d01d2052c6ed86610b36196c36788ef024e0f8c166806100ca0c5c1b6871d12553cf679e883712823cfe1758e0e9e7b3cdc78988389e77052c79ccd411b813cde07482eb0e093cd61e0855d0b193a4e74983889b5b0b2c6d64f338886119a2c3c5870c1d3cc61d98ef09e5f17ac2a685cb0b9e189c17e8e4c82530b2c0944f2d9cb21b9a2c3c5870bad3cae021832a9e530c542294f278b8e0bb443f4f2584ea0c12791c55b0c593c86788865e9e3f0ba41824f098b8e38d2309c5eb0b96173c31382fd1ca2177430985b30b56134c7844f1d89ea175a78dc2f50ace18b278ccd551d813c5e2698e009e2b18a43168e510bba17cc2f884d30976128a6b7cd551add3c4e6978f1185d61b9c6aa8df89b7f34b441f8dbf05d237e2787c04703353c362cd8e509e171304784c50b09453c1e17a86289e0b13f42ee4f038166033249fc0b3127d3c0605986a89d7701840918ebb0e393bfe13683049dfb06e46574efb9df620dc21289409df7108420e88388cfb1acc33e4ef9906e2504778c06308dd158e2b1855f0945050e31386290a8e0ba47788388816f050c05b815c9d7315242f18dc71d72187405882e902c50cee19d84189def03bc5b44ef5822238d2779c5e70d4d3bc6364867302b13bbe32e8d550d863b0e76186a89c7b38f42b883768647131c19144fb89f60f0c1ae46a585ae1a943974e278cbe389c3744eed866a0e32775ce710c193ba61d884751dcf3ac43744ee5887e0dda771c6ef08e93b861b186a69db310ec76c8edf882e04e276ec4f91cb53b6e05981589db310ec76bc4f90bb937c620e83ab063237c2704ce0907c93b560b280b5816a02e401247278bc61c9a769cdd108e13b462f58ecf8b96189a766c5c71b553b2e27a84a29d9310ec09d4ec7882e04f2376c6c70dd93b1608b813c9d8710041c24ec185d637e275fc38908021aa275ec33507913aee18b83e29d73371c36185e30a9218641ff83889d6f027c18c83449d6b01640ef4eb388260e52758c09f02a10d2618c834907c53abe1778e769d5b01241934eab8e16078a0aac10b0166049c32d81549d53105c0af4ea789f2175a752c32f01663a940aa47298e520f92752c6b7068d3a8e07585a107c93a862da83ea9d3f0ddc74ec6bf0cc53a6e0558e958a423a5274cc0771d2f005407e4e95813e2be2749c6c70cdd39262cd8e488a9f10fc30c436789460d9c2a7838c9d23140c25384e10a561b0437d4e8f807e01da366c01b01f90f8636683e082ab19b40aa4dc385e23a1c6e14e738b3639ca244c4890df50c9602183249d1b10340b24e8b8982176a056c08701593a2622b8e849d0f1cec6cd815a9d0b10cc2334e8382161aa270dc55d0721139e27383e09c1718142294dc99b92197a704c4e50dd2))) (q (ReplayFast.packedGroup 6 0x1c9c39a4fed885211541f54f5585be0c2a5b2c5cb1ec52cd65978b6505162cd26b7c1d5032d32267aa8d48988b311464447c785de3b6a1cfc3971ade0e7c1cd83ab0f910e7e3ea839f0f8d3fae5658ae103ea2afa6b7c311062635ba7f4ce471f553f9e0eb8e449fcb075c4fe4fe3885a0fb27f0c1171ba53f7e6c98d4110453e267c4815683c7062413881e29fbb10ec7284217842e183a286c5550a7614343134fdb88aa0fb27ecc09d013e224a765c4ed1d95376e2108dda8a27134c28984a29faf10cc7eac5cb1e293f4e7df85da9fa301cc27e81e29e5b3cb423a4fcf85d221fa7e6c04909860caa2abc5570aa2128a370c1d7032d05ce0b986e09f9705f40f6849b004927f625f89f7808e065a4fac9f513fa07fc4fb4fc9942608045124fc7855a17627dfc4bf03b23ee6020819683d3074c7df419f83d607a40cf8fb903413f161a9807892870b344a1419f892a067c0124fc389b206827e0c05900ae094a0c3c51b030d18ce25886329f7f13647dec059034114ae281852a9f7700fc03c413f827e18827dcc01909453ec60298fb09f6f02040f345078a0e079a7dac573099a13827d9c0551f6313440ce4faf80aa133c0ce490b874e0ef44854fad8bba17642748ddc9f5710742384fa99c8e11d27d3c4e11f4b1b743434d6d9ada079a7d1c43508f53d8e21d85dc805b00b469446798cf214aa019c0331a513c0e03f81e69d430b2c34a4cc98fb21f5c0124b61886a05b409c4b3396662d8461d8291199130ce01e8f6296b30a5c1468c1a96672ccc5ac829718652cce145828d16651bb63768297051a30d2376cc3f0522332a2aac50b0a750ce621684591d410ca62aa83390719010e1a884bd00860ca230cc39d1e050fde25c8e8a811f0374047802487070e942a483f70c320fe41ff84710dda0e0a1fbc7390e761b1c377838307ee11c27d0cacd183e080c6594f9f808612f41a883269f3b1444262820b0a7d3e6e1048f449f33003c00e80a498f3130c263860e985f32d462481fd15d92b5e6178c7903ee2b5a7c3cf871891311662281f715d13e5e15c8f9581be0a1a7c0cf951f022b040fc8aae9f0307ec7c04f9595d6311c0fb8c8a9f27002c00d80fe9f23002400a80fe9f1f04cc03a4f8d84e20c121d0c3a11f1a1f3c1d887c69f1b0edc1d587dc87431fe43e583a10fc93e2e32686f282bf059c0af4f89883a3b4a06ac09f01a93e1e57681f719193e160b68e6c9f0713240ca4f818406304a7bfc04703252b9e1698ae698cf335c15e8c66994332f415d8ca0811b02346be4cc5994232bc147828d051633145a88dad18553df67238470989f05e40be8c18956b2ad4627820118513dee6158ab7040231427bcc2d3176d3dde643828b18313dd604a85171a2f0f642294c9199222bd665e81f103ea07cc6268d17043e2bd27b9c2c518c101b6037806d00493dc65ec828b170d3dbe0ea8192999b328461c81ff19c930de1758cd696bb2d7461b8c9b03e230d261bc1f503f2306a607c01b02092d7663e8c6b03fe303a597cccd16ba30dc14d8b2e96bb0a6414b8b5c999b33345a9829d18593db62628194808b01140824f6b8146053a7b4c3b3077a217a2e8c5d11c013d9e0558aa49ecb01247b1c087014d3d8604580a68717163c1c585889ebf02ac5764f5d8096013c1f6443d887a148c290891c887b25842928922870b19bc363866d08c602cc197864f087a0e120a8c1510cd53ac6758866a9eb710fc1c14f5787d63d5c6ff4f599bfe0fac06f8f57809a03f21afc04500920fb208ec11b02c6058408e835e9c2b3854316421f808e087a70fc6291c3e18aa7aac40d082a0d6a7a9ce5f11a521fe2e3887e8237050408d815e8cfb19f418d4d438282350a37ac41d0de93d463748dc09e9f0e2c1e44f4d807a029a7a5c0e716d13d26227862a928703a421089429b9b373434f87351cbd3aa6754847b081610347014ea9888e111417b8ea91e8f0bdc3144f2f85e6058a70cc45f1c313c260748b2a9deb148477a4efb813e053277ac5e70bf93bae6aa8dc71cbe3b044574eb7893214fa749ce9302b53a6e2a38e6785ea18b26dccdb907c918be0f682450be618ba712c4210b4238947514e39881a11ea71bc2eb115d37be6f78e391c6e31ba71cc1f103fa2b0271bc1f7159937be60f8def182538be0f881ff191537d60fc8cb29bdf07cc5574dad809636a6264819a9ab30bac5e54943821637bc73b415580ca055226bc4d709aa1062494c38f049a0e3248fc4bb1ccd225629b80a88e631cc4238421f898a087c0cd489186320f8a1bac3751b191ec6377847088fb0f0423e47a784e208aa394c43108f51c2673087248d2b043413c82ed0b8e373434a82c689f70ef423a407d8e1213ec4a1807d106e1ca420d8427125224cc05583c3013e1e9448f810101ce0b2c54047a589ee372c2eb84130b760d7479583548e5305ac44b810b0eda1ca448f476d859638da394c4331266027c3d287a71cf2251c38ec6691a5901f64a188371df62504394889700fa043438e891f0252196c3758471076624ca38ec5b71d361c742eb806509f211bc1b6407d80fa250a3a3c505095e14ac6ac81e680fb25144a08efb00fa3c9c4a3407d8b9601f2394c15302dd04a607381288e3b1e943d382e10a5a10dc49983ab125113ee38e816b09f6203c41a809f0d97) (q (ReplayFast.packedGroup 6 0x37fc2158eac8b5312d42d448fda04a018c47e5025a04a214a7dbc5051f6d425e21a84809acb07bc29f45a987be35ac6b285a88b4b0f7c2d28d6aa12b29e42d38a9282bb0294044815ca127004c0058078961b2f1c58680c3154914ae2b8852a81e3035c07840058d0e1a340ce800503cd3d967b28c3306ad42465f48bef05f62f1a6d2c4271b4940860329020a0d7038c835508f8d360c3a846c16d1f453b0e3618d551d853de65f78f7917a9185610d89fc8b4f035c1ef859101e218542d3465381e2194c18f5089a1120a5c1488ccea1132d9c1458b5e86b342241ac83cca11731245b4829119a1422621b84330799348e2b985751a45037606e8144a10f15a412a4f8b96f23e2c068508597b22eac1698bc89c07059c08b85cb1c05420e21d813d0272015c01f808ea10301040ccc4bf03312ef65de82c5177141fe17983089c17182c705507d822e059c7974f7d8b260a02770c09f1ef912ae255817306361ab43404aaf874e11d2200cee1155d0d1e1fd8401068d27ee0b6807c8a3314640f649f993f227ec229498b874e262a825c65d0e4a052c6eb80e3209513be2e685c909463674277507b853e081c83c828300363fea61ecc1d187a06bc6024fa196620a546204ee19dc23e840fe8aea9dc3080c0ff8acc955f311c5578fa097132e4458983df171138f613587df8aae1622382c0e70e090b9617287de96f30ecc23a454f88be3b821ffcb791a060a5c62943fd81ba03f21bfc3fd06fe1ae21c3c389070e0ffc2a746c9874e41bc37384748d770d8c1ce80b3013e1aa4364866b0cde1aec3258e3ca0f30034005820703da126414150778052129c1b98341063541d620f86b4a0e70ba46ea50718156239a79ec0e90e0918d62e58f1a89e7142431a44eb89e613ac70046358c6a3cf2837c6c31aaa3afa836c6e90f16418271dc2f51c7541ae20e83e49123107c448419f82f6067a3d2c4370f4933161448cc4870b0e8c1c2476d821a1db21a2c3990689262e1de83b9131541a62e58ebc9d673acc316506787fe1882832c5511bb934de0888d368d9302cc36483869db70e9c23a8edb0dcd2abe1008aae9de317342ee4dd19ba211d247ec06511f9187e2f185fc8c3b187c1ff861c8257018c0954ee3877a3bc2710c10b1c4134de2e38d3688df3b8c39d406980d211ba095c2cd025513be27785d69db7355476d4f2987aa3ca2831c3bd08e140060bf90009a7f34fc2fe46538ca61aba830c5e720bf148c2fe4d4b80e6352a82ec6ad0df53afe0598ebe9d8f01944cb4ec386c602cc761440b88163b1a82dc0e907c94166007802101f9407e172901ea0af00342478282a0ab07e45d6505384062f0a828c6df0d0d413e0258192a09b16fc6b9504b8b3635ca824c1ad1f61411e2228628a08b130c26083ea8d931b2433986a8a08741048148e9d1dc941062939029207f38b42fe4f399e7205321ecc51107b140f628e8feb03f608046364d3b821634ec3544e7f9cfe0b6281dc09f06321c0269ec4431a7940a6051814c8c4f02740a645f986be029a2acd0290bf1102620485590782110c222838d0826189a81cc521013e0ed40a68ffd8cc6199c35f872f1ff921961d483bb10a1215642a83a310c940de716814ca06b15742c44eef81660d8c777814c9d3f027c74f8efaa067156c2b389bc961f2b5453480c1161d35ee1048d7aa0631494550502f88620efc2334dc59b8a3b026b9c4291ae540b62188335077e0d5a815c42906be3542204c559078211f42048466a0530c5c2cd8fec9b7303ac6dc502783e23122390c3630d861a9c1fe87208d4b1a946eb502580ce20aa811c2710615408603d8a548db3193c36c417782ea05dc16e501f83120ae27cbcf97056535462148d731aa23e1280ec34f0e160c9a80dc525203309840508ad09d6f123c75b50178a2207b280ac17902fa0882809c18904411e9e0c487a68e670d34399500f8a2214ea5efd00f17bd4046264821513ed403e592812314a133ee131890c99eb32a467a857319f534061458b5a99f332bc680857319f1403626084c307e5402e1348302a013147411350078b3609dc15a4f2384e60c12297c52f09453ad60f181891d6a01da75ec2f51e450dde29380a106ed139e17a830486b30d6c75e835887570eac18c84e708e10e461c88395066a0f32802c2690609400e2938600a00305e41584fff821638d27fecee50bf924fe49f889e9ff707b4246819a9ff30c4c1ea84189dbf102c76f4cb787be32da195c35d06ae12f41954ff780ae00f403c43e1879e1ae21a1c3e106853fd615c82b10b260a1a7c7c7850f0e009271cc16102c6111c71c4f8d8a42149c44d462f812218ba094c10d0251370e0888dc28693107c1a44f0383e63c0a6fac03f1f1d0f4616f8f8c86cb07c46fa40d987a20362187c30f06c918d618786349fe311a47f84fdb85c21f7a0afc11702bd3e6e0458f9a9edf01047b74ea3886639420c2c4211d4505c60b881848dc700d43714f8588523f6a7adc4351f093aa60b58ea89b5b0abc6d6422584ee0b6c0f28227053e0892309c61311c118762a48f5b0c393fce0b68dce9fe30f54189843b0b9610621c1c5e907053fbe17a85ce8fbf16dc30747af884a10843f747ad8f5a1ebc3ef8525101136e62d08db88f631ec439647ad9fde148429387ac9fdf1f7429187a08e4f) (ReplayFast.packedGroup 6 0x120e2678341005e12c425581730a4a3e9a028c039096211fc2d485a50d62148c24386ff09b900ae258802f038e00ac18d85270a4a168c38b848280571abc35887190dfe168c291848280532eac0158baf096200a419e863d16fa14740f786150c862ed45d68051032606540258041097e2c5c5238c8917620a6c0e381231049190e0f78631099201440cb8047152d18565d681a300562ebc2588029067a18f45be851d03de01442578631217242cc0e48bb51762291c5ca84cf216a138c2548a8f0df62c5c023831c895f1474867447f807235aa028c615055200e458b402b8c7a2df40f784cb009e1c1c0cd8bab0056291c0e5847f172900ae5d5863d16fa013c0f784cb0e0e068c014833d0a3a12bc5ca81c9039a432c5d38bb11f5215d45d684830c761bfc58b86410056048c02844af8c7a2df402781ef0996066c23fc2bd17520a7c5d640298c7a2df435984af0c7a2df423f81d7176207245ca84cf14a2129c0d1851d175a291c1a0802f062e07bc30a8631176a2104025802909c62a3c37d831d8d5a0c7230ac2a905562c5c5da86151ad511fe257863d16fa14740f78707175e12c43218bb1097e42e44fe8197152e2a3c02582ab06e62c5c5da861508fd190e31e8b7d03de190c025819305522eb2321ca51148e18f45be81ef0e0e2ebc1a0802f096212bc28e8b170c862a5c547837320ee209c00686151f0606545da848f12a60a541418ba890832c5c5238bab026a048c14d88408c2b0aac30a48278e0e2ebc0c990cd0c2b2ed41ef86148c871c1c5d784b1008e40440c98bb507be35ac5d68615853e2ea431c8baa895f2944523863d16fa14740f790cb174e3ea40238bad095e1854383819317622ebc1548341038a2c5c5d581350246209a257c1ef0c7a2df428e90cb1f52011c5d38bad219a2ed42578a51148e068c321863b055212fc2658bb1175e0d042ba905d063b00bc1a0831d07b6041400d8d7c8c8718f45be8a51148e2c5c32186b39abe2eba321c02b034607bc31e8b7d0a3a432c7d48047175a43345da84af07be2c1435986431756048c31c805117520d0414f8bb1097e3c3a582c02b03de18f45be851d21963ea40238bad219a2ed42578d6b08fe0d042938bb1097e066c5d58289053e048c2d38ba894a31474867863d16fa07bc7df8bb1094e010428e8f6f094a075426484cb176a2ebc31f8a97151e0a7c1548d6e8c7f424c0524055899e015468b405180d601440568b048c7b07e45db463183de3e0c6d684c91b523c3c0d18027009e010431f90cb14a242e40e490d917662c945f890db17be2e840ba807f061a014c035863d0c62035c1528bd0a1b307ec58b8baf17622eac5ca834120ee048c02986b30c8601aa31fc1a303de29e47d48aa1153628c485c81c909622a7c5468a950682133c029812300d618fc32190558d5a1b7418d852509c12a5e86c8a9697e70f7c5f94be7a0aa2f9a7d2c4cf1a2d35be58b8ba917560f7c31c86e294a329440fd8a46894b01046b7402983de18ec15484a5098a00a25fbcfa509c500a60f790b90052012c0c981a3039242d40fd8bf717e2436c5d084cf09c61bec35680a1063542d65d98bb1175e2e5483b8341099e42d286dcbf706822fc286ccbe703f62eb286bd0d7151e07c454550d783fa07cc5be50d5a1a22a9486981f3176d434e86890d2a0bb417424150d3813a2a42868c1ef0155433e0f790cb01563ea2866c2ab1b51432e865820103f62e9a865cbb303e62f0a7d4ca91154207d45474f498e0e0fc2799c09d1f510e1e339873d0cde1b1c0598549070d3bb621883bf1e663bb2761c0a10a4e0de20adc1110b8e0bc40ad437786c60dda71fc43b1c7d3ace07483e294733d247594645813e11542148efb0cc2196c09380e30e1640ac51c4619813e3b0c3228618a0170b7c80550c9807a01dc00980a6a18f03a40a450c5886605ac24050c382d639b2860c14b217f19746ca8dc70dd2186c1fc865ea09b34c41725047826a3b7c1a98f628693175c73284db06913bbe2e685c91a6138be0718e329a93027c1ce8eee8c57159c315441985ea10ec78a435d886e0d721a5c419069604f2372c5cb208e353a242c67f1aba355c24286e49a2f06747d284de80e701cc6a443499dbe102c07180610691130e04a85111a2d0c9e17085bf08b241347f6860f0c2203ec26185ef064e37dc29f4df18cb604a26b6c2e11fb6175c185851d1be1022604480a6988f0a2c67146a58a0a00cc03f8d6c82b70e140ad41198b421a9202dc11900b5307e60f8b7e981b07ec6064c1f974e07dc5484c1382f605f41294365982638bc1b28c6e9827307c62381f5182542f6216845909a942ee0068286a173075c7024e93865e0e8c0598e92a16f3d8c25d8fdca0df0ea483744a9805612a41a083df063a42d682e84e2a167084c7b740338966080c01950b1813e40dc30f50af859a33aa856c2691ea942ae219845705c23f6c2db900d09a9420e8418162a153039c79d50a784d20c2a852c5e705ad428e67782fb195d14de29b82e4a1431a7c84fc7350c3542766eb80e304ee166c15b46a58bce09e435244d58c22175c2ec84d51ce1426e6868c4903f2323284ccd952051409611d81648e1711543858d50a01b16ec2a7c4b90bad0e6e1cd84710a9e1b9a756c2650d2618dc7d9462d8b9618b2215d00d07e6)))) (q (q (ReplayFast.packedGroup 6 0x1ace2de8d728c3b371c361854907521872356c94f077e1b9449c46818d661ab4055868111d61e843cf834512751a060558f5b1cfa1a0437081170d7623ac49c893707523ae432e814b01c62d8235dc8eb104e24c2340c0ab1eb61a0230cc39d0c311a0673e88e91272253c38b81110d761a0238bc94f0e2e24e2420cf711795209e1df90968e3314848584717876a2a7237fc8ed12711ace356831d0d6623b449b46b391da1acc754893b218a0efc498854917fe0bcc71c86d384760c22359c6b311da20d2359c6b30dc202ac2188dcf154a027c49d89331e1a1b4a372c6bb12791ace2188e6d0d661b860558fd915491ace72c865d1df203a4359904b1df624ca359cdcf12891abe71989388d5b23b449346ab87821202343c0ab1535056e059815a80a3042c0284681877e24f21aec4331bee0f0c27b8dcb08aa175c209835c8cab109c6d846539eba36a2263c17b02f2077a202c3cf08090e6600b801d017e304a1aec35506ba131c7954367882617241b34343883e0c641cc832f0685190e2eb80fb0e6518fe0b6863d85ea1b9231cc00f20b23542318c14b1b12055a30acd411df50d0669683410cd5169e1a983cc89d3173427485dc8b4b0aac7c145878b9a17242c3458d8b1a329462e81a5187516362c68c230356301a2c6c1a7036e315a2c3c58f1e1616322becda5125513ae137907e807311641e983390b6a29642eb8d81062212f40269059081e17342e483fd094639c401c44e39f2a0a1c15c800d0dc113767f382b2895316dc25444cb807e3a62257c2ef0e0912ae22c842d0b6a238a254c587061512266f48df311dd121e00c8023023e3fe2241c5cb086e13ac2ee447f98be06ec62a44198b9618b478b8628868b172c20c43419b2a3bea18fc31906890c7673e8df708aa01f20eac4250257043409540d782c6058420b84511e8d02b600f8023028a3ca2028c111101d013e7b68f830c1d00e6287860c805312e42be853c802718f45c98013005207ec0fa8039009e2efc54d81ef008e43347f285d6809f00e401481f521a6013c0f784cb03360a7c38381fb039202ac54a8a93057a2a3201cc51d03de02ac54b40138c7a2e4c01c801317d200a40fd81f503de02b45e08a9f17ba014431d82a9091e1c0c0e48b9f1a560af45e7405183de011c8668bf917ba00bc0308317164604d4091829b07be035c5e7829f00a1035e1ef84b103a902b601c802f17d212c401481fb03ea14740f784bf0c760c747d48a9514f242e4091828905560a7c5518a9307be425406b80ac863b07bc25f863b005e12c402389fd1e1e43340eb8289053e2eec58c8bc51772048c1ef81d581ae169c056c5270ca500e6009802903f607d40f7831d007229245188fe5149d00e60f78fbf21a22a7a015c6db0a95004e5f4802903f607d431e81ef00560d0400986af007202ac5484039855242cc0558a30802700ac1a0833d17d200a40fa863d00262c4c5208b1d1632075402090b300f20a7c02c8b1b057a2c52009c63d005200e401581ef03f62a2c1a08a43067a136c01e80a5002601dc76f8f628073147401c86311b41014632a8846807300ac1a0833d17d200a40fd81f503de0aac01c8bc514a60144551403980560d0419e802903f607d40f7803914962eec54a805183aa010431f403987be2fa414f8289007200ac1a0833d096200a40fd84af21a228c454981d50c7201ec18f81210a4e4252015cbe9005207ec0fa863d03de02b40158b7f1522011c38190cd05120aa45e28051163100ae0568be9005214140ba81ef063a11fc02387032022065c14482a9053e122c0158fbd090e120c5e982bd17c1120e258830d00a22c6c58e8591099e06cc244402b863a2fa4056847f0e060a7c15482892022120c525802b14a5120e18e8be9015a11fc38182a9051240442548483090d12a6056831d08fe40445f48703053e08cc2548bed17a60aec5f044a9815a0c7423f8be90e060a24154829f0056421223fc02917d202b418e84b103f614740f784a90c62064c8598195154600240258a31091629e423f86ab0cfe05cc0d08a8c89530a2415482ab14f20144551402b80a2290458d85910055121e58a80511745120e0da8482863b18f401481fb21a22a2a056c4b1005207ec31e81ef03460c74013802f09521a0426784ab151602b42438b00895712a434084cf034612c40fd81d5090e1372254c1a3096207ec0fa8b7f1492072c2d28b97099e121e5fb8d56863b2fa401481fb03ea18f40f7831d090e133c2548b7f15222e5c02381cb219a2eec5248bc500560a2414d828f1e1e2c642558bb889530c74267848717d200a40fd863d03de1a0425481c917362a3402390cd174600ac144829b051e3c3c58a8b990957123c69544a98c7a0c7426784cd0d0d0c760d18be9096200a40fd81f50c7a07bc32184ab16fe2a442d2804709ba43345e284a909c62c6437d82a9063912ae3218615005207ec0f786ad03922a342558b028d5b18f43218615160208d45bd46438346190c01481fb0c7a07bc6ab84af0d5a0724357c0ab15151ab60558a8c8d0f2dec11b8b8e8d031a0452281c914851a060e781d516f5190e258868120aa1a1a30ac1a3090600a40fd81f50c7a07bc26e85a503aa2a2c58085a9807a02b22d2c1ef16fe2a445838041015913760f78a43146228f4255c0470159) (q (ReplayFast.packedGroup 6 0x1c3c39289271002417c3d582df1a1d0e860b38fe101c60e9c129cd9708e904c623b80eb0262094c09887e908ee03ac76086730e7a397c76d880484a71edc3c041318262094c195c2f52009094e7f78011003e029424d81ed026211dc075825304b2151c1958f810f561b243b7432b96ca0044248819703ae139a12cc5cb1ccd094e24d84910a8504c612c82f50262094c12c8b650046127c143847701d6126c31683090b9e160c01482e71b0a08dc3d6832b19a633b415e8c6486570bac3c0877d0ede1ddc1d385348263004412982591fe22d94011849f050e10ec23b849b06260bf4098862d0b9e00a41738d8520d20f243d6832b0742336468982bb19e1094e12c8ff10b96094c21d8311093e124417182df0b861b5c17e812f0c5211141f646d784b2104617a826906110966129801f0046051423b80eb0fd209643f286d70f660bec2088f550eda3b046ec87c08823127c24d85f5003e008c0a2831108211ece24f849b003e008c0a287e904b217d418883090f66104617384f3055a374c208845b1e511ece3f48023093e0a1c10982df10821f023b6c7731b9a1e2236bc49f0fca1fa4011828708be0bf4180876d05be1f0413c82d7143a1a8c36b8d9b06c63b043bb476d8022126c00f81ed014a43341ea87ab0f66100c3b743d592a6308460a81f3156109661888011062a0f5401183390b6e1824301810508a610446e982fd1459094e011849f050e11dc0758311002212447ee87e91b22094c19c82e305c2066c0828dd305fa313484487ea84a73f746c885d70fd2006400f80bf0876126c24a87e504b20bec17e813d0fc607a42b4825303ca0b64351869f1b361db212ccfdd1b22175c00c801f017e10ec24d849510160c0409e87e303d215a413481ed04b1202e7ee87e50fd2008c24f828710160b7c3e0827905ae331c66a86a3053619940a547c18f8a1f04474877290173f7400f85d7003202fc24d849503da202c27c81a1049d202e00f849b03da006405f8495210d1fae3de8edb0ee51fa617582ed0f111f8e21d8011003213e427b807902791ed61d3846f88de397a3d0c16709d51d06769815688ef11dc84684470d8e1d043bb863f0e921f823a0c477211a111c3638f5b01d6117c1b187410c7e1f941f0866b0edb1cd476087e28e833fcc3be8ff30c7e1d243fb46c785e6057a23bc43301d6004400f86c70eaa1db423b877d1d5205ac86187e50fd111de07586c70eda1d041b180110eaa008c07f846508be007c1e787a102d6029c074839d013e38cc541865d08ee1a9c2f080ac8f431db41e780eb0d8e0d8c219845f0022008c00f80191cda1e847c785e711dd1e8607586c70eda1d042198e6d1d521f941e7836308be03a472a84408e830d8c3aa843308be1d643a08ea921861f943b383e105da171c84f476d8eaa1f643a886c70eaa004401180ff0842004400f8777014e05ac0748a790eda02743da87a105be2c7a363c0eb1a9203ac0088023003e00643a8810b1e021d543358deb19910e26339873d0cde1b1c2a482ef20ce0e223f4c45f06c63bec04f80a70cba277435347e58bd2179c40547e39cbe1e223dbcaaf1cc61e223d3ce1707e11de61e58a748eab0c4400880231f0a3fb42de80fc8d7710846dc4659885a1aea279c5bd09e5195e16f87a689e710bc32c439f965e2cd414682911881040e0ec908081d713cc5228011093e008c24880eb0fca041408187551eb62d842e18d90820729143f180eb0fca10cc27987b70842389409487e90cae430c6aa8ec10ef103ae2798023093e0a0c3db8a450fc6004413c839f0eaa040c07587d585962d4a1cfc7d50fd629143f18e031fe21de408482eb073e3e223f3c0e31b4d1f56522846d073e398c518439f873e1f9c1d887d48f932f9c5c247a385ee0c1a279c7a30ef2127c011828705d6044427987e905c216dc15a815701c6362a279c7a30ef20bac52287e30bce044423183cf02ae19ac6ca869f0d723bec0a682d9010a027427947a3948a1f8c008849f0046124414387a30eaa03fc074810d1bb6052c2cd86610bae0ad415b865b05be065c32a84fd0f911e8e70181671fc21fac0718a490f4602740a78a4b9cc21972524c2df1c39291e0748b68948b0c442168a450b7a3fb41f887e501c603e479d8754948b1edc18883390fd229146e687eb1c0636f43bc4a45948e29143f24a47862200440118f851fe603f2522c75521521eda521c41f0e5528f6758815694631f8c7d587e48cd30c2417486691ced254e4a981fd03ee31c24a9cacf03e22b0a4a7c2130b49252e22c83ea8a6b02847f4452f8a6a14ba4a2c45708cd1b7e72080d48d1b1b7c346493d8a1e37f249cc04b0552064a498c207053e3fea496c241060924ae2828f02924f16dc6b64923877a3cca477c6a70cba3bea476cacb155a07c455f4701884e0c6404f80e90e0123ae07c8e2a91c7138c44ece531c8920f63768b62904f1bbc6e0479f836e316a38bc16b11c11b960318a6e864f01443728f5b064e1bfe01c807c8dcb23840284327864e01f2370c1a7194d1b0e0f282da8d7716f41f8434b8696176a028c93900a2252c357c61516f11ab604f8b791a82051a32cc0f907e10c762198ed680a31bfc0b5816d113a01f441e80510b5a1aec32c892d063a1ab232cc6550cb2365435746bb81c6039c0748923128a) (ReplayFast.packedGroup 6 0x17723fcc28d16d1041e0a5810721491fae6cf8dd68fd3008c008831101fa3f8a3f2d05921151f8e2f084451b2a1e2c0a58e730bf51f6e0808ef6864b0d3c19247cb832e002c80b47c1835e3eba0d4c4ad0352133c27047b78972161427f47b581d225b23d9c4d11f6641442a547af83de07d4560863b14f51eb66598acd03f631ba3d3d03d1fd607cc641478fa07a32a23bcc77903fa08040f98c168ef31ddc55981f115891dde0fa81ff154d1dbe0fe8201140d1db614c8c468ec30ee41de89848ebb0ed41de89828aab115c2aa475581be03fa3a8cd3f08e11d3e476874f183a07cc608474f83fa07dc6364745a1ae307a068c26101a10f661d98ee0807700ec1ec4405883a10120aac42702a9035e17b80d68e7b1084759470b88521c2a390c5cb216d1c3e0fa8fb68a170a7c49840298a1600a2370c42120b50a7e14f90788daf08547f246c984e23ad235ac45f0e411a0e43288548cfb1154815465985ea172c701843b0c5a159c0338f1502fe05ec3b882eb18ce33ba30ece951d8117d65f18bc7038217d40f48a548beb2f1c5f181ab174916fe0b383088b070ecc7c5443f9d3e10fc81f8efa896f0b8417484b712ee160c6ea89708b0729640718533822218c225bcf5b1b9e213c79e897088ff03a4427444d8b4a3d221ecc4b70cfa05c2162c4b31a5106d60ff8201151506ce64b8c3103fa2b62019c03320fd00de61f8201155900ce0d980370066025417d823102360f640f6826f045e126483e8e39050e0e445d283c9036a10541668bd9058a2f220daccf3034e2e2a0d9c037034600cc2d282f3061208bc6c88162836306c40d985330386070452e41b38362296c62a81c518bd06c60d881b3035a06bc53641b38362298c0da8ca6836306ac0d981b114cd06fe0df844d187a06ac0d98c24837f160c23f81b7037e31622c1cc051806070c604444d834a06a4370443982fa046c1ec8fcb003202e408e40af8a2202ba20acf6910e60ed442e43d982fa002c00f809102390dde0ca8193091a002c0f6420795022a1c1478a7e840b37344314161896600b201bc03705e608bc1844137873a0dda038c43900e204da01bc2f3006611ac0b08163088e113422883d91eea095c136826f1c7202ac04a8415072a0f242c18911120a242c54e4033974a00cc122820505be0834179811b04fe00dc54982c5153100de08d827f006d060e47a88251cd223e201bc03703060b04585418381862ef201bcbbb01862c22019c20505be083c103820d03de2e94179811b006e16fc0c181a50bea29e40198b268beb0a44179811b04fe2f522dfcb1916fe0a5c5dd4037978e2ffc0c181a5006e29e4019cb25006615c43414183970e0b1413f8b80806f069401b81830cee1a44132857104fe2fac1628bd08b072ffc5fa856f17f915a617c8567017a28e229ac43b02ce3b1223bc41d0d6903b617587048137026c076814881a30274068445b813e019451d440581d238221f6cff30ea90eae1b1845f07c104fe17885c7027e34b21adc011003e029a1abcf1108e902b62348d75015903ae22c83110022008c07583ec83430bdc0af41318296199c3978dd681d70fac2df80fc815b17ac0564077991a32d40fa8d0c80eb3e146d68fec80cf01d403380eb00ee0e9c23b849f004641a417a83cb050e345467982bb19b501d603385cb026211dc18880110626006421b8dcb034201d41e48356834310dc782407780ce172c098847701d6004424f802300321d741d582f7050e01dc21b81a11e0a01d20d0c43706220c4c24a801906b613f43c781a100c6297c53982c514d501de23b806701d604c43ae8011003201dc3e583a300ca41a43bc43ab8b9611a474d875d0f02042c24382eb086e3a4c3e543839b260dfe04e8e4680cf019c098875101d611dc098840506fe0e9c2128e6308e1019e1bf80eb08ee04c4202836307060e9c0338761084a3b82033c0eb06fe0e9c23b8131080a004400c83ab1d4e175c03a84f7078a116c3a2874f00ce29d222dc5e90ad10eae098853501d60dfc23b84050bd2166c2de845b078a0eac2b4c425074e28bc1cd43ab8eb21d3c20e83aa88b714d42de80eb08ee04c4202837f074e15a424f849b0bea0c440088313003210dc6e584f7081e0d6c03a82750b0613ac22d80ac8b07004424d801f02de0bcc18283d1014a0aac0f6807d05da0f522b4c3110022126c00f849106723f6c2db82e10a6e225475385d7095207b40cb8585188a01f21bfc53501d611dc0988405093e008c248837f100216dc17087db073a15a43fc85371d4e0a1c44e456981d6126c24a856b0a9215a41e48d1c86ff04c423b80eb080a0dfc23b81310eba14d407584050022126c24f8023003e0bb414382f30b060b7c0f680a50f56027454c8adf15b20c0416682bd07aa1e3c55c82ab039a175a2c1cce9059a3bfc3c7437f826211dc3ae80eb06fe1e021c4c0b30bd20e2229ac0eb08ee04c429a840487130ea41c445358f6a1d7475087bc880b1d9c40283a71b263f7c37487c51b2a052c18880e301d219643fb43a184f22d7a1cfc39f165e0a3c1498fa086ff171c08582ef0bd2117c7578dbd0cd619cc3de8d950e7a18841bf83a10f5e10143f743a1862210b42de87a6826304c43d0813102ce380c23b80eb093612542b483a10ff220141d485490bd20bb46e6861d0f7a))) (q (ReplayFast.packedGroup 6 0x1da607190068ecb1cb433281468eab0ef41d989048e7f2e2c5ed828b17991b3608d827f1ef118ee0c1863b11ed11c62e580150c510dae6d380e31b310cfe0b38117210635fa0c1c18311120cfc406836b111a1dac3b4834486d711742f385c705da36ac237887f217e1cd41fa814d0d720dac442433fa15210940868881067e3c9c446433f884a172c6c1888701d237a46ed86611b2a166c32d86cf0dd2176409383e308e210dc19f88828ce71a7c852462585be0caa220c5cb002a3c1a0c1c1830d9a11042f38dbb0c49110622088e91229110617585e70222118c760863111d219ac33980e31b2a053439f890f079e3e24220836b12111cfe27985bd0bae36447cf8ec88d9b3f742cd861c83070bac0c186cd06da1cfc17585e702223b046dd86310cd6038c6ca869f0f16053485282771c1e209416f8d85056a20ac2cd8f890bfe0dc4414418385d6179c0888ec11b7618c4474866b0306038c418869f1e7a42944878277085a16f415a82b705be113239fc82d0e0a3cf447a8d8512191b36760866b1b2a1e2c814906120d2241231dc88b122642a46dd882f0bd2246c3ca87930689189647488f8871f0e341c7854701623a1c310454d85023df42ca8e6488cf1534233406d80da04d22f5c3b31f5603bc77345c38dd22de22e0c779184e31cc0fb8ad08b732b7461c81f71901161e145828f18a515a613c88f48ac70bec2e7451582021d5415944f585fa173a25ed0cb1f5112c625884bd182a07ec55844bd840607e456144b195e6312c0fb8c8e892f125c2588c9f051630a2258c299051e306a24bccad183a0a4c64a4467886e172c74042759d4e09d42c385dc86773b2c2eb431b8782351a11dcd451121087621d8e7483af12c401a831a832315b4748415f80262a845d981f7171904be25f81d709fd0386262821d0c75005e2e08dfe802b17c4228906905ea172c3168f1b02be0a0400b8067023e04bc00a810108ce0cec2f58483097a0f2c0b280e104763b5418282e7032225fc599415f85ea005c2e58f1b025e18b400a810108ce0cec0af85f10bc20a0424b814b0cba355476085b9103215a440d449781ce03bc6dd881888cf0cec00b82f5025e057c75484670b9618b43668f1b002a04045b480e708ef36f440c44678676005c09783db020203bc75485f10d9a0a0413c8b548677005c17a812f06763aa4312433b802e172c78d806705ea18b42b28e01025e0054834815f0676119c4b98ded12d9119e08084770b36119c074896b084a12ec4ad44779bb6375c4b588270e59119e5b48b2b02960c046ca85d716ce2d4437484bf09ea370459b81b711e90cee00b85cb1e360bd4316812f002a1784423884510920f3c20e839b1085047e2f885f31bc2385200bc12f023e1d2c00b87b9067637b43dd433b9d523cdc3b840178b963c6c097811f0e9641640af8445085a3f8c2b187bb002e177208fc12f20d2057c2f0811f21521d7c23b8757085a145208fc15f025e170c39f40178042125c00b844b088a11a47548467023e0d3419d45c382be04bc82c85c3088a10b46ff859b0fd5170e0bc849302fe17c42f585c3073d1cfe3ad8ea91b7a1cfa366c4451a9e0bf431246b5978e0bf465a42d385a63dda32cd0a3189a0a2c66b4639a06e375a312c43308d2172c2438fd68b73039c13c87d48013002474b412581ce0b3c092412fa0d204ba28ac3bd0b7104be0af8659025e17c428a462398860a3461c45159fba166c5f18dd705021cb45ea8665051a052a25dc3b10f623bd20d0c2eb17dd04be17a85150c4a0ef425d84510342188c09746258976111484684510342189409744bb8a2a11148468639025f17c42f584451fba1c8425d812f0b8518e63df83bd0f75145632c8445211a11440d085f10bd611a47ee8b65087618b439084d30b8604bc28a85b90c4b36f43bf46239b7a1e0a2dcc4750fc61ba22b4c41d0e55158e3f18f508a27002c3664015885a159403385cb0be2114422284691bc2145400a8dfe897b10344058d9087d741141f58588897717c43168b650e42144a0afc2f502be18b21f5c4bd09760faa0afc15f0bd6158c2b482790be20a043b187650c4618942348639020221bc2dc80ef103e0bac5ab463988a211142168d810bba134c28a45b982be17ac2b1856904f217c414087630eca188c3128451020221bc0778b5316ae0b0459c8f1504963a320afc6250ad217c42f58451088a11a40af8fdd16ca1c8426985c30b7204bc28a878502f20a0413c82eb0222331c3188297186104be1888ff1025e3f8a2dcc6250bd60c24183826905cd158e420856310aa15a42f586230a8e178478d89bf135e0c8635a865d10450056245844b088a3d5c1f5801501b60c8419d456390ba16b42b481210be217ac22287e91d4616e4754856310ca22522b1c3bf0c72158a432c37b10c9225607688ca90cb21746e781210ad23aa422286251d4616e43f480e70be217ac6f0801702f600740be90590f0a02fc059824f06022bfa42ec5690bd63aa442e80ed11a121762108e4f1be2198242ac841088a0e5c2ad88551d0a17ac1d489d490ab21042f588550ace26fa42ac397088a3a12420d0a90ad317ac17a8841115a18b42f5845102be213475489750bc2151c2b48967074e364c37386b512c121062f58ec10cd6365477d896082d305a47d1480b8976) (q (ReplayFast.packedGroup 6 0xb8c329807d05c20c0417e85e905da2bd416c86a30cca189a280c0e716cd0b2627a865305c20b8c03e867b0c160404013854502f20c0413c8b4516a60b2416588310ece1404130887a8cf7213c4b880d50dfe3cf4457465385c60b8401387230671188e22c87230ca6252a1f9c45907e5182e07780e710e118161008c6a8b83170459f8c85052a31da2e0c5c116860a3463f45c185360a3c59e45b98b7207cc0fd8b4c8b7329f40fa8a848b6720ac14f819a88571e9c3c742d3804e0bf4171860719de36b45b5828d19a5023685f814c804f13d417182e10bee009c0468327124a2484201888f02ce39a4419408d811a0b4c2158097004e13d417085b90dfe1b2c457442b885607f42d945b98b8e0b4c18082fd05c217a464881e521420b622d9c2d306020bf417183d513ce1e4c4f4886485a7009c27a82e105a5140675386070b65130e0f881f518a112660f881fd158d0fa64858c2a811b0234013830109ea0bf41708c9105a70bb406a408d811a1814305830105c6130a162c5c1058a080c60642c5955207e455d408d811a0c046158c7503f21dfa046c2e3011a0b8424c830105fa328206ac6ff1c6d023601384f505fa0b8c17087e319de0bb44924027804e0b8469a82e1004e3df41ff402781aa009c18082fd011a0b145ae8a21144616e4305888481ab009c06a81a305fa0b8c1628c39199e320414c8ce70c0e215435280ab15b90b161698c4d05a60a2c677412d8fd2209c4f0402785c60b840968499004e144c046402785c20b8c24c8027011903d60ff86ed1a0220f2046d0890c462cda013c2e303da145c28082e1025a12643cc86070c06182404a80d503460c0427a82fd0bee04041f483db07a61e5c22983fd011a009c07a8cc5058a09e461c42c590aa12cc16285290cf615c43588afb0dc6346a42accff0516339207ac2e305c204b424c87990c0e03d442a485d83fe2b6c1458ae090ab181c1808f7a8f2f126423587971416209e41381ff143e0a2c512482794260a2c50847e99f921fa4504820114011fa61458203143d1e661cf81010a26116480b85190c1904b617184f505fa0b840b3812d0f2f1264153cdcd113e09e461b412d82ce3d6c06a830109ea04b40d988d9013a05346ca86e90de23f4445d41b39e32189a096c30105fa0b8c170812c83030bbc405412d84f2126417681b281fb36546fd40f586020b8444a8f7d0516333206ac4f505c60b8409680d501ea249412e88f881eb04b427a82e301ea03f40c0883101ce1e6416580ab150106060b3888d0f321b2a07ec0d504ba03f40b380f5025a13d417e82e3113e0bac42e40fd81ea04b417180fd14b201f207ec4f5030203f415380ef14b221c2153c181166d03f607387e881eb0b8c06a80fd01ea1e5c099874f10aa0a9a07ac0fd025a13d4170882701ea00e2413c90f0202209c727479785c200e408040fd85c203f406a82e30f2e1e6442ac0c914ae06dc5374799813a0db23cbc2e101fa035409684f505c623bc153836d04c224644848797121e04042f58f5b12291e5e09684f50f2e1e6425542a7854e2ab40dc8a36854f06dc0e08a3281ab04b418084f505c60a9c06a48278cba059c6aa8ec111190a464138855168e0a4464a4855852e0a2c5a24827983a2d64596474f8036186600680a4854f02ac153809d1c950a9e5548acb05160a6414b8ac915a60a9c53e40d5825a0c0427a82e305c2249447c86191eb625dc04e814d0cc6192c055896315522b2c1d981bd01a9186609682e109ea0b8c49286ff115e0c043a78457109e23e40318925013a02ac4b18a350c3201ec81789688e9f0b8409684f505c6249437f88af12ee3c446e0884e8dff059c0b5884f12ee0e0c1d9896288570bf45028a0306020b8c55883d510ca209a096c2fd025a0bb4626412d9b9a0b8c17085f7025a0c9c4908403111e059c37f412d9b9a17a418082fd05c2215430586070e9e04b4478888105de23b40f88a151976285c442842b169223cc7e68cb691db025c16c86a30cca0532096c8550e9e0844302860b05c623b40db81f103722834507812d14c123b642a874f0fc60c040de8a1b0c0a182c18082fd05c60bb450a812d14c91d3e42a86050c160c0417188ed120a1d3c0db890b98ea07dc56a4905920a130e50c8a1b098524160db81fd13ca278c26148ed9b9a17a418082fd05c223c444082ef07aa079440548559b9a0c0417088ed05de21544778905110223c60b3816b104a23d41c183b311e124160db8cc111ef080c56a48ef85c602aa476c30105fa0b8c47680ab0f2523b6413820319711e4e3c98ace836706cc64b489586022152448c00b181d22260458d7c910f2adc61581f31831221630282e301191f8e18082e3144e310c6578a2903e21f8c64388658c16181426140fd826600fc07e485d99de2db414b8c4c90ab1f8c6574841840230fa1ffc3ff10820a6414d8b3690832d9c14e8c42905712342478d8f03d9209e0fe82011895202e73f8ec0836730c40d981ff03e2334c1088c7a8fbf0bf468c8cef051e335a2d9c5ab0b6613e43ef47e9859e2cc23f1ccff03fe310a3eac4c91e1d1efe6628c8703e207d40f98c4319fe087c5724795839a381224cc28104fe126400d81ec8f272bcc0ff8ab08f07096c7bd81ff03fa2be23bfcbfd060233023b5d00b08e1045609c81151fe9) (ReplayFast.packedGroup 6 0x179c4e945539e4220621e1c1e5070d0e561ca8971215221c21dbc65f0dce35546e38ec11ea50e567348dcd108d06fe0138308834b06940df438d872a019a1c3cd950f1605342fe809720110b3e16f8f2283b7172c31686290aca15842f882ce82ab0bdc238406982aa26941c388bf00d2059c1c6885a80d30edc42d8387117e01a44d587d90fae369c19f80e305d2076c4d48d871d99076e1c388bf0fb21f5c1db885b1b4e038c29a803f0786256c10e8e5b11ca0b842db8fdb0b92173425c81db209a065c7cb43c380d239744d543b782aa26941c6c0691cd226aa1c3c155134a01a433d438581560ca604e8aec80d301a445f832910b63f742cd8fef0c3a26a2194c069117e3fbc4d483291b7a256a194c069117e05544d28fef13521f643eb8e0f1b820ba437485530f16269c83083291265089628e822505690b3e6ee833a80d305544d28e0310b610946ba89a90bce0bdc2e586290fb21f5c23885530906269c4c083b700d21d44480852307a224ca0aac155117e3aa44d5816b1c2505a60b484470d8d0556167885b02aa26a431f88e913550b3e167895b0e0a208c174865d08e2355475789aa859f0b3c0aa8385120209b419489a7135224cc2a080ab0a46098404e8ad0870b0b3c4d381551352098c19489330a8202ac291809d15a22bac1808aa086530b7c1958749135509d627c8274859f0e144cd83c1070e2604742844306520c6c2198065084e04843ec87d704de157470d8f350b160e3405884f9082634ec74189010cd60b3c2ec8d9512b616bc313852f00f90e1e1c2899b0aba3bb21c2c0b3070a26041e18e830cd6365441187a512b50e1608584270746019475284db016610cc2ee85c5070a3a0a0aac7d90fae3d6c42d8717117e0e1c4d38e6f13023a2485583c112b6266c0738154870f1c5c45f8f5b10b6042c35189ab0fb21f5c1c389812156256c0738d390ca90e1e7ad885b0e2e22fc08586a31356115c218902f128a266c1cb83871e011a8e3ec87d70c2519ee20189aa8cd3179c82046659a921b1c46946538a4a241a318c22b0442411480746199eba3aaa0ccc047033117ae5768d0d03f63232022c74f008916fe2df85b303fe1db22dfc28b051e2ad2255c4ab199e30e414c8ce68b672aac60d8201186916c60d2836c8b471fe4668458797262f547be8d3518020a7459544ab8b0e310c1498d02836f32d42558c8c834b168c0db81e90b6232bc0d28c608b63069c3cf45a3988630ac0e081ab14ae07a46054591836e310c61581c114ad06de2c88a6f036e29a22c8c1bd1df9158e64690271969155e1898315071a019a2a2c2eb05da236227ac4590bda16c430844ef82fe1f943cd44b78aba019c2ab44b5801e008407f900088bf117c1b185e90d4d12ae0f98aec88fb1eb423e84ab03e62baa255cc8b08fb08040fa8ac085ab0a6c5c8418192422494201888e81c3003c0108104811b10ec2748d9d09de3992019c18101c20b54019802705c211f427a809d011a1dc43b988a9029a19846ca86cf0dd21bc445084f71ec6175c2558edf0b3641ac453408d813a17a4177808d096a19ac6ca84b689eb2044201884888fb115c7ad847d102221146a488428303038416a8033004e0b840c08f5b102213d4425418185c200cc16a8545030225ca2a2c2e100660b540c082e100660b5401388a909eb0bbc1309090896f40a44ae44b59d8222a216acfef0066009c17088af096e038442788af0a9a04441758d590c622f6407182bd026a3b7c5ce81e91ec506d60da808b01a9084664a8c2d03fe332a08ec0b5023907de21786228303100c49188aa81c30484019802705c22384070856300720b2427a40e181c207940908033004e0b8c17085f703ee04040c080e91bb6052c58c86610d9e1cf425a8211162616cc1bb8b1b0346164418486650b4608f41218a410e2a2c54593867f1f6108460fe81ff14f2084459241f7812a0f4c22c833914b21c8c28980dd202e14640f8c9f508a506064538fef030225c2070c02711c200cc17182e103e207dc3a284bd0e46038419c82d501d23fbc27a42d5962e2c640f98a7883ef07c401388e1024200cc17182e10ac600e408084f501d2376c58b8a790b3607dc2eb90b9162507c6013801317fa0b8409080390202025c01388e10066181c10f8fcd03e20bec2b182d509eb229c4b5840312e10b5604b802705c60f3c07490c713da27bc5908b1713e219746b482d50d4e0d8430c81451c1507c627a80e917122c640f88b1689eb19a445341b5802613d40da8bc289eb004c5d941b583e22e320c0c5e90301035606a81b5171a07f455040d596fe414c548403389ea009c17080d50202151417d86cd045a00ca2a2c02720fd057601e85a902b913d601382e105e613d2162c779058913d66d38535007e045c08d81630b7e041402b83390b6a175c0ed83511f750b4e179833e8593040478440d585c200e2013c2e105c613d41648167004e03547ad865305a6229c454809d1fd20ecc45142d385c20b8c27a82c902ce009c0d980d4854f365431340d5924a1d2444740278592059c17182e1004e151427a82fd054e035417182e1004e151418082fd04f2325c3ef87d505a6080456c40d58592059c7ad865305c60b8427a80d505da0bac46988d90bd6231206ac2ed01aa2492332c0411f7e36a42eb42c98592))))) (q (q (q (ReplayFast.packedGroup 6 0x364432b466f88aa3a142de8d730c863fb2334c97b2072258a332c87b2072218a32bc5bd01f213cc7648f9f0bad176e7cf85da8c57373442445ef8d2a25ca2eac3d3208a358a26bc5ef14b216d421683d31eae416406d8e711c0e135c2ea424f82f605f4127461593b21fac4bb46138a1e14f22f9c5f3056514be7038fac896f17342e4852e866712dc18a8f4300cd08ee2f19074822708ec0a34007800e1bdc08983330c9d18060718dd2868f1adc1a345fb9a7a40ba2f9ce490561099e13390128bbf02743b2905e8b0703bc23f457b9b9a25d22bcc3ab0e690f962ec85df0bb90dd61ba83e48aa7171c2308d2d0222354a286c41f2075113e6ca869f089d0be61d9809f1fd1095e17c8256856f00f484980a683333e6416240ff84460664113402182fe003c010817901fe0ada27dc9651a92257a240c56700ce378223dce011d9d11de2d08130889f1e2c22744679c5a180205dc183122502de837871e804b02dc05d8024889f429484e814a878740a41d786de874710ec2db8fdb1cb64004726852d0b0a155a1abc1890cae05a67b08222815b0d5c0b487a101590e56339873486af02b41ab8f5b00d211dc05683571eb601a41ca871708060ecc22743959fde0d5e0b480ad06ae0e540b69097078209bc3a48069013e17a430b8461118e0d8c7a98dcd0e6a229c35c8f55015627aa1cac35700d2027c0a6865d1b2a39643748b7911990d5e0b480ad00d20d5c21a816d08f6425c2228447078238ec33289ba86af05a41ab88d30cf627321abc0ad07461abc034416982d202b41e1806906ae3aa44e881171cbe1cd46ca8e2f16c10d5e0b489c9078602b403487e70d5905a605683c300d205a47ad83b502ce0d5c6d380e31dd2373472f896b072a1ce21abcd751eb6027c4e68e4709f505a603480ad0786119c05681690c2e01a41da809f1b4e038c2408357139512062908ffd029d119e1da809f08ce3aa44e985211ffa1f9c0a7446788ce185427d44679c0627321e1c0690786119c1a088ce88cf01a40568467207223447ad84778d5e2332233c749078702b41e18f5b1fde27344e880690762113e6e8844e878702b423383c3015a01a43cc88cf13a2352484689b9088a0bd431543c3815a0f0c233c7f30fe20d144e943c380d2027c0a68d950dd240e45bc89c882930efc24040ad87860524056443f82d60bcc05e8e388293052422b816b0e5201a404f8aa5015643241718a55204623f2056c3c3015a3fbc3668870815b05244708027015a119c3a4877b0efa42ac080876c815b115c056843f0ef6184a233c14911c2009c3fb87f5215604047a58970887f042c219845700d2173c05685cb05d2184c73a8a3d01ce1ee21e1c3c3087e0524221c16b09d510fe0a483c302d63aa4034843f139e274c6e6896f013e42b4221443fa18a0e5c03484671d522744290843e88cf027c38a44438a8202ac8188326878701a41e1886f1032110c436809f029a19748348e5910e1110e3c980688787052403484330786110c3f987f111a2042c1758a3d0e92039c4e98e7912dd110e034809f0886185c3b3814c888701a404f8639029a166c32e8d550886113e76088d288873a8c0a443c3829201a41e188d10e923b044e9866b1b2a208c814896f0c4a0c9a1e1c3c300d10fde2e583f70a190f0e04f90390bf605321dbc09f0b050eb61c883c8872b1c4449342e584c22b420a4c2e502920e5403483ad1aea21c41d9846e875b1d643ab8819080621c476085531aaa108c373885308ea119c1d8886c872b0eb41db815507290ede1d6884708ee21ba1d6c86f0eb21d5c03483ad078621c438c83b710d90f0e2e582f71e8e18b42f983d908361e3a1d6c5e700d220648208403106e189443842e585ca05221c3c2f306090b9621283d900d10b3e221844f0c210526167886b00d20b944668d75139a1a9c72f896b0e6a1ce42db8fdb1b2a1c442eb851d0c4e136c04f8941029214dc07189c9203e0ed467d857a85cb3b043a4866b0cde27346ca87110b963b4481488230a8e25044b582e50b6e39d429b851d0bae10dc4e484db131e0eb42bc42cf939601a43cc89c90cd225041398387119a0b3c4e686a712d60b7c1e142cf85ee0b3c23843878bce0bac4058dbd1d8207944b583870cd51e6681c80688f2f05bc5f447939b8a3bd21d1c7ef0fda0d121c7c5e905de0e3a0a1c0b3065e0e8c0a1478f8b9639442ee84d31bb91db67a588a68ed3027455247678cba371c72c8f528ea30ad472182268e2f1d244e6471594960532382ca4b0c4d17ee32e8d550bf51bfe65a82ff1a091bb682f86e39c5a189a366c74910310f0e4e58e5f0e6a1a7c13483c28d97079480446b18a3a195a353c86b1d4227322d1cceb16d2168c14d82851a211a8e2f387508c3b3c4483143f99cb21b9c83183fb07f238d200ac0151c750d5e30e83570d46369c07186a713a2094e1de82528d4f369c07182ed21811a8e46788d3077a11ba1abc40313a20ef41ab467b8c3a100c4e982eb1d8236ec405866b12e207946ca8627128e09cc1c3c2df070d0f0e3c58d950bce0f0a2fdcec1119d0f0e0a585fb0ed20f0c16d43b784de0e5433d84251b820edc3748309059e3654313807c8cf70e5430e826f10e221bc20182ed1cbe206439a82f31b2a1e2c1678cbd029a17f41008836876f0bcc1db461d8bd2) (q (ReplayFast.packedGroup 6 0xf147fb80590ad616041bd8b1118c6343c387868d09a100ae65a803d1a1a35ec646807707160cf41a9802b1a162c442ba870f1aba1a3c132438b9a1a0f341e2837b07162c4481a856b03b2119c2c08059080d119e01e8fc480770dbc01d40a987661d82015cd0d1a16129c65a8575008e021c0548209191a14140028c630496343c2c48fb5099a0f2437c837b0055001626784e10dba001222dc2371a1d0e2e02080570716076403c437389a6076473d43719f3e341a1a7c37106e634241a78d06886b0914588443182e629c2203cd0f18c6140c3d943fd8356070463183fb9f7a29c20a4c43102910f9e0b88c4887572314469831911750e862ba84a71f490e56291852713690e1672f82ed0729046672f82ed0dbd00260348119001101a6004806900660e12034c069059601a409083a1020214021d0c069024200e41c2c00903de0b9a109ca8904022d42047c1fd108101a6004808f054e01a2047c38500d23734109808f11510e163158213801207bc1c28f5b042600cc42180a31ebd084e7ad821286cf0d9c43c852710bd0e160f780ab013a0b9c57643678a461494430434985162b22153ce590cba189a08cc1ef070901a600481ef00d2046443b8977054e0d241af8977015a03bc0f7809d16560114552435f887616d4311854d09550d2600481ef004e0e12153c9d9087600244d886270cce1cbc04e88051006352481c8527200627044eb8ffd0b360e5c1d785d90bae26542788366823304640b6821b83de02747b340d18166034415386468233213c08c887d0427084c0a9c02711c104660a9884f023202b430585a1029e199c397900310c5054e0518862823310cc42781ef08aa04642cd8fed1eb21c8c25541198232119c43d4069801207bc0348977109e22bc7ad816d022e0b9c29a815d065101a6004806911b2023c43b406983de01a405680ef02a63d6c173854d19d62da4668828f051634446d68c4882a710cc4108153218621f20a9c821218a0e5c43180a30a4e3ff47b540699b9e3fcc0b5882080130024034821b02a612bc49088e9064d054e0858153129a249419380e71c4a208c056865d0cc211546aa865b1d06195449f902f125d086e0048749043509fe6c58e82843700240348121043625dc13f897d05c600e41af427f84fe3cdc056427f82a63bac825421b801203b4034c0690af201a4004862b0e9225dc13c821b13b20b8c2a68cd0843736f44bb4069801201a42fb83271eb60b8c109884f0682210a109c0390e2101a60048213043605b46a38dcf072e02b403480510d02107c7a0891d0692101c2cd872680d301a4474834112c1086e474871684270024109884f12fa10d40b689630cd2352435589688427002413f8ff3015a05b4034805114861a02034cff300d219746aa816d17c62fa4056854d17aa0a3c1458da317260fec109821b0d5202c4586427f90fa09fc056860b08ed09fe33281198b5a0f044318d4910d101a677d8e4f00d1002608c8009074209fc454892105c611ac3de812106be116419c85b518f2135c30843a18bee0c9c171835f024200e21afc121075509fe08c80e7059609e41af4009823209fc00489771cbe1cd46ca8efb12b9002608c827f001215ec4ec4009823209fc00483a08593025c36540098af20b2400482cb19d50026004814185962f8a004c2690bc61aec05680e705fa0024165842d02422d9c2a585ef08b6105c2e683e7088e05041fe8f570ba618621f3ccaf07a611ac0b280bd099613f42eb8cf907ce3532265c4cb079629bc0658cf288b7116c2ec454b9d4e116e2cd8130801304841658b6706be00246fa86e50ad10d7e5b38d35199d0b2616489d7207226c2164c1210c2a166c753867284ff0b241af88ad04fe22ac81c88a284ff228c1ae827e875702b40808a4684ff0484450806504fe1c04056435f85920d7c75088de86bf0b24750835f1c4a02b21afc35f11ba40e4462435f88aa04846fb88c51176152c1af845a859304840b58dcf059202b213fc8a30a960d7c7354119823209fc7ad843321861c5208cc119075615e6385894c8757046402883ab1fe642340b684470d021b1c447889f0476225a1d5c83f101e20cc0b58dcf0d0208ec0564119823209fe31583ab011f369c363907d0a6a02f405c827f007e019c04743ab91520e866e688d884ff200c6e687ba823309a413f843502da373c18480ad05d20bcc08c8dcd115a228c2f38e5f0e321cd445583ab0d56229208cc8df023222ba13fc71502d60bcc08d8dcf04fe10fc05683a10e2e178c6e68843108a15e472f43a18202213c30583a08e2f3734426462b8c5621da38ac8211b9a2042388c7db01591996332887c8e17373449046df889e1cd2366c5a9010e3d140ee46a58bc6417a33ec24903bd119e29184670c4d152e265870a86bf10a422a835f014e144c33e44d189a2152a317c1f90d4911361008776866724e42264313848218ba107c31306650836106888883af0dcc0eb40af841e02ba024c0490e65138e27182808d8b16d485e46b7867a40821b3c5cd06cd1ab675b860e832313340c846a788aa10a41158223011617e234ac0c3147d19ee2ba8d0a871b19ac3628ebe8667124424f8332862b0c4c18a838c823f047c70f467392ee21dc09289148bb710ec2de80f909e604d476f85da81fb03f433546578b7a) (ReplayFast.packedGroup 6 0x300207fce7d078222ec6a4898c8197172c21985dc8103043404040c78a46149c46040c38bd20b62060c2ab1fa502fe0be82c48103108407486d480f31c24352406b927a3a2c309405385de207a017c11b023900b6763887a8007148430f40018006000411a802f00050016179816e800700b4000c00304de000c2b58c6314e232d40d680011a1e12b40f780c91ebd00065388003196a00042bf85008007000c6318005000600be5388b11000206a40608aec8007318c5388cb5035a000c0358d0f2092032c3428d090c8200bc685857300f212b2017ccb5035a014c017407983de02ac00081b71f3a30ba035c00314e232d47a78500805f0f241e680bd067a0d34683802f00d604843cb400380062c4202fc56700ce05f405f40599e7a02b202ac20b097213e43e5404989f213dc03c403d8b561ab201dc4c10a9d000e1bd8cb4800300ec0018407000100ee001822d000100ae1018aec800734340008003005600ec65a85770aea15c46848d0b1a1e0674125843514e100ee0158003191a3434000845b0ad614142b6856f1a16342426c82350dae04bc5888aed067a0d3404081fb1a0e079c34481d68057000c6868001005632d42b880488057000401e8d0d03a2342c001856d08b5000e000802b000607240e5802c800700ac0d18d0d191a14140008c4903f212cc01d8cb5000601260248d0e80070994349868f0a363574001404984920c1201dc1a3039e09c45388de508ed00ae6468d0d0002012465a80770076092c588870f00563574685868f0716099201dc0491a1a323465a8077007614140ba8a2b1a1e00ac68584a7099a015448887910a520994349868f0d221bf437b86db0d8213842f28d330a56108c1cd4055871632d2015c0011a1a32340158049196a01dc02a803b09b203fc15b83fd19d50156383836d1a0e01644fe89f71a16122c0e283fa8077012403b8cb500563234686800100aa089c01d82270b12162c0e9802d860a29c4123802d1621015668687071a0e18cc7af40499a1a32340158055009209a467587071a0e017c68581c7094a29c202fc6d700b318cc57640559a1a32340f781fb15da011e023805e805734346468001189207e401e8cb504460db40dc81bb005500f66468c490002116c68681f9000200f4024c26906d900f667581f9037a08cc11a8a71060e2c4402c8df508f22da43458297030d00ee1258b110e1e35743478265018a031c538803d1a1100ae2338d0a8003000402a803b005632d457680c3009100ae0158f9b03bd00ae0458cb51a1a00ac2b88d0f048a2c4465a80c51e9a29c2043c1ef03d900ae65a802b009324b4588403b80aa32d468680010346323403b850500762bb4781862f1aba3124064868f14e209940ec867a8077015403b8cb518c6343400081a30092342c2ba803b09ae29c46198b1080930154024822318c632d403b8d0d0002068c0ec8a71060a00b42188b11049a343a024c05500ee32d46318d0d0002068c0248d0b0aea00ec26b837314e1012602a8077196a318c6868001010e15dc68480491a0e040c3668b10820701dc64681a3005a1214538867503b20f9a043c1a304ca00ac3498b110a3616a40438a7102c23d14624405584da000201dcd0d196a15d403b8172805b031465a402b834600ac62481d906f500ae0ff84b304ca1a4c28d802d02e20dc45384005847233aa000c2c11a1a318c65a803b1a1606bc02a80010082040c1b6800515da089c0618b11048a0864687833d069e0642002ccb51a1606bc1b68d0d0aea015400084a7005608246848c8d0a0e141419e800482070b04631803b1a16015465a8d0d000201dc1008f9b15d9000665a81af1a1a15d462481ff06da08ac0008265067a1a4c7fb86370f822c4202accb514e206bc02983a11a1900ee1608c6300aa32d468684d10356133c538803b02060adc2bb85711a12067468742b7851232d4488826509ce1a4c67589190d3639a4168403b899e29c46868cb509a206ac1b68c49045600ec6848353056d00ee2688507067a0d4401d8d06899f015465a8d0d0196342426881ab0862343c0628f4f162110d60628b10886315c42564055996a34342b584351a16163c2c484cf094e06bc02a84df16221be433f8d5d086213c4122802b191a24ac5764435996a343427b84d103560db42818a7109a61604684854b044e031c21a454b9a1232d4283cff7018e2c42281c1ab09a215ac2568d0f0b0214060658d08835706ac67544f1996a06bc6868c4903fe0db411182451622135e6b087c089a7343465a84d106da15ac2c58d0f06a63ab458882191fee010411544d183de08040ff8aed13fa31220b9cd6102e50b06631825b19d62fa416086fe894b12947df84cb8992175a10ac215015508de11b82330c590eee25f8d6685ff0eec3ae424385fe1f2208fc8fb00ca20a205fc243023d017e4fe8193032e16ec2eb405d817e017402f405b80f201ec21d805a80bb017405f44ad9ac2412223bc4b30cf20582203c23d060908e611c840688cf07a45384407858234121b9c5a91621086602b8078833b0d4c0ce41d380b2074c23341a9843202aa0cec58106e5000625684cf03521be437d867f0cee06740008d288007141c0018d28878b16142d3437b818a29c201ec1a3007a35ec646837b1a160e2e0e18cea86f714141a98467079a))) (q (ReplayFast.packedGroup 6 0x14c31f82df0866020402983f70b963aa423280ab090e18f421980531ca20aac6c282df06020bf403e80bf1fad0206040801500a50206041805305be36144fd80808107014c00a80530812020c05980ad016e10cc0658081013e394426d84f702da1d340ba8752816f02cc056878d00a5020e0298ea90366014c20480670eea020a059c0531d5210240338dcf08521154180855b1c763af41f583990ba1027e029840900ce020e2198e788103014c6a780cb1a8e11142c08ece80a711b403480811b9e02b4041805306320cf404f80cc80a70b7c029819d118a06cc49d408388da01a404082df0d02020c0298d4702a6067407f854120e20e5429289da810702046a3839700a60674462898906ba05244da80d113450206236806901060cf417e816d00a6067416f866f015601f40568173013a020418c811315de03a417588208103020c0b680530102218a041c16d00a6054c0ce8083016602dc067809f1a923bec32e86610cc6199c6aa865b0d7e1cbc0738109076a14841bc8ee5062e17fc2cd8fed0bae02b42d083dd12ae213c27e812b11f1042643d8997023a2712073c87d133204744e340cf82da208446f88dd115e027c1da852101ce051c33086630cce1b3c35f872f030a0de47728559015902de219835d0fa622ec42c87d112ae3524092898d11fe0f0413a40b381060c040b6805302a6067416f866f015601f405680b30a8202dc060cf19205102de46f8f8d20322372059c35d11763cdc42c4083860205b40298153033a2314431898906ba020c16f80ed12c5020e4da89b7127602ac2a0809d072a0b92029c46d00d202dc77d86630d7e02cc1d7809f0106014c0a982df0cde02b418c8701019a0de40b6836700f902de2368069016e0b7c47482a7064d02de0418153033a11b446188c100120b7c2a080ab11263f642918af8816702cc1a080b30106014c0a9819d116e40e445c408381060d0404180b70182373c05687010632107c18d809f00a6067428680e301de033440888a5026a018418f40cd9b9e0b7c0b986868183020c1a0816d016e020c0a9819d08da030440f81ad075e0f6c286831901de204416f807d20523a7476140c1816e020c2368701035902de0418341016e373c05683cf0636020c04f805308c2054c0ce88b911660d8c06088a101de06aa060c36302a6014c0ce88b91b9e02b41e7846105be1a047798136816f11b403482fd02da020c04f805308c2054c0ce82df0cde02ac0568173079e02dc40988571a92053417788510cba2bbc1e08ef306d22bc205bc42101d2051c330865b0d9e1b842cd8ea71c2204ac441408382a6067405980831b9e0c6c056841f016e0334060872b02b62562066c8c30476228a05bc0b30106373c056841f02a602dc47480c18636056c4d040b785be02ac21984e90166020c6e780ad0102107c1e78d47072e0c6c029846102a6067440a88c3117a224c7ec85e3065e171c17680b70c9e1b6435086610c921cdc061814f0c4207940718381026a3b7c76c806101823d8c3db8779019d02de6a38397086604245b0813d01c60ab4030814f0bae198426d8346810702cc23681ad05fa0c040b6846102a606741e783db083e020443088150e56210c16f80ab00fa0bbc04e862715be2b3c32e825d1aaa1a7477982d102b21f1c06185090106423a040c065010102ce0298153033a22c4474898680a7014c05b9039016e027c06680530166118438e809f1b9e02b41e781491a8e0d740ce88c9103a0d8c82380e3035502de0668d4701660674219846d00120b7c05b8835054e2052066c05301660d740ce816d019a40e404f871d103903360b680530bc602cc1ae846d10be002437682df0cde01f2029c0b306ba067402980cd0682067402988e10166351c219846d103e02dc03440cd9a8e0e5c0a488e11366230c43089a1208e15240718e290719014e059835d033a10cc0b6802705fa218443c881f013e0ed46a4886700a617ec19a83bf1eca2bc205bd047055a175c2ec8353081502ce05b8dcf015a03a40a480b306ba11840ce809f028e199c39780cd00061c744648363035d03362368069016e373c056814911c202cc1ae82df015615040b08326816f02cc1ae8433013e064481785fb1dda0cd41df8455016202dc7b280ad01d2051c33086630d9e192c39e8317205a0d54030805709fa03346fa836f1509064605981a9207202cc0d483b50602009c1ae819d03720b7c0c88d49095e259a0c8c8cb0a92064445641b98156150480d8326835302cc04f871d033a0d7405980270352027c230846d11920d8c0d781ad835a02b20d7c3cf01d206ae0a38ef30cb906a64e18d4911b502de01d8554816711b4034819d06ba02cc47081491b9e02b407480b7067a0b7c0d48680816f26cc4d088c30a9202da059c19d004e02cc81785fb08aa02c405681ab01d209fc46140b388da02cc0d581ad8cde01a20d5c46d00d202b4090835d033a0b7c03e81a981d2178c2ef8e11118102ce013835d033a26cc4d088c301660e24741419d83524314221819c835311b4034816b067a0b7c05587690d01058604e83cf01d2239c0a3852502c219720cec43f078d06462f48320830f166c6ed41758b360d0a0b9c3230e26175a09bc6bd026d05c634a8a3a82c3117c4e1412f86c20e3a08ece83016217ea081cb2b17e6) (q (ReplayFast.packedGroup 6 0xc6003803100d6000a018c8e9006101ae02982df1072020472f810d1d4e175c39b836d09ee196c166857c8063001c00180530062206c0b780811d4e175c35b84f7116900c62f1904100623a9c2eb84eb09ee0c0417e807b05da33bc65e8a730382047a018c2ab023100a621d84e90bae41942c44007800e008416f80310052059c068889f0cae03c403580ac81a30b7c0788118805300c4180800705be000c03e82df005100c6001803101a209bc16f80d881a300c40038003022e0b7c06b805701e213e40b182fb0b6100c600382df004200c4068883f1e7e227a068c4031cd2203a018c4eb000500a62de842d1d4e175c19985b0800f0344003803103de008432b80ad01e2059c17e830101fa07942f38029021103f60b3810905d63b0407e83d4821310741ec88c481ff06947de859081e30aac15485d71b223efc76440d18062000c0f780d101ae13e427b8fbf2126388c13780d583de1d1480b80d480af14d46d380d700ae03dc02440b786120ba405b40e79ef61e0c47b877e81b3014c06880d709f23efc0f481a50305035e7b185d7055a3b7a068c43b08163f1c09a40cd87d2126444340cb822e05746be813480e3189c1c180810cc20ee475385d70cb613dc0ea88fe8063001c0108031084a0dfc32f40318bce41044314007800607bc731865f1a5e106c05685bd1d4e0ccc08c400380a6001c001803110ea00844ec82ed00e2235c2f48d3680e320043fe82d28063014c0038003004227642e380311ffe235a018c00700a6008400189d905da0b7c02885e913aa397c17987350d3e030c16b81e504ee01c4180803080e30bcc7bc400380060084029800713ae0b7c4a6807120c1027e13d80d880e30084029800705be1b8c4a6400380a6000c003807111aa014c16f81b3129101e6474889880070b7c038800700f2014c44c8e590e4a000c49a407180e2059c16f8117000e014c6d3853501ee0aa4179907d02ba10e405e8067067e124c24e87a90a7a0bb4258407180a6001c03882df0e0a2522038c2df000e014c03c8839013e24d2003c071019a001c0108657015a107406589db0c3a237a065c0cd0cae02b420e83cf00e2001c22e80cb11b617a417785c71a5a044409f85530cd61d041be832d0d720e5c09789c280e3033408b8167000e0b7c02880cb1012201c179907d005e02f407b807113163cca066c007019a21e40108e6913b5033600380cb85be017e49180508063098465e400780be001c0188e5f0e761bbc06586571a5e02b2065c4031cd2207201ac2ed0bce10742e383bd0e61001e16f80071cbe0bb439a873b1b2a1a7c272878b0dde187c01a8da70cae038c056841d1f560f8c1b780c3029e07ec49b40359cbe1cd43c5861f0d3e365417682df1cd2030c41d81fb0299001e0658da70cae038c056841d0976179c22e85c71cbe0bb43988735074a1e2c30f851f1cbe1cd427283e3061a1a7c6ca873705da171c1ba859f0b3a0f3c2f3838507c2053c0bb80c304f6021401a8007061d032e16f80b39cbe1cd43c590611dea39a441a40818b3616f46ed80ac80bf0084040805f11ba3cfc175887b1baa195c056405f85be017c32b80ad02263c4c44f405f8bce017c41080b3107d020616f8021010225442f390411369020604081670bb60dac056408185be008403fc05f107e0344431405f884a020425d893a80630a2472f87350f16187c176869f0186141439d86ef1b2a1c641c28e690bce117443f846f029a052c69783f5074a01fc01880f10d721944187405d8b763c72010c0211fba0a843908e0316ca172c21d84691e360bd412c8067083218a402f801d0896017412783011ef101ae17580cc804341a4010402985d6202a010c0cb004201ac2e582f50c5217c412c82df1b0a02b406b805300521d6c43a8873105a206c24082eb0a46097c8068cb906022faa014cd85015a0b7c029818700523cdc46b40299ca210dc12c8053030600a44c880e7206500a6291825f04b239442eb843700520eec07f8301046e2f8c5d081a7171903fe1668ca881af014c07f883880d70bdc31685cb1e8e11446c280ad05be008478d80d7023a1594033830100fa01ac1f2840d02ca0c4c0c38108822736cc83040cb9b0a02b42e582df1e36044c08e80cb10ce207c43c82eb02220e947c440cb85ea172c78d80ad083a0494790881d0196205a092c07d0342203a08ec5cb05ea18a422882590ac2159478d80671b0a0b7c010805301ae0c0403e806b07ca1a0c1e5840d02ca092c1898109055637742c6874280d7114422584450b9611a421b848300d605e40be8198822736146f680ac82130c0412c82df0bae00a41dd80ab0589035e17a86d301ad034629180a30762410a010c05301a200843fe80ce804300842cd80531bae1cb436881090eb6033a084cd850dc202b207fc0531b7d039e2f380e9079e109c08684890296197434e8e19057e0b0c16b40d19b0a02b4010859b01a2039c2028f13103d039e6c28db701590346010859b1b0a02b42e58f4701a210143b180ce81a317846da40219b0a0084067c5cb1e360bd403381da819b34bc22786e8819741841d287b0817f42642e140b797c642442fa81c317f502ce6e2905e813f014c04f842507b1027e81c894881072b94657820119fd02068368dc080a7014c2198081004e1c6a040c0530882) (ReplayFast.packedGroup 6 0x3a40a9840308fd03a6003846d102203a40a9409f800616dc72d8fdb11ca247c134826d007a138c07240359f2a175c2fb800302b60524182891f013e0302010c0ad019e02b420e80070cbe1b9c6aa8021006a3b044564035827a0084056841d0cbe1ba43c586e71b8e03cc0038dd70b363f7472f88ae804304f401080f3000e1e1c056841d0cbe1ba427281590dce371c72f834511bd0086056841d0cbe1ba4079878b0042377c7ee4021815a107432f86e90f163654373869d000e00d408d8627113e09cc010411b815a10741378124806b02b420e865f0dd21e2c6ca86e70d3a001c31380350236227a01ac0ad083a197c3748d950c4e1e2c373869d0236001c01a889a81e7058c056816102aa03ca0b1c0ad000e05846f6881082c3000c23680070f2d0576020803f0231056e3c285b700dd05660bf8179017d054e080816f165502ce0598152824b3f3c0924155a0e611c2079c41d0806160c23940b3816616dc7ed821d0a6e3b7407985c9050e03920a9c16f00fd053e78f8dd4829b0a64589413d9e2602b2094cdaf17c60a3c5ea411b84d2008208bc7890006396c48f8fdb113e14c41d58e07086e39d2010c003004211ca082c69905a1034e2cd852c80e703e42de84f31abe0462037c17f02f2044a030c16904550096011831106720412003c0250f42001a017c2f3005d0096179802480b72f8c5ea82bd174900960038167022e016c039806100de18040038167022e058c08d814b04a6365437484750de2262c3e787cd004901860038117027a04d420d8e2680b70bcc0038da702ce016c69a8be317de0aec5ea405b800e059c08b8163016214d40308da7007e038c235800311d6016c18180ad04b634bc6d783b70de6166c326814901a605e41de87dd067d027e00182af042d016e1eb85c9013e016a093c5cd066d03960a484c50271027e21d85af0b920d2a003c00702aa027c6e086eb0cb61094094809f000e0394734809e81cb10941ec8962813f001c0aa809f0d5e0812067c0ef1b31027e0038155000e213c23783b3108502060018be880d7039404f4063888e383202fced11af2175a003c00704de0bcc09240218042375a016cd950d3e1e2c02b402180be166c07182770239001e003802105ee173c0168807019e001c01082f70b9e00b443c89171e6226ca003c007005a0084001875f1ed2179c23a8f330dce1ba441d869d1b2a1e2c134814b029a018c6eb85fd00be038c04b859b0a3a09dc11582270b32350c0c6818f033e0204240825680c705342f385fd012e1ac202fc14d0bce17f416482da805b00b43128020805b00841de80031b0a1e8c056807d06fe3eaa003c02105ee000c2e5862d000e18a41828d9108a24092010c06b00423704375865b0dce371c02f8425000e04340ea814f03de054c0c480630292044c09385951ae2397c0164153922e026448c414f8042017c6e086e91b2a109431383d9126d017e035805e8173080405c414980063e5a0a3c0031fe904fe80e83248273000c44e4069800601a209bc00304cd04be00184b48257000c77f412580060c1208fc3ef03ed047600182b48233000c15c411380060aca084c003056103f600182e681ef128410740f180061c0a06cc0530c89035e001835681ab07bc3df40d18512168a065c2890b0d030e12d85be8183000c26e40bf800617ca05ec17909dd02e63d7844c816b0bd47ea40b385c20e8a03fc2e10951017e01080b300be3704375865b0006001c03f8ee3021a246c0c480631f2e19542e48d71133101fe0038269077a179c05a405f80fe017a05acdc10dd23654373869d084a000c79c814b0d46025c0718224816739a40104081817a019c05a402180d6008443d8879010207bc04c4081804220ec05f885e80430084035c2f3000616dc72d8eff060a247c134803d11c5008600182f3060a09a41de8f330042017a02bc5e30006015c85240638006038c07482b90b7a02b202bcd8d0c3e0b6413b859b0a3a07943a84021816620fa003c59b0b7a1014056400385c2001c029802100ae276416f805100c6000c0b382a711ad000e03182fd00a6000c003805705be0144137802113b221d417680d712260204753406380a6000c003805705be09bc01089d900a220043fe806310ea01ac038c74911ad01ae1798117005e356c07b80cb00d5018e029800700ae0b7c028802113b201c403188d680e3014c003805705be014404e88010ffa00844ec82f3005e002c1768a991afa388c5908a4d02462f62031ceaf0cd6365481489ae80af008402b800700c6237c16f81b300a1018e010800700ae0b7c02886271b2a1ba43788999000613dc21b8dcb00e2175c20b887d055a059c09c4057800e015c16f805100c6195c05682a705f2230a035c13500820352031ce69000e0b7c0288057103e34b43358d952052218202bc003000e0bb416f85c70bd2014413782f30c4e197434e8dc7018618840f2854704aa094405c806b055602ac1ea40319b92397a003c0310042014c003805711b20b7c4a680c11361015e018802100a6001c16f894d0006015c43b80811d4e175c48a84f700c609744ca83c31361026617685e31cbe1cd46ca869f0f163bec0a680c31b1a17f404c8746805309ac7b184b7005100c6068803080af059c08b80571e5d035e166825d194501ae7538fc30bad)))) (q (q (ReplayFast.packedGroup 6 0x2a9200dc6af127500560a88e76800b001401480151fb614e42db806f1cb614dc17184572156008424a8067031240bc27f4015805200142db806f1cb60b8c134830505e60ba47f7801b02de087407483ef013e171409980ad003e349c00a80b1006a17a430d873b0dde34bc6e18780806b00c44024029800a00a42da8fef01b500a600282e304d20c141798fef0036175c48f810f00523d6c22b8433009a1354080802301a21dcc3a487c48053183c6c882cf0bae05bc21d8e65013e104c0088067004a24a41e2813a804319c40a4401b800a0b8c853401781520bfc4c883af135900565878171018a032453b400580e20054138800507a2005c18e84f900b23cd40334017800a0054038818904e201ec002801504e201c41e8801700ba0624001812f00363e4c053803f00c200a429d4005802e005403882710009005e00a807103120a2400b8271034604847e8843b00e602b401083cf0092264c3fd87ff083e3d541e8805d0112059c174811b08c604446fc866b0cda365434f84e50d2e00d404d80bf04ee015c4ec85e90b8e154c35c82dd058e0cc4042810480af20043fe85cb1fba38040a1847b1bba157c4df40059eaa00141e8404982da04a2014c5110091005e02b801504e202640c480b7005216b400b80fb00f616b422a818900a609c46fb86a70b0a1b2200bc455085206240a38f85002e0034399813f03c500a6214805302da00a205bc0150132015c02982711eaa0c140b6812f00ba006c7c88f93014e3a3c01f835d01ae349c29d8511026d029e0c4827103ba08f46938136803710cc044805d031204240a3827d0036003401184a303d6029c09b409980ae11b400480bb00ad01ee22a842900a601ec00580f2811313b4778407b88aa014c23286a7011218c202bc01500e2015c17983d080af01c4001832b016600542a2818900ad01c60598441001101662e484f9098e12dc71e8589031619f202bc05901c6015a02cc107026209dc2cd811280af179c0c48109023209dc2cd8dd70c721c9404b869d0d8604da024cf4d044100b608c80df022500a607c8114802b00a405b80150166244c0b5888b01761d2448d4015805a09cc01480b7002a05b40b580531e4602ec02b82e90ad607bc02c809911190056016801500f6001c0348124805b00a40168917016e012448d85c700e2244c0b6816b105e3ffc4454071800e0ef4796888a809302ec014802d0166244a016c049016e00a40b580ed00a601c4134830505d2016444685c71b5603ac39a802d1101016608681571aaa0162076c0bb009301c40908029016e05bc00389110092245438c8902809302dc024832a80e300a405b807102da05ac40680bb11d220c205dc053065501c601480b700e201ee01480ba80e3059c003882c802b189400a404980060bf42384029816e00a400182fd08e203b2014d0af00520cac13480b702d605b418286b519d6098c0e0804900f629c2024c81d024e21ea014c029016e001c1958167215e04f2014c32b016600a403889d8805302dc0b780b306560024134843b03de04ac2b5810f09d203fc0c7818d01320cac134843b100a14bc014855103d600047e08048825704ac47488d504c60bb437f412b91b2054c17586fe80f70d7403d412585e63c8a02cd04b00b1015e174882f10623b3439a8d950d3e1e2c6e68057104902de09280b6824f23a443c40b7816e09a409580b3024e053a095c0b701760bdc3b540b78166104405b813d059a04aa0a9c26313ad053e0348302827b21dc43a83851b9a397c13b88490e6a04766ca878b1bae166c70b811c825701a45eb40b784d202dc094c053061502de05b8129000618ec6d38e0301c602cc48a8e5d11e904a605b82690606049e17980ba824b014c85340b784d202da05dc0b30175046e01888d681db02cc00440eb9d4203b444640db80620022026c3d3085a11642da833914b213d407586110c1e3d5c82c804d1a62112438680db024d045e2368008821f007400780a7202903ce2fc8630811302242ea40e581f210bc2de807301ca352c20b8d7081cb046408e82a31e9102ce01880b301c303840728403136e3b046aa86e716f1039607080070d5e230a070c03101c2100c35780e51e7e195c43140e59b7a258a070c031000e1abc4628dcd1cd2228c32b881481a7373446e40cf806202ce6c2844080d708046584035821e01aa018c035004202b4003846d016600c407780e50876033c01080e508da001c01a80b30a9a02b401880ef004e04a2067cb691b5e038406780d281cb02b401880ef01c900c62368007004200d40798117016602b48348e3105d210740038dd50061045e05982e3006606043cd879d0a9a38fa072c46d000e00d401080b302a5033e0088024813f3994777860e806b02b4067809f006a00847f780ad083a197c3748d9501ca0b8c134814e81cb001c23686270301027e01a80211fde02b420e8007006300c44574035806a0084056809f1cb603a407186f5043a17247ca85cd0b6e01bc7ed8fef01ca413420187e081cb02b40729073025500d6010809f1cb603a4071821d0b9217142db806f1fde001c01a82e9004202b420e80070cbe1b9c3748dc71b2a13941f18627022e17a430d40e98b6e08742e481490b9a3644037811d1d920a1c7df80232099027e0108fef015a001c236816f013e) (q (ReplayFast.packedGroup 6 0x2402c8003006e003402d804b1ff6004a006c005000600dc391800d004a02b402c8102804b003401580590072001400180370e4600240a083f307e210bc1b3400f800a0092006c037000a1694136801100b200dc0028dad219a002c2d28003001e00340368009005601741b386030c12014c030809503da145c18482f3048205141d6841513f1018602c80050012004c015405f80be018414680b9167501863028abc80bf16e40fa81fb051a2b2202ec059006e00ac00285a500061f546d690cd008200140048be304da084c0918a3b040229a202dc891023e144a028c42b00b60a340284045808a0174665829519f90176022829b051a338a02dcc9b15b607cc63e402b80b200ac5fe4059804e00d2028c5b9168101165ba8b5b051e2d8a01cc045000a000c0048033002a10f401b802b007201642d290cd0082016c57c8cff03e6324c0288d1f03c208fc691405b800a000c0048033087a1dfa02cc02b006e000c00a8045000a000c0048033087a00e46608af903e6324c67f85d700a3000c25f8795033631a414f82bd19c90116008803701e2001400187d51e1e1234247800f067500de01b8043800a002401980fc8073096c3bf4037807200dc0158003000a03f43a78283050a165c3068459008a0ffa01cc02b003100de0158005001200dc01e8039058900f600280aa806f0014004802b006e016c118822f060202540298042806f001401b8231045e0c0404a8050806f00dc00281bf01f900de01e8005012a00ac00482fb05fa03f4304860300b6017c02c80370e9e022c179814513e607c201bc005001216cc01b8b3680b3001400482fb00b60254106812d00b2017202fc005012a27fc500829100bb114c04982f301b9016e02d820d00ba017c10183491595017e64d828b195101760fe885c80b703d41484037851a00da02cc9ff0ede277a02bc8db0a4a230a028c05307220eb40118b8a807b001404a802b00a603f4013805108b2183428c8091007a08c40214051873e083401580050012014424b80c30422023c571829315590146002839f0006224407e81ed0a2e009c04a8053045e010e1c883ad00461cfa01ec005036a0022015c0050a823adc0018281000a00240198279004e2f52012c26d06ed008e0128023073a0e9c4d6402587520ed41de899c804726f41d9899e803b014c6f3400f801e00740028009006605f40bc817f0956181c011825b05f619640128c39190207e4672402582f60aec7b94023803a003c0028009006605e40bf84ab0c0e05f406a8cc516ba0a2c2618c4e803b00d4007c00f02f205fc6f1400f801e00540118771003a0bd43e183f90b8e1eec0128f5b1ffe1d2a012c01d001e0014004849d02fa05e4249853d04860d9200ec005001205f40bc817f0039008e002800902fa05e40bf82f3003b3e64011809d15ce2b5a007c005001205f40bc800f003a09bc0528dee80470014004817d1f3202745604015802a22ac011897302d6373c0118973002a22ac0b580251096008c4b9805302021ed458f4015804625cc00a84550056255481784fa805700540118973004a212c085833d084e019406c895e802b0014004802510960274220897b0f6a0bc400a4025800a002401189731eb605b44bc854112be149c83840238166001c45584031fde25ea010c005036e002200fc149027242ec0cb401b8142149c2a080ab15d50066002800900320c040104019800a039c0044011800a004400f80a50012124400c8023005609b400d4023804a001424d84910a7d006600c8023000a007c0088fca804b001400f8009004a019c24d826f0aba03dc2ab83c102de07b486a401b832e006c01cc30102bd00ae00280090022124401682c50006066a012c02b010200e40158011093e008c14180251dbe04d47b181e900b500e60158be9006b001407e402b82ce019c01a8635005500d6002800906b6009c194402b82da0d6c015831109e600d4018878111d22002015c491000a126c2a180090022066c00d830101cd006e004801b00561002017c43b1aee3d8a016c47d044e002200dc2291f02002602b802f00361ea40168069001200e401e80508073396c01c8043000100f60178057005a00244a68e5f070a1cd413b811c80730c4463c86c4805f033c018842d07a6006c18880e10b6a116401780031cea3f6c63c806300de103c2878e06805f00c406780e1000e015c0c0835f0071006e00d802d00b200c2016c4410006015c01780510002361405687a90f5600b42cd8dd70e5a1b443708345107100b66c280031fba175c0ae8fbf005a14540a3402f800616dc02f401b803600c40048057003600c44a6803d00fa059c017403d803602b40188057129a01a43d4803d00a2397c39a8be51b2a1e2c0a583df1bad00f67ed8e5b0b6e01fc472803d020600ec7ca80c0805f1d2444c401b80ae10b419c801b00b2253400485bd07e203ec028805700f2015c3d487ab005d016619c80b28037015c00d80e502de001c4a685bd085a0fc40718eba80370024003801b00b21abc4494059867223a4028405780ae0fb47f9843300a6016402e80bd016a045a02ec5ad0d6616f43214059864e015c7f6859b1f0a038c098405793f6014c5f4404d81660fbc01840498156100201fc14d163900ae118822f062900a6686802b189100865c98bfd0406) (ReplayFast.packedGroup 5 0x3c94137801c80231444002806f007e004201dc03b008900fe029803d000a018c219851102fa131402a802b0bb90046288805f007a0014008802706020114262803e8023019c0388511000a1314022805f02de05f4008406780ce01c6288800500df00ec6b2406d84620eb400b8af6807f00fc6174067807a0014031c26f185d017e10d8004804709bc0274017872e008c1c9801680671d5401983b51205016e28884c5008901462918652808f144400f4041800a00c62b18077043e06da017c0470009007e0438004803713146174007801a000c031801f00be00c4037804100e201b402184f903c2016c02881cd047e00bc2c4801b0596001a02fc0670a3a00c400180710086018c264805b00bd019e037800b0a1600c4001807100c6010c033820100f1019e033804280f32b741468a88809b2b1c0fa8af88063000c0388083003f181c01f401b8036007c6548c9b051a2d3200fc01f00620a345a7856d169500c6653856d1955007e64e856d1931006e00d85710aea2dc466f828d19ed006e67a801b051a2dbc2b98b72803733742b98ce0802b2b74544829515f9001e0038033000a014c00a88790036217a003c007019e21ea00ac0071fde21ea003c617007200c40028007002a007c43d8dc10dd2365481489b4803f0bc471088e90a66395c43c4015800e01e400a8039006211b41f7801e800f01e400a8039000e01ec026881c80f700e40038e6911b901e601c800701a600e43a486af1369006e0f7801a809307bc711400983de0122002c005001101d60f78fb8808f07bc023407383de01d2038c1ef0fa901be0f790cc80db07bc2d2406983de27f2033c1ef198901960f78f6c80c707bc6d6406183de1c1a02ec1ef0129016e0f782a480b307bc0cd405783de065a027c1ef0a8101160f78542807f07bc07e401b8036002201cc005001200cc04e800500a63d7a019c005015626b4002800901460034576402584da006200fc00501ca00c44eb88e913a900760028009001e025c6178019800a00642db8f828033001401284c5003200742f6801e803b003c01284c5000a3ee400e8000804b3f6c00cc00f000a013a007c003004e003c00c8005001200cc01382790195006600280091eda3dfc1bb84bc801f0094007803d000a00240198019095500960078027000a002401980030072164c69a80248073000c140400f807a000c00281950326415c00280090066000c383894f001e3db482783f30b82011405681fb01de081a01bc26f00190046008808c8057004470340198c0e0062012c02500560a5c16a402b97c20a745c14025807e2ca2009c0c700ad003601a802b000a))) (q (q (ReplayFast.packedGroup 4 0x5601e826d0022003c0024007800e005200dc0070059005e003830480130094003806b15d1000e00d8004800300040088003000e00240024003800e0044002800100ee3e6c0014001800200440028017042a006a00bc007000a0174117823104de005c1d68d088003001c0088005213600a40458049000100960038d0c8043001c014401b800e17aa007c003000f001c002400d8036348468f8571197d001e01b8011007a003400380e6801b003c753800c8037348c660856d0aea330a00ac01b0059000e0018cb4801f003c01a400384b61e0c010804d15da000c021800715fa005402c848f20f62b741478ae48043096c10081f31a1a324c02180071a4a0094025829f004100961008d0d0006096c0038d25008607cc6498059091e41ec672828f19fd0056021804b053e0052011c00b00ad0086672829516ed007617580128037145c2c4401180360014011805f0036001401e8011060200947c3401b80be006c0088005003a009c018401d8036004401e8005009e01040668065000e3a9a00dc03d0022000c0104011807a00142888011009e011401a826f00360012008c05f004e0044179830500be009c01d82cf003a00440b5803d04de08bc036403b8a2200142608d6504de02bc1c38010803b1444002803b00be004401382f300e2) (ReplayFast.packedGroup 2 0x15c001800b008e01a40074007802a000c012801f0022001c00481b1047a005a003c005000e175c00d84c9004500260088025003e000c00a800500c205e4004846d0866175c2ee84c90056145c006400986b200cc0044025802a00142658074803f3e6c001c011002a00bc001401b803e006a006c00d0071)) (q (ReplayFast.packedGroup 1 0x82000c001002a001c01780050006017c030801908da01cc0b6816b015a09bc01c826f00b6027457c83670026014400e8942800f00540028007097e) (ReplayFast.packedGroup 0 0x44000800521a2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22344 : (runProg 6 (evenMask 217) (s22344,get4 s22344 0) p22344).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2169 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 15] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 30] [40] 0 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h14 h16 h27 h29 h30 h46 h64 h72 h78 h87 h91 h92 h93 h96 h102 h124 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u32 := (R u96 Z1625 96)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s22344 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4704,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1111,Z6304,Z1111,Z1111⟩,⟨(R u43 Z2223 43),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R (R (R Z3184 u30 30) u46 46) u64 64)⟩,⟨⟨(R u1 Z206 1),Z5195,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1302 u91 91) u93 93),(R Z6907 u92 92),(R (R Z1302 u91 91) u93 93),(R (R Z1302 u91 91) u93 93)⟩,⟨(R Z2486 u128 128),(R (R Z7587 u64 64) u128 128),(R Z2486 u128 128),(R Z2486 u128 128)⟩,Z3500⟩,⟨⟨(R Z508 u78 78),(R Z5391 u102 102),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u96 Z1665 96),(R Z7053 u16 16),(R u96 Z1665 96),(R u96 Z1665 96)⟩,⟨Z2681,(R (R (R Z7767 u64 64) u92 92) u128 128),Z2681,Z2681⟩,Z3800⟩,⟨⟨Z894,(R Z5790 u102 102),Z894,Z894⟩,⟨Z2012,(R Z7296 u16 16),Z2012,Z2012⟩,Z2872,Z4236⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4936,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1142,(R (R Z6530 u64 64) u128 128),Z1142,Z1142⟩,⟨(R u43 Z2246 43),Z7426,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3237⟩,⟨⟨(R u8 Z263 8),Z5238,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1340,(R Z6928 u16 16),Z1340,Z1340⟩,⟨(R u113 Z2520 113),(R (R Z7642 u64 64) u128 128),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3593⟩,⟨⟨Z565,Z5438,Z565,Z565⟩,⟨Z1771,(R Z7180 u16 16),Z1771,Z1771⟩,⟨Z2748,(R (R Z7847 u64 64) u128 128),Z2748,Z2748⟩,Z3866⟩,⟨⟨(R Z986 u91 91),(R Z5821 u102 102),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z2055,(R Z7316 u16 16),Z2055,Z2055⟩,Z2965,(R Z4340 u102 102)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4982,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u87 Z1188 87),(R Z6748 u16 16),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u46 46),(R Z7451 u92 92),(R (R u45 (R Z2312 u13 13) 45) u46 46),(R (R u45 (R Z2312 u13 13) 45) u46 46)⟩,Z3357⟩,⟨⟨(R u8 Z354 8),(R Z5288 u102 102),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u27 Z1365 27),(R Z6962 u30 30),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u113 Z2553 113),(R (R Z7684 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3675⟩,⟨⟨(R u109 Z657 109),Z5494,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1853,Z7223,Z1853,Z1853⟩,(R Z2784 u102 102),Z4056⟩,⟨⟨Z1006,Z5846,Z1006,Z1006⟩,⟨Z2083,(R Z7338 u16 16),Z2083,Z2083⟩,Z2992,Z4464⟩⟩,⟨⟨⟨Z141,(R Z5034 u102 102),Z141,Z141⟩,⟨(R u8 Z1217 8),(R Z6808 u92 92),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R (R Z7530 u64 64) u92 92) u128 128),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3454⟩,⟨⟨Z455,Z5314,Z455,Z455⟩,⟨(R u96 Z1558 96),(R Z6997 u92 92),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2651,Z7727,Z2651,Z2651⟩,Z3739⟩,⟨⟨Z774,(R Z5630 u102 102),Z774,Z774⟩,⟨Z1890,(R Z7251 u92 92),Z1890,Z1890⟩,(R u87 Z2828 87),Z4108⟩,⟨⟨(R Z1040 u92 92),Z6044,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R Z2176 u46 46),(R (R Z7360 u16 16) u92 92),(R Z2176 u46 46),(R Z2176 u46 46)⟩,Z3105,(R Z4648 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4716,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1127,Z6336,Z1127,Z1127⟩,⟨(R u107 Z2228 107),Z7406,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3203⟩,⟨⟨(R u65 Z225 65),Z5203,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1307,(R (R Z6916 u64 64) u128 128),Z1307,Z1307⟩,⟨(R u49 Z2505 49),(R Z7599 u30 30),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3517⟩,⟨⟨Z512,(R Z5396 u102 102),Z512,Z512⟩,⟨(R (R u96 (R Z1676 u92 92) 96) u128 128),(R (R Z7058 u16 16) u92 92),(R (R u96 (R Z1676 u92 92) 96) u128 128),(R (R u96 (R Z1676 u92 92) 96) u128 128)⟩,⟨(R u49 Z2700 49),(R (R (R Z7786 u30 30) u64 64) u128 128),(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3818⟩,⟨⟨Z920,(R Z5795 u102 102),Z920,Z920⟩,⟨Z2021,(R Z7300 u16 16),Z2021,Z2021⟩,(R Z2888 u128 128),Z4252⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4944 u102 102),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1146,(R (R (R Z6568 u64 64) u92 92) u128 128),Z1146,Z1146⟩,⟨(R u107 Z2269 107),Z7432,(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R Z3260 u128 128)⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z5242,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1350,Z6934,Z1350,Z1350⟩,⟨(R u49 Z2524 49),(R Z7648 u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3620⟩,⟨⟨(R Z588 u16 16),Z5475,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1781,(R Z7186 u16 16),Z1781,Z1781⟩,Z2756,Z3875⟩,⟨⟨Z993,(R Z5826 u102 102),Z993,Z993⟩,⟨(R u8 Z2059 8),(R Z7321 u16 16),(R u8 Z2059 8),(R u8 Z2059 8)⟩,(R Z2972 u60 60),Z4350⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4986,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u87 Z1192 87),(R Z6767 u16 16),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u109 Z2320 109),(R (R (R Z7460 u30 30) u64 64) u128 128),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3394⟩,⟨⟨(R u8 Z365 8),Z5294,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u27 Z1415 27),Z6971,(R u27 Z1415 27),(R u27 Z1415 27)⟩,⟨(R u113 Z2557 113),(R Z7691 u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3688⟩,⟨⟨(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),Z5499,(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46)⟩,⟨Z1863,Z7230,Z1863,Z1863⟩,Z2795,Z4064⟩,⟨⟨Z1016,Z5853,Z1016,Z1016⟩,⟨(R (R Z2099 u72 72) u102 102),(R (R Z7343 u16 16) u92 92),(R (R Z2099 u72 72) u102 102),(R (R Z2099 u72 72) u102 102)⟩,(R u124 (R u107 Z3028 107) 124),Z4596⟩⟩,⟨⟨⟨Z161,Z5041,Z161,Z161⟩,⟨(R u96 (R u87 Z1229 87) 96),(R (R Z6828 u64 64) u128 128),(R u96 (R u87 Z1229 87) 96),(R u96 (R u87 Z1229 87) 96)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z7563 u64 64) u128 128),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3460⟩,⟨⟨(R u14 Z472 14),Z5322,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1572,(R Z7003 u30 30),Z1572,Z1572⟩,⟨(R u124 Z2659 124),(R (R Z7733 u30 30) u92 92),(R u124 Z2659 124),(R u124 Z2659 124)⟩,Z3759⟩,⟨⟨Z810,Z5637,Z810,Z810⟩,⟨Z1944,(R (R (R Z7264 u30 30) u64 64) u128 128),Z1944,Z1944⟩,Z2834,Z4190⟩,⟨⟨(R u87 Z1071 87),Z6072,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2201,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),Z2201,Z2201⟩,(R u45 (R u29 Z3121 29) 45),Z4668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4924,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1131,Z6452,Z1131,Z1131⟩,⟨(R u107 Z2237 107),(R Z7413 u92 92),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R Z3207 u128 128)⟩,⟨⟨(R u65 Z232 65),Z5213,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1315,(R Z6920 u16 16),Z1315,Z1315⟩,⟨(R u113 Z2509 113),(R (R Z7611 u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3546⟩,⟨⟨(R u43 (R u27 Z531 27) 43),Z5408,(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R (R Z7144 u30 30) u64 64) u128 128),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2714 113),(R (R (R Z7796 u30 30) u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3829⟩,⟨⟨Z928,Z5807,Z928,Z928⟩,⟨Z2046,(R Z7305 u16 16),Z2046,Z2046⟩,(R u49 Z2902 49),Z4299⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4951,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u87 Z1178 87),(R Z6715 u16 16),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u107 Z2273 107),Z7436,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3317⟩,⟨⟨Z300,(R Z5277 u102 102),Z300,Z300⟩,⟨(R Z1354 u92 92),Z6938,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u49 Z2528 49),(R Z7654 u30 30),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3639⟩,⟨⟨Z596,(R Z5481 u102 102),Z596,Z596⟩,⟨(R u43 Z1793 43),(R Z7192 u92 92),(R u43 Z1793 43),(R u43 Z1793 43)⟩,Z2769,Z3880⟩,⟨⟨Z997,(R Z5831 u102 102),Z997,Z997⟩,⟨Z2063,(R Z7327 u16 16),Z2063,Z2063⟩,Z2978,Z4366⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5022,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u87 Z1196 87),(R Z6775 u16 16),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R u109 Z2327 109),(R (R Z7485 u64 64) u128 128),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3415⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z5301,(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨(R (R Z1439 u32 32) u60 60),Z6978,(R (R Z1439 u32 32) u60 60),(R (R Z1439 u32 32) u60 60)⟩,⟨(R u49 Z2588 49),(R (R (R Z7704 u30 30) u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3713⟩,⟨⟨(R (R (R (R u14 Z697 14) u16 16) u30 30) u46 46),Z5505,(R (R (R (R u14 Z697 14) u16 16) u30 30) u46 46),(R (R (R (R u14 Z697 14) u16 16) u30 30) u46 46)⟩,⟨Z1879,(R (R Z7237 u64 64) u128 128),Z1879,Z1879⟩,(R u87 Z2817 87),(R Z4092 u102 102)⟩,⟨⟨Z1022,Z5859,Z1022,Z1022⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z7349 u16 16),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R u107 Z3042 107),Z4618⟩⟩,⟨⟨⟨Z182,Z5046,Z182,Z182⟩,⟨(R u96 Z1238 96),(R (R (R Z6855 u30 30) u64 64) u128 128),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R Z2457 u16 16) u46 46),Z7570,(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,Z3465⟩,⟨⟨Z483,(R Z5344 u102 102),Z483,Z483⟩,⟨(R u27 Z1591 27),Z7010,(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨Z2666,(R Z7755 u92 92),Z2666,Z2666⟩,Z3763⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5642,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1959,Z7284,Z1959,Z1959⟩,Z2844,Z4202⟩,⟨⟨Z1096,(R Z6172 u16 16),Z1096,Z1096⟩,⟨Z2205,(R Z7379 u16 16),Z2205,Z2205⟩,(R u109 Z3143 109),Z4686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4931,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1137,(R (R Z6490 u64 64) u128 128),Z1137,Z1137⟩,⟨(R u107 Z2241 107),(R (R Z7422 u64 64) u128 128),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u14 (R u8 Z249 8) 14),Z5217,(R u14 (R u8 Z249 8) 14),(R u14 (R u8 Z249 8) 14)⟩,⟨Z1322,(R Z6924 u16 16),Z1322,Z1322⟩,⟨(R u113 Z2515 113),Z7638,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3581⟩,⟨⟨(R u107 Z547 107),Z5414,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1742,(R Z7176 u16 16),Z1742,Z1742⟩,⟨(R u113 Z2725 113),(R (R Z7817 u64 64) u128 128),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3847⟩,⟨⟨Z933,Z5816,Z933,Z933⟩,⟨Z2050,(R Z7309 u16 16),Z2050,Z2050⟩,Z2942,Z4312⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4961,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u87 Z1182 87),(R Z6722 u30 30),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R u107 Z2277 107),(R (R Z7443 u64 64) u128 128),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3324⟩,⟨⟨(R u87 Z343 87),Z5283,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R Z1359 u92 92),Z6951,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u113 Z2549 113),Z7663,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3665⟩,⟨⟨(R Z614 u92 92),(R Z5486 u102 102),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R u107 Z1827 107),Z7204,(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2778,Z3884⟩,⟨⟨Z1001,Z5839,Z1001,Z1001⟩,⟨(R u8 Z2067 8),(R Z7332 u16 16),(R u8 Z2067 8),(R u8 Z2067 8)⟩,(R u124 Z2986 124),Z4446⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5028,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u87 Z1200 87),Z6794,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u109 Z2361 109),Z7507,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3433⟩,⟨⟨(R Z429 u13 13),Z5306,(R Z429 u13 13),(R Z429 u13 13)⟩,⟨(R (R u29 (R Z1490 u13 13) 29) u30 30),Z6984,(R (R u29 (R Z1490 u13 13) 29) u30 30),(R (R u29 (R Z1490 u13 13) 29) u30 30)⟩,⟨(R u113 Z2605 113),Z7719,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3724⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R Z5625 u102 102),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z1886,Z7242,Z1886,Z1886⟩,Z2821,Z4100⟩,⟨⟨Z1031,Z5868,Z1031,Z1031⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z7354 u16 16) u92 92),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R (R u124 (R Z3101 u92 92) 124) u128 128),(R Z4628 u102 102)⟩⟩,⟨⟨⟨(R Z190 u72 72),Z5052,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u29 (R u27 Z1255 27) 29),(R Z6901 u16 16),(R u29 (R u27 Z1255 27) 29),(R u29 (R u27 Z1255 27) 29)⟩,⟨Z2479,(R Z7579 u30 30),Z2479,Z2479⟩,Z3491⟩,⟨⟨Z501,Z5351,Z501,Z501⟩,⟨(R u87 Z1618 87),(R (R Z7033 u64 64) u128 128),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u124 Z2672 124),(R (R (R Z7762 u64 64) u92 92) u128 128),(R u124 Z2672 124),(R u124 Z2672 124)⟩,Z3793⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5648,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1969 u46 46),(R (R Z7292 u64 64) u128 128),(R Z1969 u46 46),(R Z1969 u46 46)⟩,(R Z2861 u64 64),Z4228⟩,⟨⟨Z1102,(R Z6270 u16 16),Z1102,Z1102⟩,⟨(R u43 Z2213 43),(R Z7390 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R (R Z3179 u46 46) u64 64),Z4696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4706,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1114,Z6318,Z1114,Z1114⟩,⟨(R u43 Z2224 43),Z7399,(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3191⟩,⟨⟨(R u1 Z207 1),Z5199,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1304 u91 91),Z6911,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u49 Z2490 49),(R Z7593 u92 92),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3501⟩,⟨⟨Z509,(R Z5392 u102 102),Z509,Z509⟩,⟨(R u96 (R Z1672 u92 92) 96),(R Z7054 u16 16),(R u96 (R Z1672 u92 92) 96),(R u96 (R Z1672 u92 92) 96)⟩,⟨(R u49 Z2682 49),(R (R (R Z7768 u64 64) u92 92) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3810⟩,⟨⟨Z904,(R Z5791 u102 102),Z904,Z904⟩,⟨Z2017,(R (R Z7297 u16 16) u92 92),Z2017,Z2017⟩,Z2873,Z4238⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4937,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1143,(R (R Z6532 u64 64) u128 128),Z1143,Z1143⟩,⟨(R u43 Z2247 43),Z7428,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3248⟩,⟨⟨(R u14 Z267 14),(R Z5239 u102 102),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1341,(R Z6930 u16 16),Z1341,Z1341⟩,⟨(R u113 Z2521 113),(R Z7644 u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3595⟩,⟨⟨Z579,Z5441,Z579,Z579⟩,⟨(R Z1778 u102 102),(R Z7183 u16 16),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨Z2749,(R (R Z7850 u64 64) u128 128),Z2749,Z2749⟩,Z3868⟩,⟨⟨Z989,(R Z5822 u102 102),Z989,Z989⟩,⟨(R u8 Z2056 8),(R Z7318 u16 16),(R u8 Z2056 8),(R u8 Z2056 8)⟩,(R Z2968 u60 60),Z4344⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4983 u102 102),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u87 Z1189 87),(R Z6764 u16 16),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u109 Z2315 109),(R (R (R Z7452 u64 64) u92 92) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3359⟩,⟨⟨(R u8 Z356 8),(R Z5290 u102 102),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u27 Z1367 27),Z6963,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u113 Z2554 113),(R (R Z7686 u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3680⟩,⟨⟨(R u109 Z659 109),Z5495,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1858,Z7225,Z1858,Z1858⟩,(R Z2785 u102 102),Z4058⟩,⟨⟨Z1007,Z5848,Z1007,Z1007⟩,⟨Z2092,(R Z7339 u16 16),Z2092,Z2092⟩,Z2997,Z4466⟩⟩,⟨⟨⟨(R u8 Z158 8),(R Z5035 u102 102),(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R u8 Z1220 8),(R Z6819 u92 92),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R (R Z7538 u30 30) u64 64) u128 128),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3455⟩,⟨⟨Z459,Z5318,Z459,Z459⟩,⟨(R u96 Z1560 96),(R Z6999 u92 92),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R Z2652 u60 60),Z7728,(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3741⟩,⟨⟨Z775,(R Z5631 u102 102),Z775,Z775⟩,⟨(R u45 Z1892 45),(R Z7253 u92 92),(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2830,Z4114⟩,⟨⟨(R Z1041 u92 92),(R Z6062 u92 92),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R Z2177 u46 46),(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),(R Z2177 u46 46),(R Z2177 u46 46)⟩,(R u45 Z3108 45),Z4652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4732,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1128,(R (R Z6348 u64 64) u128 128),Z1128,Z1128⟩,⟨(R u107 Z2229 107),(R (R Z7410 u64 64) u128 128),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3204⟩,⟨⟨(R u65 Z226 65),Z5206,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1309,(R Z6917 u16 16),Z1309,Z1309⟩,⟨(R u113 Z2506 113),(R Z7601 u30 30),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3521⟩,⟨⟨(R u43 Z519 43),Z5399,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R (R u96 (R Z1677 u92 92) 96) u128 128),(R Z7060 u16 16),(R (R u96 (R Z1677 u92 92) 96) u128 128),(R (R u96 (R Z1677 u92 92) 96) u128 128)⟩,⟨(R u113 Z2708 113),(R (R (R Z7790 u30 30) u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3823⟩,⟨⟨Z922,Z5798,Z922,Z922⟩,⟨Z2032,(R Z7301 u16 16),Z2032,Z2032⟩,(R Z2890 u128 128),Z4254⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4946,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1147,(R (R (R Z6597 u30 30) u64 64) u128 128),Z1147,Z1147⟩,⟨(R u107 Z2270 107),(R (R Z7433 u64 64) u128 128),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R Z3261 u128 128)⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u102 102),Z5243,(R (R (R Z297 u72 72) u78 78) u102 102),(R (R (R Z297 u72 72) u78 78) u102 102)⟩,⟨Z1351,Z6935,Z1351,Z1351⟩,⟨(R u49 Z2525 49),(R Z7649 u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3632⟩,⟨⟨(R Z590 u16 16),Z5476,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1782 u102 102),(R (R (R Z7187 u16 16) u64 64) u128 128),(R Z1782 u102 102),(R Z1782 u102 102)⟩,Z2757,Z3876⟩,⟨⟨Z994,(R Z5827 u102 102),Z994,Z994⟩,⟨Z2060,(R (R Z7322 u16 16) u92 92),Z2060,Z2060⟩,(R u124 Z2973 124),Z4352⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4987,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u87 Z1193 87),(R (R Z6769 u16 16) u92 92),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u109 Z2323 109),Z7464,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3395⟩,⟨⟨(R u8 Z372 8),Z5296,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R u27 Z1416 27),(R Z6972 u92 92),(R u27 Z1416 27),(R u27 Z1416 27)⟩,⟨(R u113 Z2558 113),(R Z7693 u92 92),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3707⟩,⟨⟨(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46),Z5501,(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46),(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46)⟩,⟨Z1873,Z7233,Z1873,Z1873⟩,(R Z2810 u23 23),Z4070⟩,⟨⟨Z1018,Z5855,Z1018,Z1018⟩,⟨(R Z2100 u72 72),(R Z7345 u16 16),(R Z2100 u72 72),(R Z2100 u72 72)⟩,(R u124 (R u107 Z3031 107) 124),Z4604⟩⟩,⟨⟨⟨Z165,Z5042,Z165,Z165⟩,⟨(R u87 Z1231 87),(R (R Z6838 u64 64) u128 128),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7567,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3462⟩,⟨⟨Z475,Z5323,Z475,Z475⟩,⟨(R u29 (R u27 Z1584 27) 29),(R Z7005 u30 30),(R u29 (R u27 Z1584 27) 29),(R u29 (R u27 Z1584 27) 29)⟩,⟨(R u124 Z2662 124),(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128),(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3760⟩,⟨⟨(R u96 Z813 96),Z5638,(R u96 Z813 96),(R u96 Z813 96)⟩,⟨Z1947,Z7268,Z1947,Z1947⟩,Z2840,Z4192⟩,⟨⟨(R u87 Z1072 87),(R (R Z6097 u64 64) u128 128),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2202,(R Z7373 u16 16),Z2202,Z2202⟩,(R u109 Z3134 109),Z4672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4928,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1132,(R Z6456 u92 92),Z1132,Z1132⟩,⟨(R u107 Z2238 107),(R Z7414 u30 30),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R Z3208 u128 128)⟩,⟨⟨(R u65 Z237 65),(R Z5214 u102 102),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1316,(R Z6921 u16 16),Z1316,Z1316⟩,⟨(R u113 Z2510 113),(R (R Z7629 u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3547⟩,⟨⟨(R u43 (R u27 Z532 27) 43),Z5410,(R u43 (R u27 Z532 27) 43),(R u43 (R u27 Z532 27) 43)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z7173 u16 16),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2718 113),Z7804,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3830⟩,⟨⟨Z930,Z5809,Z930,Z930⟩,⟨Z2047,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2047,Z2047⟩,(R u113 Z2928 113),Z4306⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4953,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u87 Z1179 87),Z6716,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u124 (R u107 Z2274 107) 124),Z7438,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,Z3318⟩,⟨⟨(R u8 Z309 8),Z5278,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R Z1355 u92 92),Z6942,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u49 Z2529 49),(R Z7656 u30 30),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3641⟩,⟨⟨Z602,(R Z5482 u102 102),Z602,Z602⟩,⟨(R u43 Z1804 43),Z7196,(R u43 Z1804 43),(R u43 Z1804 43)⟩,Z2771,Z3881⟩,⟨⟨Z998,(R Z5833 u102 102),Z998,Z998⟩,⟨(R u8 Z2064 8),(R Z7328 u16 16),(R u8 Z2064 8),(R u8 Z2064 8)⟩,(R u124 Z2983 124),Z4368⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5023,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u87 Z1197 87),(R Z6777 u16 16),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u109 Z2328 109),(R (R Z7488 u64 64) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3417⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z5302,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R u29 Z1477 29),Z6980,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2602 113),Z7708,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3715⟩,⟨⟨Z724,(R Z5617 u102 102),Z724,Z724⟩,⟨Z1882,(R Z7238 u92 92),Z1882,Z1882⟩,Z2818,Z4094⟩,⟨⟨Z1025,Z5862,Z1025,Z1025⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7351 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u124 Z3080 124),Z4620⟩⟩,⟨⟨⟨Z187,Z5047,Z187,Z187⟩,⟨(R u96 Z1242 96),(R (R Z6862 u64 64) u128 128),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),Z7574,(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,Z3467⟩,⟨⟨Z488,Z5346,Z488,Z488⟩,⟨(R u96 (R u87 Z1606 87) 96),Z7012,(R u96 (R u87 Z1606 87) 96),(R u96 (R u87 Z1606 87) 96)⟩,⟨(R u124 Z2668 124),(R (R (R Z7758 u64 64) u92 92) u128 128),(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z3764⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5643,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1962,Z7287,Z1962,Z1962⟩,Z2847,Z4204⟩,⟨⟨Z1098,(R Z6234 u16 16),Z1098,Z1098⟩,⟨Z2206,(R (R (R Z7382 u16 16) u64 64) u128 128),Z2206,Z2206⟩,(R u109 Z3145 109),Z4688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4932,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1138,(R (R Z6492 u64 64) u128 128),Z1138,Z1138⟩,⟨Z2242,Z7423,Z2242,Z2242⟩,(R Z3234 u64 64)⟩,⟨⟨(R u14 (R u8 Z258 8) 14),Z5218,(R u14 (R u8 Z258 8) 14),(R u14 (R u8 Z258 8) 14)⟩,⟨Z1323,(R Z6925 u16 16),Z1323,Z1323⟩,⟨(R u113 Z2516 113),Z7639,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3583⟩,⟨⟨(R u107 Z551 107),Z5417,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1754,(R Z7177 u16 16),Z1754,Z1754⟩,⟨(R u113 Z2726 113),(R (R Z7831 u64 64) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3848⟩,⟨⟨Z934,(R Z5817 u102 102),Z934,Z934⟩,⟨Z2051,(R (R Z7310 u16 16) u92 92),Z2051,Z2051⟩,Z2946,Z4318⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4962,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u87 Z1184 87),(R (R Z6730 u64 64) u128 128),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u124 (R u107 Z2278 107) 124),(R Z7447 u92 92),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,Z3326⟩,⟨⟨Z344,Z5284,Z344,Z344⟩,⟨(R u27 Z1361 27),Z6959,(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u113 Z2550 113),Z7665,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3670⟩,⟨⟨(R Z615 u92 92),(R Z5487 u102 102),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1833,Z7215,Z1833,Z1833⟩,(R Z2781 u102 102),Z3885⟩,⟨⟨Z1002,Z5842,Z1002,Z1002⟩,⟨(R u8 Z2068 8),(R (R Z7333 u16 16) u92 92),(R u8 Z2068 8),(R u8 Z2068 8)⟩,(R u124 Z2987 124),Z4450⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5030 u102 102),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1201,(R Z6796 u92 92),Z1201,Z1201⟩,⟨(R (R Z2381 u78 78) u102 102),(R (R Z7511 u64 64) u128 128),(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,Z3434⟩,⟨⟨(R u65 Z434 65),Z5308,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R u29 (R Z1491 u13 13) 29) u30 30),Z6988,(R (R u29 (R Z1491 u13 13) 29) u30 30),(R (R u29 (R Z1491 u13 13) 29) u30 30)⟩,⟨Z2628,(R (R Z7722 u64 64) u128 128),Z2628,Z2628⟩,Z3733⟩,⟨⟨(R Z749 u16 16),(R Z5626 u102 102),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1887,Z7244,Z1887,Z1887⟩,(R u87 Z2822 87),Z4102⟩,⟨⟨Z1034,Z5871,Z1034,Z1034⟩,⟨Z2155,(R (R Z7356 u16 16) u92 92),Z2155,Z2155⟩,(R u124 (R Z3102 u92 92) 124),(R Z4632 u102 102)⟩⟩,⟨⟨⟨(R Z192 u72 72),Z5053,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u29 (R u27 Z1266 27) 29),Z6904,(R u29 (R u27 Z1266 27) 29),(R u29 (R u27 Z1266 27) 29)⟩,⟨(R Z2482 u128 128),Z7580,(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3495⟩,⟨⟨Z505,(R Z5382 u102 102),Z505,Z505⟩,⟨(R u96 Z1653 96),(R (R Z7035 u64 64) u128 128),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2673,(R Z7763 u92 92),Z2673,Z2673⟩,Z3794⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5649,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1996,(R Z7293 u16 16),Z1996,Z1996⟩,(R Z2866 u64 64),Z4230⟩,⟨⟨Z1105,(R Z6272 u16 16),Z1105,Z1105⟩,⟨(R u43 Z2214 43),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R (R (R Z3181 u30 30) u46 46) u64 64),Z4701⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4708,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1123,Z6320,Z1123,Z1123⟩,⟨(R u43 Z2225 43),(R Z7401 u92 92),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3193⟩,⟨⟨(R u1 Z213 1),(R Z5200 u102 102),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1305 u93 93),Z6913,(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R u49 Z2495 49),(R Z7595 u92 92),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3505⟩,⟨⟨(R Z510 u78 78),(R Z5393 u102 102),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R (R u96 (R Z1673 u92 92) 96) u128 128),(R Z7055 u16 16),(R (R u96 (R Z1673 u92 92) 96) u128 128),(R (R u96 (R Z1673 u92 92) 96) u128 128)⟩,⟨(R u49 Z2688 49),(R (R (R Z7775 u30 30) u64 64) u128 128),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3811⟩,⟨⟨Z906,(R Z5792 u102 102),Z906,Z906⟩,⟨Z2018,(R (R Z7298 u16 16) u30 30),Z2018,Z2018⟩,Z2878,Z4246⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4939,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1144,(R Z6556 u92 92),Z1144,Z1144⟩,⟨(R u43 Z2249 43),Z7429,(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3252⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z5240,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1342,(R (R (R Z6931 u16 16) u64 64) u128 128),Z1342,Z1342⟩,⟨Z2522,(R Z7646 u92 92),Z2522,Z2522⟩,Z3596⟩,⟨⟨(R Z586 u16 16),Z5442,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R Z1779 u102 102),(R Z7184 u16 16),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨Z2750,(R (R Z7851 u64 64) u128 128),Z2750,Z2750⟩,Z3873⟩,⟨⟨Z990,(R Z5823 u102 102),Z990,Z990⟩,⟨Z2057,(R (R (R Z7319 u16 16) u64 64) u128 128),Z2057,Z2057⟩,(R Z2970 u60 60),Z4346⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4984,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u87 Z1190 87),(R Z6765 u16 16),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u109 Z2316 109),(R Z7455 u30 30),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3392⟩,⟨⟨(R u8 Z359 8),(R Z5291 u102 102),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u27 Z1371 27),Z6967,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u113 Z2555 113),(R (R Z7687 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3682⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z5497,(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1859,Z7227,Z1859,Z1859⟩,(R Z2786 u102 102),Z4060⟩,⟨⟨Z1008,Z5849,Z1008,Z1008⟩,⟨(R (R Z2097 u72 72) u102 102),(R Z7341 u16 16),(R (R Z2097 u72 72) u102 102),(R (R Z2097 u72 72) u102 102)⟩,Z2999,Z4468⟩⟩,⟨⟨⟨(R u8 Z159 8),Z5038,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R (R Z1223 u23 23) u32 32),Z6821,(R (R Z1223 u23 23) u32 32),(R (R Z1223 u23 23) u32 32)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7542,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3456⟩,⟨⟨(R u14 Z466 14),(R Z5319 u102 102),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1563,(R (R (R Z7000 u64 64) u92 92) u128 128),Z1563,Z1563⟩,⟨(R Z2653 u60 60),(R (R Z7729 u64 64) u128 128),(R Z2653 u60 60),(R Z2653 u60 60)⟩,Z3756⟩,⟨⟨Z776,Z5634,Z776,Z776⟩,⟨Z1913,(R Z7255 u92 92),Z1913,Z1913⟩,(R u87 Z2831 87),Z4116⟩,⟨⟨Z1042,(R Z6064 u92 92),Z1042,Z1042⟩,⟨(R Z2178 u46 46),(R (R Z7363 u16 16) u30 30),(R Z2178 u46 46),(R Z2178 u46 46)⟩,(R u45 Z3111 45),Z4656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4921,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1129,(R Z6412 u92 92),Z1129,Z1129⟩,⟨(R u107 Z2230 107),Z7411,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R Z3205 u128 128)⟩,⟨⟨(R u65 Z227 65),Z5207,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1310,(R Z6918 u16 16),Z1310,Z1310⟩,⟨(R u113 Z2507 113),(R (R (R Z7604 u30 30) u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3525⟩,⟨⟨(R u43 (R u27 Z522 27) 43),Z5403,(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2712 113),(R (R (R Z7793 u30 30) u64 64) u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3825⟩,⟨⟨Z926,Z5801,Z926,Z926⟩,⟨Z2043,(R Z7303 u16 16),Z2043,Z2043⟩,(R Z2891 u128 128),Z4256⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4947,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u87 Z1175 87),(R (R Z6628 u64 64) u128 128),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z7434 u92 92),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,(R Z3262 u128 128)⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z5245,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1352,(R Z6936 u92 92),Z1352,Z1352⟩,⟨(R u49 Z2526 49),(R Z7650 u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3633⟩,⟨⟨(R Z591 u16 16),Z5479,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1784,Z7190,Z1784,Z1784⟩,Z2762,Z3878⟩,⟨⟨Z995,(R Z5828 u102 102),Z995,Z995⟩,⟨Z2061,(R (R Z7323 u16 16) u30 30),Z2061,Z2061⟩,(R u124 Z2975 124),Z4356⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4989,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u87 Z1194 87),(R Z6771 u16 16),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u109 Z2324 109),(R (R Z7467 u64 64) u128 128),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3399⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z5298,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R u27 Z1421 27),(R Z6973 u30 30),(R u27 Z1421 27),(R u27 Z1421 27)⟩,⟨(R u49 Z2576 49),(R Z7695 u92 92),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3708⟩,⟨⟨(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46),Z5502,(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46),(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46)⟩,⟨Z1875,Z7234,Z1875,Z1875⟩,Z2815,Z4086⟩,⟨⟨Z1019,Z5856,Z1019,Z1019⟩,⟨(R (R Z2101 u72 72) u102 102),(R Z7347 u16 16),(R (R Z2101 u72 72) u102 102),(R (R Z2101 u72 72) u102 102)⟩,(R u124 (R u107 Z3033 107) 124),Z4606⟩⟩,⟨⟨⟨Z175,Z5043,Z175,Z175⟩,⟨(R u96 (R u87 Z1232 87) 96),(R Z6843 u92 92),(R u96 (R u87 Z1232 87) 96),(R u96 (R u87 Z1232 87) 96)⟩,⟨Z2435,(R Z7568 u92 92),Z2435,Z2435⟩,Z3463⟩,⟨⟨(R u14 Z477 14),Z5325,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u29 (R u27 Z1585 27) 29),(R (R (R Z7008 u30 30) u64 64) u128 128),(R u29 (R u27 Z1585 27) 29),(R u29 (R u27 Z1585 27) 29)⟩,⟨(R u124 Z2663 124),(R Z7744 u92 92),(R u124 Z2663 124),(R u124 Z2663 124)⟩,Z3761⟩,⟨⟨(R u96 Z822 96),Z5639,(R u96 Z822 96),(R u96 Z822 96)⟩,⟨Z1950,(R (R Z7271 u64 64) u128 128),Z1950,Z1950⟩,Z2841,Z4194⟩,⟨⟨(R Z1093 u93 93),(R Z6170 u16 16),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z2203,(R Z7375 u16 16),Z2203,Z2203⟩,(R u109 Z3137 109),Z4674⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4929 u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1133,Z6462,Z1133,Z1133⟩,⟨(R u107 Z2239 107),Z7415,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R Z3210 u128 128)⟩,⟨⟨(R u65 Z239 65),Z5215,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1317,(R (R Z6922 u16 16) u92 92),Z1317,Z1317⟩,⟨(R u113 Z2513 113),(R Z7633 u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3574⟩,⟨⟨(R u107 Z542 107),Z5411,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z7174 u16 16),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2719 113),(R (R Z7807 u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3842⟩,⟨⟨Z931,Z5810,Z931,Z931⟩,⟨Z2048,(R Z7307 u16 16),Z2048,Z2048⟩,(R u113 Z2934 113),Z4308⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4958 u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u87 Z1180 87),Z6719,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u107 Z2275 107),Z7440,(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3321⟩,⟨⟨(R u87 Z340 87),Z5280,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R Z1356 u92 92),Z6944,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u49 Z2530 49),(R (R (R Z7659 u30 30) u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3653⟩,⟨⟨(R Z612 u92 92),(R Z5483 u102 102),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u107 Z1815 107),Z7200,(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2773,Z3882⟩,⟨⟨Z999,(R Z5834 u102 102),Z999,Z999⟩,⟨(R u8 Z2065 8),(R Z7330 u16 16),(R u8 Z2065 8),(R u8 Z2065 8)⟩,(R u124 Z2984 124),(R Z4440 u102 102)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5025,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u87 Z1198 87),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R u109 Z2356 109),(R Z7502 u92 92),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3418⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z5303,(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨(R u29 Z1481 29),(R (R Z6981 u64 64) u128 128),(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u113 Z2603 113),Z7710,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3716⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z5621,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨Z1884,(R Z7239 u30 30),Z1884,Z1884⟩,Z2819,Z4096⟩,⟨⟨Z1027,Z5864,Z1027,Z1027⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R (R u124 Z3099 124) u128 128),(R Z4624 u102 102)⟩⟩,⟨⟨⟨(R Z188 u72 72),Z5049,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u96 Z1245 96),(R (R Z6873 u64 64) u128 128),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R Z7577 u64 64) u128 128),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,Z3488⟩,⟨⟨Z489,Z5347,Z489,Z489⟩,⟨(R u96 (R u87 Z1607 87) 96),(R (R Z7015 u64 64) u128 128),(R u96 (R u87 Z1607 87) 96),(R u96 (R u87 Z1607 87) 96)⟩,⟨(R u124 Z2669 124),(R Z7759 u92 92),(R u124 Z2669 124),(R u124 Z2669 124)⟩,Z3767⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5645,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1965 u46 46),Z7288,(R Z1965 u46 46),(R Z1965 u46 46)⟩,Z2853,(R Z4222 u102 102)⟩,⟨⟨Z1099,(R Z6236 u16 16),Z1099,Z1099⟩,⟨(R u43 Z2210 43),(R (R (R Z7387 u16 16) u64 64) u128 128),(R u43 Z2210 43),(R u43 Z2210 43)⟩,(R Z3153 u93 93),Z4690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4933,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1139,Z6501,Z1139,Z1139⟩,⟨(R u43 Z2243 43),(R Z7424 u92 92),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u14 (R u8 Z261 8) 14),Z5220,(R u14 (R u8 Z261 8) 14),(R u14 (R u8 Z261 8) 14)⟩,⟨Z1327,(R Z6926 u16 16),Z1327,Z1327⟩,⟨(R u113 Z2517 113),Z7640,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3589⟩,⟨⟨(R u107 Z556 107),(R Z5435 u102 102),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1755,(R (R Z7178 u16 16) u92 92),Z1755,Z1755⟩,⟨Z2734,(R (R Z7841 u64 64) u128 128),Z2734,Z2734⟩,Z3854⟩,⟨⟨(R Z959 u23 23),(R Z5818 u102 102),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u8 Z2053 8),(R Z7312 u16 16),(R u8 Z2053 8),(R u8 Z2053 8)⟩,Z2952,Z4320⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4964,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u87 Z1185 87),(R Z6732 u16 16),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u45 Z2306 45),(R Z7448 u92 92),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3351⟩,⟨⟨(R u87 Z346 87),(R Z5285 u102 102),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u27 Z1362 27),Z6960,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u113 Z2551 113),(R (R Z7666 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3671⟩,⟨⟨(R Z616 u92 92),Z5492,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1837,Z7216,Z1837,Z1837⟩,Z2782,Z3886⟩,⟨⟨Z1003,Z5843,Z1003,Z1003⟩,⟨(R u8 Z2069 8),(R Z7335 u16 16),(R u8 Z2069 8),(R u8 Z2069 8)⟩,(R u124 Z2988 124),Z4452⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5031 u102 102),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u8 Z1213 8),Z6801,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7525 u92 92),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3451⟩,⟨⟨(R u65 Z437 65),Z5309,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u29 (R Z1492 u13 13) 29),(R (R Z6991 u64 64) u128 128),(R u29 (R Z1492 u13 13) 29),(R u29 (R Z1492 u13 13) 29)⟩,⟨(R Z2649 u60 60),Z7723,(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3735⟩,⟨⟨Z772,(R Z5627 u102 102),Z772,Z772⟩,⟨Z1888,Z7246,Z1888,Z1888⟩,(R u87 Z2823 87),Z4104⟩,⟨⟨(R Z1036 u92 92),(R Z6037 u16 16),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z2169,(R (R Z7357 u16 16) u92 92),Z2169,Z2169⟩,(R (R u124 (R Z3103 u92 92) 124) u128 128),(R Z4636 u102 102)⟩⟩,⟨⟨⟨(R Z193 u72 72),Z5056,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1290,Z6905,Z1290,Z1290⟩,⟨(R Z2484 u128 128),Z7584,(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3496⟩,⟨⟨(R Z506 u78 78),Z5384,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u96 Z1654 96),(R (R Z7036 u64 64) u128 128),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u124 Z2674 124),(R Z7764 u92 92),(R u124 Z2674 124),(R u124 Z2674 124)⟩,Z3795⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5652,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z2002,(R Z7294 u16 16),Z2002,Z2002⟩,Z2867,Z4232⟩,⟨⟨Z1107,(R Z6280 u16 16),Z1107,Z1107⟩,⟨(R u43 Z2216 43),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R (R (R Z3182 u30 30) u46 46) u64 64),Z4702⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4714,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1126,Z6334,Z1126,Z1126⟩,⟨(R u107 Z2227 107),Z7405,(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3202⟩,⟨⟨(R u65 Z221 65),Z5202,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1306 u91 91) u93 93),Z6915,(R (R Z1306 u91 91) u93 93),(R (R Z1306 u91 91) u93 93)⟩,⟨(R u49 Z2496 49),(R (R (R Z7596 u64 64) u92 92) u128 128),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3506⟩,⟨⟨(R Z511 u78 78),(R Z5395 u102 102),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R (R u96 (R Z1674 u92 92) 96) u128 128),(R Z7056 u16 16),(R (R u96 (R Z1674 u92 92) 96) u128 128),(R (R u96 (R Z1674 u92 92) 96) u128 128)⟩,⟨(R u49 Z2694 49),(R (R (R Z7781 u30 30) u64 64) u128 128),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3813⟩,⟨⟨Z908,(R Z5794 u102 102),Z908,Z908⟩,⟨Z2020,(R Z7299 u16 16),Z2020,Z2020⟩,Z2879,Z4248⟩⟩,⟨⟨⟨Z35,Z4943,Z35,Z35⟩,⟨Z1145,(R (R (R Z6566 u64 64) u92 92) u128 128),Z1145,Z1145⟩,⟨(R u43 Z2251 43),Z7430,(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R Z3258 u128 128)⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),Z5241,(R (R (R Z295 u72 72) u78 78) u102 102),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨Z1343,Z6933,Z1343,Z1343⟩,⟨(R u49 Z2523 49),(R Z7647 u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3613⟩,⟨⟨(R Z587 u16 16),(R Z5473 u102 102),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1780 u102 102),(R Z7185 u16 16),(R Z1780 u102 102),(R Z1780 u102 102)⟩,Z2754,Z3874⟩,⟨⟨Z991,(R Z5824 u102 102),Z991,Z991⟩,⟨(R u8 Z2058 8),(R Z7320 u16 16),(R u8 Z2058 8),(R u8 Z2058 8)⟩,Z2971,Z4348⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4985,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u87 Z1191 87),(R Z6766 u16 16),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u109 Z2317 109),(R Z7457 u30 30),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3393⟩,⟨⟨(R u8 Z363 8),Z5292,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u27 Z1383 27),(R (R Z6970 u64 64) u128 128),(R u27 Z1383 27),(R u27 Z1383 27)⟩,⟨(R u113 Z2556 113),(R Z7689 u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3684⟩,⟨⟨(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),Z5498,(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30)⟩,⟨Z1862,(R Z7228 u92 92),Z1862,Z1862⟩,Z2787,Z4062⟩,⟨⟨Z1009,Z5852,Z1009,Z1009⟩,⟨(R (R Z2098 u72 72) u102 102),(R (R (R Z7342 u16 16) u64 64) u128 128),(R (R Z2098 u72 72) u102 102),(R (R Z2098 u72 72) u102 102)⟩,(R u43 (R u27 Z3018 27) 43),(R Z4592 u102 102)⟩⟩,⟨⟨⟨(R u8 Z160 8),Z5040,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u87 Z1228 87),Z6824,(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7545 u64 64) u128 128),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3458⟩,⟨⟨(R u14 Z471 14),Z5321,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨(R (R Z1570 u78 78) u93 93),(R Z7001 u30 30),(R (R Z1570 u78 78) u93 93),(R (R Z1570 u78 78) u93 93)⟩,⟨(R Z2654 u60 60),(R (R Z7732 u64 64) u128 128),(R Z2654 u60 60),(R Z2654 u60 60)⟩,Z3758⟩,⟨⟨(R u96 Z809 96),Z5636,(R u96 Z809 96),(R u96 Z809 96)⟩,⟨(R u109 Z1930 109),(R (R (R Z7256 u64 64) u92 92) u128 128),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u87 Z2833 87),Z4120⟩,⟨⟨(R Z1065 u23 23),Z6070,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2200,(R (R Z7366 u16 16) u30 30),Z2200,Z2200⟩,(R u45 (R u29 Z3115 29) 45),Z4660⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4922,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1130,(R (R Z6446 u64 64) u128 128),Z1130,Z1130⟩,⟨(R u107 Z2236 107),Z7412,(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R Z3206 u128 128)⟩,⟨⟨(R u65 Z231 65),Z5209,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1311,(R Z6919 u16 16),Z1311,Z1311⟩,⟨(R u113 Z2508 113),Z7608,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3545⟩,⟨⟨(R u43 (R u27 Z528 27) 43),Z5407,(R u43 (R u27 Z528 27) 43),(R u43 (R u27 Z528 27) 43)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z7117 u64 64) u128 128),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2713 113),(R (R (R Z7795 u30 30) u64 64) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3826⟩,⟨⟨Z927,Z5802,Z927,Z927⟩,⟨Z2044,(R Z7304 u16 16),Z2044,Z2044⟩,(R Z2892 u128 128),Z4296⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4950,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u87 Z1177 87),(R (R Z6669 u64 64) u128 128),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u107 Z2272 107),(R Z7435 u30 30),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3263⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u102 102),Z5246,(R (R (R Z299 u72 72) u78 78) u102 102),(R (R (R Z299 u72 72) u78 78) u102 102)⟩,⟨Z1353,(R Z6937 u30 30),Z1353,Z1353⟩,⟨(R u49 Z2527 49),(R (R (R Z7651 u64 64) u92 92) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3637⟩,⟨⟨Z592,Z5480,Z592,Z592⟩,⟨(R u43 Z1789 43),Z7191,(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2764,Z3879⟩,⟨⟨Z996,(R Z5830 u102 102),Z996,Z996⟩,⟨(R u8 Z2062 8),(R Z7325 u16 16),(R u8 Z2062 8),(R u8 Z2062 8)⟩,(R u124 Z2976 124),Z4364⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4990,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u87 Z1195 87),(R Z6774 u16 16),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R u109 Z2325 109),Z7484,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3405⟩,⟨⟨(R u8 Z376 8),Z5299,(R u8 Z376 8),(R u8 Z376 8)⟩,⟨Z1427,Z6974,Z1427,Z1427⟩,⟨(R u49 Z2579 49),(R (R (R Z7696 u64 64) u92 92) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3710⟩,⟨⟨(R (R (R u14 (R Z696 u13 13) 14) u30 30) u46 46),Z5504,(R (R (R u14 (R Z696 u13 13) 14) u30 30) u46 46),(R (R (R u14 (R Z696 u13 13) 14) u30 30) u46 46)⟩,⟨Z1876,Z7235,Z1876,Z1876⟩,Z2816,Z4088⟩,⟨⟨Z1021,Z5858,Z1021,Z1021⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7348 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u107 Z3037 107),Z4608⟩⟩,⟨⟨⟨Z181,Z5045,Z181,Z181⟩,⟨(R u96 (R u87 Z1236 87) 96),(R (R (R Z6847 u64 64) u92 92) u128 128),(R u96 (R u87 Z1236 87) 96),(R u96 (R u87 Z1236 87) 96)⟩,⟨(R (R Z2456 u46 46) u64 64),(R Z7569 u30 30),(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,Z3464⟩,⟨⟨(R u14 Z478 14),Z5326,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u29 Z1588 29),Z7009,(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨(R u124 Z2665 124),(R (R (R Z7747 u64 64) u92 92) u128 128),(R u124 Z2665 124),(R u124 Z2665 124)⟩,Z3762⟩,⟨⟨(R (R Z825 u72 72) u78 78),Z5641,(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,⟨Z1955,Z7283,Z1955,Z1955⟩,Z2843,Z4196⟩,⟨⟨Z1095,(R Z6171 u16 16),Z1095,Z1095⟩,⟨Z2204,(R (R (R Z7376 u16 16) u64 64) u128 128),Z2204,Z2204⟩,(R u109 Z3139 109),Z4676⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4930,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1134,Z6464,Z1134,Z1134⟩,⟨(R u107 Z2240 107),Z7419,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3211⟩,⟨⟨Z247,Z5216,Z247,Z247⟩,⟨Z1321,(R (R Z6923 u16 16) u30 30),Z1321,Z1321⟩,⟨(R u113 Z2514 113),Z7635,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3575⟩,⟨⟨(R u107 Z545 107),Z5413,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1731,(R Z7175 u16 16),Z1731,Z1731⟩,⟨(R u113 Z2720 113),(R (R Z7814 u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3843⟩,⟨⟨Z932,Z5813,Z932,Z932⟩,⟨Z2049,(R Z7308 u16 16),Z2049,Z2049⟩,(R u113 Z2937 113),Z4310⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4960,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u87 Z1181 87),(R Z6721 u92 92),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u124 (R u107 Z2276 107) 124),Z7442,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,Z3322⟩,⟨⟨Z341,Z5281,Z341,Z341⟩,⟨(R Z1357 u92 92),(R (R Z6945 u64 64) u128 128),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u49 Z2532 49),Z7660,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3654⟩,⟨⟨Z613,(R Z5484 u102 102),Z613,Z613⟩,⟨(R u107 Z1818 107),(R (R Z7201 u64 64) u128 128),(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2775,Z3883⟩,⟨⟨Z1000,(R Z5837 u102 102),Z1000,Z1000⟩,⟨Z2066,(R (R (R Z7331 u16 16) u64 64) u128 128),Z2066,Z2066⟩,(R u124 Z2985 124),Z4444⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5027,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u87 Z1199 87),(R (R Z6792 u64 64) u128 128),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R u109 Z2358 109),Z7506,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3432⟩,⟨⟨(R u1 Z414 1),Z5305,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R u29 (R Z1489 u13 13) 29) u30 30),(R Z6983 u30 30),(R (R u29 (R Z1489 u13 13) 29) u30 30),(R (R u29 (R Z1489 u13 13) 29) u30 30)⟩,⟨(R u113 Z2604 113),(R (R Z7711 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3719⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z5624,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨Z1885,Z7240,Z1885,Z1885⟩,(R u87 Z2820 87),Z4098⟩,⟨⟨Z1028,Z5865,Z1028,Z1028⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R (R Z7353 u16 16) u30 30) u92 92),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R (R u124 (R Z3100 u92 92) 124) u128 128),(R Z4626 u102 102)⟩⟩,⟨⟨⟨(R Z189 u72 72),Z5050,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1254,(R (R Z6900 u64 64) u128 128),Z1254,Z1254⟩,⟨Z2476,(R Z7578 u92 92),Z2476,Z2476⟩,Z3489⟩,⟨⟨Z499,Z5350,Z499,Z499⟩,⟨(R u96 Z1608 96),(R (R Z7026 u64 64) u128 128),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u124 Z2671 124),(R Z7760 u92 92),(R u124 Z2671 124),(R u124 Z2671 124)⟩,Z3769⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5646,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1967 u46 46),(R (R Z7289 u64 64) u128 128),(R Z1967 u46 46),(R Z1967 u46 46)⟩,Z2856,(R Z4224 u102 102)⟩,⟨⟨Z1101,(R Z6248 u16 16),Z1101,Z1101⟩,⟨(R u43 Z2212 43),(R Z7388 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3158,Z4692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4935,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1140,Z6520,Z1140,Z1140⟩,⟨(R u43 Z2244 43),(R Z7425 u30 30),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R Z3236 u64 64)⟩,⟨⟨(R u14 (R u8 Z262 8) 14),Z5221,(R u14 (R u8 Z262 8) 14),(R u14 (R u8 Z262 8) 14)⟩,⟨Z1338,(R Z6927 u16 16),Z1338,Z1338⟩,⟨(R u113 Z2518 113),Z7641,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3591⟩,⟨⟨(R Z559 u91 91),Z5437,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨Z1756,(R (R Z7179 u16 16) u30 30),Z1756,Z1756⟩,⟨Z2736,(R (R Z7845 u64 64) u128 128),Z2736,Z2736⟩,Z3861⟩,⟨⟨(R u87 Z981 87),(R Z5819 u102 102),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z2054,(R Z7315 u16 16),Z2054,Z2054⟩,Z2963,(R Z4338 u102 102)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4965,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u87 Z1187 87),(R (R Z6747 u64 64) u128 128),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u45 Z2309 45),(R Z7449 u92 92),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3352⟩,⟨⟨(R Z348 u72 72),(R Z5286 u102 102),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u27 Z1364 27),(R Z6961 u92 92),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u113 Z2552 113),(R (R Z7681 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3672⟩,⟨⟨(R Z617 u92 92),Z5493,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1850,(R Z7217 u92 92),Z1850,Z1850⟩,(R Z2783 u102 102),Z4054⟩,⟨⟨Z1004,Z5845,Z1004,Z1004⟩,⟨Z2080,(R Z7336 u16 16),Z2080,Z2080⟩,Z2991,Z4454⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5032 u102 102),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1214,(R (R Z6805 u64 64) u128 128),Z1214,Z1214⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7526 u92 92),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3452⟩,⟨⟨(R u65 Z440 65),Z5312,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u96 Z1556 96),(R Z6993 u92 92),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R Z2650 u60 60),Z7724,(R Z2650 u60 60),(R Z2650 u60 60)⟩,Z3737⟩,⟨⟨Z773,(R Z5628 u102 102),Z773,Z773⟩,⟨Z1889,(R (R Z7247 u64 64) u128 128),Z1889,Z1889⟩,Z2827,Z4106⟩,⟨⟨(R Z1037 u92 92),Z6042,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z2175,(R (R Z7358 u16 16) u92 92),Z2175,Z2175⟩,(R (R u124 (R Z3104 u92 92) 124) u128 128),(R Z4644 u102 102)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5193,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1301 u91 91) u93 93),Z6906,(R (R Z1301 u91 91) u93 93),(R (R Z1301 u91 91) u93 93)⟩,⟨(R Z2485 u128 128),Z7586,(R Z2485 u128 128),(R Z2485 u128 128)⟩,Z3498⟩,⟨⟨(R Z507 u78 78),Z5389,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u96 Z1659 96),(R Z7044 u30 30),(R u96 Z1659 96),(R u96 Z1659 96)⟩,⟨Z2677,(R (R (R Z7765 u64 64) u92 92) u128 128),Z2677,Z2677⟩,Z3799⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5789 u102 102),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z2008,(R Z7295 u16 16),Z2008,Z2008⟩,Z2869,Z4234⟩,⟨⟨Z1108,Z6302,Z1108,Z1108⟩,⟨(R u43 Z2222 43),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R (R Z3183 u30 30) u46 46),Z4703⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22344 ok22344)
