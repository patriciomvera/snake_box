import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s36851 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227955) (lf 7674611221371986198536) (lf 57349)) (node (lf 8560081976655523119240) (lf 116561319690324) (lf 1062953978012991544) (lf 8560081976655523119240)) (node (lf 44535388921869) (lf 1135009369000722462) (lf 44535388921869) (lf 44535388921869)) (node (lf 7315742763) (lf 918839884616663104) (lf 7315742763) (lf 7315742763))) (node (node (lf 9740205143286557491204) (lf 3178857) (lf 97860561813516) (lf 9740205143286557491204)) (node (lf 8929061901273685835922) (lf 116557896908846) (lf 1153049061915164752) (lf 8929061901273685835922)) (node (lf 1728595) (lf 102265856458810) (lf 1728595) (lf 1728595)) (node (lf 62129722695729) (lf 1004403881100640264) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 936845489248256136) (lf 13087408240) (lf 8560226076996030562318) (lf 936845489248256136)) (node (lf 1531963) (lf 83570400149528) (lf 1531963) (lf 1531963)) (node (lf 761883) (lf 1116998272247857216) (lf 761883) (lf 761883)) (node (lf 141303956283625) (lf 140752454975524) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 157232243359766) (lf 113261241024579) (lf 1153018273038991402) (lf 157232243359766)) (node (lf 117111747322053) (lf 918817893310365720) (lf 117111747322053) (lf 117111747322053)) (node (lf 8929278100447367282850) (lf 136347495825454) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3318163) (lf 140752455139384) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597575) (lf 3350935) (lf 936853185225162760) (lf 1597575)) (node (lf 1053944578863022218) (lf 83572547764248) (lf 1153052358839484472) (lf 1053944578863022218)) (node (lf 130305886871749) (lf 112156629106718) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129722712141) (lf 918844281589432392) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 7379454313395251101828) (lf 3506545) (lf 17181425676) (lf 7379454313395251101828)) (node (lf 1499191) (lf 918836588229263418) (lf 1499191) (lf 1499191)) (node (lf 9003002018649834406084) (lf 112161461239884) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2007157) (lf 116010422517772) (lf 2007157) (lf 2007157))) (node (node (lf 10268876947) (lf 89620398997528) (lf 8781587009179482718228) (lf 10268876947)) (node (lf 1126004372998078618) (lf 954857689203769368) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1728667) (lf 116559776186452) (lf 1728667) (lf 1728667)) (node (lf 8389615675) (lf 950360687853895722) (lf 8389615675) (lf 8389615675))) (node (node (lf 1351717) (lf 136352529055790) (lf 855785096081768496) (lf 1351717)) (node (lf 6912860231) (lf 1134990677303492632) (lf 6912860231) (lf 6912860231)) (node (lf 16443613413) (lf 9298023804341949300790) (lf 16443613413) (lf 16443613413)) (node (lf 3293453) (lf 130856850538606) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4630814725) (lf 3375437) (lf 1153052355618258952) (lf 4630814725)) (node (lf 61026184060943) (lf 112159850332190) (lf 1062977062656868412) (lf 61026184060943)) (node (lf 12322920481182758518798) (lf 100067102228534) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 1135037413930598572) (lf 1135017065582559304) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 147335430619140) (lf 3375485) (lf 6493992582353198022670) (lf 147335430619140)) (node (lf 135802505322675) (lf 109960827371592) (lf 135802505322675) (lf 135802505322675)) (node (lf 2023641) (lf 100067101294638) (lf 2023641) (lf 2023641)) (node (lf 139104933028069) (lf 134155384815628) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 3691241495) (lf 107215269134366) (lf 140748494700580) (lf 3691241495)) (node (lf 1581121) (lf 6863008534118911098904) (lf 1581121) (lf 1581121)) (node (lf 1810637) (lf 102261024309294) (lf 1810637) (lf 1810637)) (node (lf 14020088513050138345532) (lf 122608298623024) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 10847144907794593103878) (lf 1116999922454822970) (lf 7674728336952530599984) (lf 10847144907794593103878)) (node (lf 57729259970569) (lf 102266124582942) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257863) (lf 1116992771199991862) (lf 15638257863) (lf 15638257863)) (node (lf 3359007) (lf 140753461993582) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9597689991) (lf 3359067) (lf 91263491948556) (lf 9597689991)) (node (lf 105564995944616) (lf 136350717313144) (lf 140753327603820) (lf 105564995944616)) (node (lf 62128917192783) (lf 113260972589102) (lf 62128917192783) (lf 62128917192783)) (node (lf 7449927727) (lf 1117005965339525198) (lf 7449927727) (lf 7449927727))) (node (node (lf 113809185431687) (lf 9664225310) (lf 1153018271159943182) (lf 113809185431687)) (node (lf 12416639145) (lf 136349106503776) (lf 12416639145) (lf 12416639145)) (node (lf 5973385241) (lf 954863188104085558) (lf 5973385241) (lf 5973385241)) (node (lf 7986798647) (lf 950352989795991572) (lf 7986798647) (lf 7986798647))) (node (node (lf 14563877013) (lf 102265856221242) (lf 7674638259462424887334) (lf 14563877013)) (node (lf 1597507) (lf 9297996766251510611992) (lf 1597507) (lf 1597507)) (node (lf 942147) (lf 1135017065582231598) (lf 942147) (lf 942147)) (node (lf 141304224751809) (lf 1098994319501459506) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 97318121824393) (lf 109964249923656) (lf 1153055656837546032) (lf 97318121824393)) (node (lf 8560262142083443769540) (lf 6442827806) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136904835915977) (lf 918836585008037946) (lf 136904835915977) (lf 136904835915977)) (node (lf 3326247) (lf 639585917903945736) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 286727) (lf 3424567) (lf 8781442887394336833544) (lf 286727)) (node (lf 10994520702000933650442) (lf 7516979235) (lf 7674728341350577111096) (lf 10994520702000933650442)) (node (lf 51132727140365) (lf 954868679756480542) (lf 51132727140365) (lf 51132727140365)) (node (lf 16040960235) (lf 9298086860234290741312) (lf 16040960235) (lf 16040960235))) (node (node (lf 110510650499207) (lf 3309929) (lf 936849882931986444) (lf 110510650499207)) (node (lf 12013838485) (lf 138548129792046) (lf 8781713156148537688168) (lf 12013838485)) (node (lf 1745107) (lf 918839888374759488) (lf 1745107) (lf 1745107)) (node (lf 13577312605488510992432) (lf 936823494854443016) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 3422740499) (lf 83565232767000) (lf 1153049057485979662) (lf 3422740499)) (node (lf 67624059232299) (lf 92369177657368) (lf 67624059232299) (lf 67624059232299)) (node (lf 1007643) (lf 109962706419784) (lf 1007643) (lf 1007643)) (node (lf 136905641107641) (lf 950357389050527782) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1253521) (lf 11543642179) (lf 140748897353770) (lf 1253521)) (node (lf 117111478853765) (lf 7822347312344609701912) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047258181) (lf 7527109351664846848054) (lf 7047258181) (lf 7047258181)) (node (lf 3514795) (lf 127557509644348) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597587) (lf 3506497) (lf 8560172030501967134728) (lf 1597587)) (node (lf 130304007577765) (lf 954846693550620696) (lf 129755123646524) (lf 130304007577765)) (node (lf 130306960629957) (lf 1117005965339246622) (lf 130306960629957) (lf 130306960629957)) (node (lf 13429788193594314408036) (lf 927851480844189768) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1138699) (lf 3228021) (lf 140750642249740) (lf 1138699)) (node (lf 11437233557518980268054) (lf 1116994971833925690) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 9003002017000365523092) (lf 113260972867662) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 68727597867093) (lf 14160461836) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14295441557) (lf 107212585173016) (lf 7231871364596804927524) (lf 14295441557)) (node (lf 173727132655674) (lf 1135001674298916888) (lf 173727132655674) (lf 173727132655674)) (node (lf 9224371956932425629850) (lf 138550008840288) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 16980599027) (lf 950367284923760682) (lf 16980599027) (lf 16980599027))) (node (node (lf 1315106069256880132) (lf 878307492667850806) (lf 1153022671488221232) (lf 1315106069256880132)) (node (lf 13490512007) (lf 100066832859166) (lf 13490512007) (lf 13490512007)) (node (lf 16443547813) (lf 9298059833138968330294) (lf 16443547813) (lf 16443547813)) (node (lf 3244303) (lf 950373883738456132) (lf 3244303) (lf 3244303)))) (node (node (node (lf 11074183301) (lf 3440975) (lf 936826793187459084) (lf 11074183301)) (node (lf 61026049777679) (lf 136349106503710) (lf 1099008059235991612) (lf 61026049777679)) (node (lf 131405532717199) (lf 112161730134092) (lf 131405532717199) (lf 131405532717199)) (node (lf 1135037413527748780) (lf 954875278705459276) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1207006482449645572) (lf 3539325) (lf 8781388847497343172622) (lf 1207006482449645572)) (node (lf 9076653869361651925142) (lf 954875280852942924) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1728663) (lf 112161729380398) (lf 1728663) (lf 1728663)) (node (lf 16712114389) (lf 950352989393338382) (lf 16712114389) (lf 16712114389))) (node (node (lf 12282159251) (lf 116561319460894) (lf 8781532974780047196196) (lf 12282159251)) (node (lf 175926223011888) (lf 819738701508034584) (lf 175926223011888) (lf 175926223011888)) (node (lf 1585320401323098192) (lf 918839882200645678) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 141304224719085) (lf 1062965522348212272) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 127005875314855) (lf 105564055797824) (lf 1153029268558086192) (lf 127005875314855)) (node (lf 99135754527527676485877768) (lf 113261241024542) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16577781927) (lf 7527136375461634375738) (lf 16577781927) (lf 16577781927)) (node (lf 3490079) (lf 639585914816921608) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10134610055) (lf 3375457) (lf 1062940778772611084) (lf 10134610055)) (node (lf 1466419) (lf 102266125287482) (lf 8707800059272789360708) (lf 1466419)) (node (lf 62128917192777) (lf 136350717116462) (lf 62128917192777) (lf 62128917192777)) (node (lf 16040935654) (lf 1117009263874408532) (lf 16040935654) (lf 16040935654))) (node (node (lf 113259362508934) (lf 100065222352950) (lf 1153022669206519822) (lf 113259362508934)) (node (lf 101717107875993) (lf 1135043455203901560) (lf 101717107875993) (lf 101717107875993)) (node (lf 8120901705) (lf 1135007173199233078) (lf 8120901705) (lf 8120901705)) (node (lf 16577880247) (lf 950352990869733412) (lf 16577880247) (lf 16577880247))) (node (node (lf 2080595987) (lf 13087604848) (lf 1044926379994873894) (lf 2080595987)) (node (lf 1614019) (lf 7822284261949826400280) (lf 1614019) (lf 1614019)) (node (lf 1990885) (lf 954876376337989678) (lf 1990885) (lf 1990885)) (node (lf 17249042624) (lf 122608298688568) (lf 17249042624) (lf 17249042624))) (node (node (lf 101716705222821) (lf 112163273048140) (lf 140750240497714) (lf 101716705222821)) (node (lf 8560262142083443769480) (lf 864791188308672542) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136904835899561) (lf 9298113878533520130106) (lf 136904835899561) (lf 136904835899561)) (node (lf 3260715) (lf 8781289765007005958152) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277113) (lf 1153022668803866632) (lf 77978150488493595035746308)) (node (lf 102815948431499) (lf 138546787385379) (lf 8560226100085774745656) (lf 102815948431499)) (node (lf 59928551661581) (lf 1135012667535654942) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846282987) (lf 9298113881832055013440) (lf 16846282987) (lf 16846282987))) (node (node (lf 110510650499205) (lf 3260781) (lf 12751175692) (lf 110510650499205)) (node (lf 16443187365) (lf 918834389206007862) (lf 1153052362329145452) (lf 16443187365)) (node (lf 1744981) (lf 105564391473216) (lf 1744981) (lf 1744981)) (node (lf 1990771) (lf 122605478772748) (lf 1990771) (lf 1990771))) (node (node (lf 12013756563) (lf 837753098071392280) (lf 6493992585651732906004) (lf 12013756563)) (node (lf 105015911276715) (lf 92369178066968) (lf 105015911276715) (lf 105015911276715)) (node (lf 1810635) (lf 112161729544268) (lf 1810635) (lf 1810635)) (node (lf 9445854497302812360888) (lf 122606687060006) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 303139) (lf 107215269134382) (lf 7674728333653995716650) (lf 303139)) (node (lf 7822338331541218279556) (lf 954846690329395224) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315693605) (lf 9297996782744185028662) (lf 7315693605) (lf 7315693605)) (node (lf 3211529) (lf 130856849883196) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1409359877) (lf 3195205) (lf 8707800026287440527368) (lf 1409359877)) (node (lf 129754184655018) (lf 1134990678645768216) (lf 1044942872669356092) (lf 129754184655018)) (node (lf 1062970472097464516) (lf 1135023662652096542) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 139104127639757) (lf 954873078608461896) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 5033271307) (lf 3375481) (lf 140751447654412) (lf 5033271307)) (node (lf 11437512781245968597014) (lf 105562780729408) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 679959) (lf 1117009267095699540) (lf 679959) (lf 679959)) (node (lf 13724918087124272316500) (lf 122608700391436) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 14295408773) (lf 11275624478) (lf 8560081973902582349860) (lf 14295408773)) (node (lf 173731159212093) (lf 900803493190025240) (lf 173731159212093) (lf 173731159212093)) (node (lf 8389402717) (lf 900819985864507438) (lf 8389402717) (lf 8389402717)) (node (lf 16846250171) (lf 1071972721200316458) (lf 16846250171) (lf 16846250171))) (node (node (lf 15369314469) (lf 100063074762787) (lf 1062946276330930224) (lf 15369314469)) (node (lf 1646665) (lf 112161460944926) (lf 1646665) (lf 1646665)) (node (lf 7986815079) (lf 7822347328837284118582) (lf 7986815079) (lf 7986815079)) (node (lf 3227925) (lf 1044951125986181200) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1105927) (lf 3211601) (lf 882786895388639244) (lf 1105927)) (node (lf 167130062790702) (lf 100066833596470) (lf 936856487383924804) (lf 167130062790702)) (node (lf 8781650092566125265038) (lf 11544100976) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129856897103) (lf 1135019264605683788) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 43432789794827) (lf 3441023) (lf 1153012773601722382) (lf 43432789794827)) (node (lf 35737953558553) (lf 1135019265948090444) (lf 35737953558553) (lf 35737953558553)) (node (lf 2023623) (lf 11543642158) (lf 2023623) (lf 2023623)) (node (lf 9298276040563618513108) (lf 1004403881503293454) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 31337759285257) (lf 13087146014) (lf 9002947946860493013028) (lf 31337759285257)) (node (lf 12953575601) (lf 7084387477402337886232) (lf 12953575601) (lf 12953575601)) (node (lf 843877) (lf 105560632983598) (lf 843877) (lf 843877)) (node (lf 1153060609606975708) (lf 140751649767472) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1035920284480454790) (lf 105560633008192) (lf 9002947953457562779696) (lf 1035920284480454790)) (node (lf 128107132035269) (lf 136350985551902) (lf 128107132035269) (lf 128107132035269)) (node (lf 62129454243913) (lf 864793390553235514) (lf 62129454243913) (lf 62129454243913)) (node (lf 3227941) (lf 936823494652559368) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13356032135) (lf 3490145) (lf 828759092217905164) (lf 13356032135)) (node (lf 11289920815357025861650) (lf 113261241565262) (lf 9003056050843736145988) (lf 11289920815357025861650)) (node (lf 114912858317001) (lf 954863187835650102) (lf 114912858317001) (lf 114912858317001)) (node (lf 131407344877774) (lf 138546787516512) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 114908697059465) (lf 113262785069134) (lf 1071934784022216718) (lf 114908697059465)) (node (lf 12953526425) (lf 819738698689265688) (lf 12953526425) (lf 12953526425)) (node (lf 16711885013) (lf 102266125025338) (lf 16711885013) (lf 16711885013)) (node (lf 66528440393785) (lf 1004403882979688484) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1269899) (lf 100067101294627) (lf 1153029267886997542) (lf 1269899)) (node (lf 46734412161093) (lf 9298023787849274884120) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990887) (lf 1135020364117164078) (lf 1990887) (lf 1990887)) (node (lf 3187075) (lf 1044951124375568440) (lf 3187075) (lf 3187075))) (node (node (lf 128105521160357) (lf 113262784675918) (lf 1153055656971763762) (lf 128105521160357)) (node (lf 5167996939) (lf 1135007169977434142) (lf 5167996939) (lf 5167996939)) (node (lf 1117020816129425576) (lf 1116994970223247418) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3522863) (lf 6125057697579801018376) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1335429) (lf 3195197) (lf 1044909887320457224) (lf 1335429)) (node (lf 837764100167843978) (lf 138551552344176) (lf 1153035866164822072) (lf 837764100167843978)) (node (lf 100344827939109294114947084) (lf 109958679560222) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15772246187) (lf 1116998268758130752) (lf 15772246187) (lf 15772246187))) (node (node (lf 110512261177481) (lf 3342703) (lf 130849266171916) (lf 110512261177481)) (node (lf 134152768077988) (lf 1116992772810670134) (lf 134152768077988) (lf 134152768077988)) (node (lf 102762089264516544363790356) (lf 109962437853256) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 111830139851395719213236274) (lf 116009885581324) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 46730922074117) (lf 927848735823216664) (lf 936830091722719252) (lf 46730922074117)) (node (lf 138001528610987) (lf 837764098891923480) (lf 138001528610987) (lf 138001528610987)) (node (lf 2056415) (lf 113261241172046) (lf 2056415) (lf 2056415)) (node (lf 9445854496202495295672) (lf 1062965521677123622) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1351843) (lf 116559171977262) (lf 1153052357899960362) (lf 1351843)) (node (lf 1630279) (lf 83570400690200) (lf 1630279) (lf 1630279)) (node (lf 15906709733) (lf 7822284278442500816950) (lf 15906709733) (lf 15906709733)) (node (lf 3178765) (lf 17181597756) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2483134469) (lf 3342661) (lf 8707908112678497615880) (lf 2483134469)) (node (lf 26941189349391) (lf 100065222246430) (lf 1044949469739221052) (lf 26941189349391)) (node (lf 43435743043599) (lf 136347495825438) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104127590573) (lf 109958679756872) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 13624270987) (lf 3506553) (lf 140753461166092) (lf 13624270987)) (node (lf 105015777091751) (lf 918844284810657864) (lf 105015777091751) (lf 105015777091751)) (node (lf 12618104419557378146326) (lf 138549740404832) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 136905641320661) (lf 127558314950668) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1677910023) (lf 100066497314846) (lf 855785095276462116) (lf 1677910023)) (node (lf 105565935583414) (lf 83569326538776) (lf 105565935583414) (lf 105565935583414)) (node (lf 14832804045) (lf 100062001020974) (lf 14832804045) (lf 14832804045)) (node (lf 68727329235005) (lf 1004400585250062384) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1368103) (lf 927848738104918074) (lf 936853187909517360) (lf 1368103)) (node (lf 57729259986953) (lf 11275206686) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986798631) (lf 9150539923744552026166) (lf 7986798631) (lf 7986798631)) (node (lf 3408153) (lf 1071986467847127148) (lf 3408153) (lf 3408153)))) (node (node (node (lf 2617368583) (lf 3473749) (lf 936838887815544844) (lf 2617368583)) (node (lf 167133284139057) (lf 113260973129806) (lf 1062963874020294736) (lf 167133284139057)) (node (lf 53331750412365) (lf 102265856147502) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129856700463) (lf 9298113889528636407886) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 9961448981879698046982) (lf 136352529055779) (lf 7231916388498450808846) (lf 9961448981879698046982)) (node (lf 1405158271937331224) (lf 116557897138260) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1777753) (lf 864791195556511798) (lf 1777753) (lf 1777753)) (node (lf 974963) (lf 936826793389326350) (lf 974963) (lf 974963))) (node (node (lf 84628054252196339615170568) (lf 11544101027) (lf 1153051257985663012) (lf 84628054252196339615170568)) (node (lf 141300197695665) (lf 7822257240352062128152) (lf 141300197695665) (lf 141300197695665)) (node (lf 876647) (lf 954873077803057198) (lf 876647) (lf 876647)) (node (lf 210014909153390) (lf 122608298639410) (lf 210014909153390) (lf 210014909153390))) (node (node (lf 101716168335525) (lf 918844288233209928) (lf 1153049059767681072) (lf 101716168335525)) (node (lf 128106595131529) (lf 109955994992670) (lf 128106595131529) (lf 128106595131529)) (node (lf 13282160193960349040712) (lf 900822186498523194) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3162407) (lf 140746615259144) (lf 3162407) (lf 3162407)))) (node (node (node (lf 40133852209157) (lf 3228003) (lf 1044931877552914444) (lf 40133852209157)) (node (lf 12550824083) (lf 136350985748600) (lf 1153055658179723332) (lf 12550824083)) (node (lf 114912791199944) (lf 864793394311331898) (lf 114912791199944) (lf 114912791199944)) (node (lf 62129856913489) (lf 1004392885984198664) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 11879456905) (lf 10939924576) (lf 140750240202766) (lf 11879456905)) (node (lf 16711622809) (lf 918817891967811608) (lf 16711622809) (lf 16711622809)) (node (lf 16711884953) (lf 927847087897952320) (lf 16711884953) (lf 16711884953)) (node (lf 13872496543862660726840) (lf 1004417077119418404) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1269909) (lf 105564659540032) (lf 6789194546121779052586) (lf 1269909)) (node (lf 46734412128261) (lf 900803495874592792) (lf 46734412128261) (lf 46734412128261)) (node (lf 1925315) (lf 1135023662652096558) (lf 1925315) (lf 1925315)) (node (lf 3252619) (lf 1098994319904112696) (lf 3252619) (lf 3252619))) (node (node (lf 128104984289417) (lf 116554675683363) (lf 1062950674377441336) (lf 128104984289417)) (node (lf 15772278987) (lf 954865381221548062) (lf 15772278987) (lf 15772278987)) (node (lf 1117020815994978472) (lf 900825485033406528) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3309873) (lf 8781388844198808289288) (lf 3309873) (lf 3309873)))))) (node (node (node (node (node (lf 90117) (lf 3277107) (lf 7231916385199915925512) (lf 90117)) (node (lf 8560118009301034123400) (lf 1117009266760155220) (lf 1071961177267748920) (lf 8560118009301034123400)) (node (lf 42336231399437) (lf 900825483422728222) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449960491) (lf 9298077853035035983936) (lf 7449960491) (lf 7449960491))) (node (node (lf 1188989885655097350) (lf 3211625) (lf 1044932977064558604) (lf 1188989885655097350)) (node (lf 12416606373) (lf 9664462894) (lf 8781713142954398154832) (lf 12416606373)) (node (lf 696403) (lf 102265856589882) (lf 696403) (lf 696403)) (node (lf 62129722499121) (lf 116007604027400) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1204243) (lf 136349106503747) (lf 9002947934765865107470) (lf 1204243)) (node (lf 33539064487979) (lf 1116976278524903448) (lf 33539064487979) (lf 33539064487979)) (node (lf 679963) (lf 1135012670757371968) (lf 679963) (lf 679963)) (node (lf 141303956283577) (lf 950352991003951142) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 157232243359758) (lf 113262785298510) (lf 1153022671085568042) (lf 157232243359758)) (node (lf 125907840344261) (lf 918817894384107544) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876069) (lf 1135043453861691438) (lf 1876069) (lf 1876069)) (node (lf 3350935) (lf 14966833212) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1204363) (lf 3375425) (lf 1044939576282251272) (lf 1204363)) (node (lf 97318390292645) (lf 819738704729260056) (lf 1153055657374416952) (lf 97318390292645)) (node (lf 121510062301381) (lf 1117004865827602462) (lf 121510062301381) (lf 121510062301381)) (node (lf 68726792478797) (lf 918844282663174216) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 7379454317793297612932) (lf 3424627) (lf 936856480001851404) (lf 7379454317793297612932)) (node (lf 31339772796967) (lf 954865385248292922) (lf 31339772796967) (lf 31339772796967)) (node (lf 8117540287063797563540) (lf 1117004869049188428) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 68727597867123) (lf 122607492284428) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1220755) (lf 83569326710808) (lf 9002947938064399990804) (lf 1220755)) (node (lf 1126004372998013082) (lf 94568201322520) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 2056395) (lf 1117009267364134996) (lf 2056395) (lf 2056395)) (node (lf 1007731) (lf 116009885728810) (lf 1007731) (lf 1007731))) (node (node (lf 160531180961796) (lf 837769590141796387) (lf 7674674293757002055728) (lf 160531180961796)) (node (lf 98531217785703672605851654) (lf 9298275989428408090648) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906676933) (lf 7600959378354602573878) (lf 15906676933) (lf 15906676933)) (node (lf 3326221) (lf 134155385421940) (lf 3326221) (lf 3326221)))) (node (node (node (lf 10000343173) (lf 3391821) (lf 747675606019325964) (lf 10000343173)) (node (lf 25841409253391) (lf 116557896908830) (lf 1071984262045827132) (lf 25841409253391)) (node (lf 12322920480632667160590) (lf 102266125484090) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1067481769849749676) (lf 9298276015816687157320) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1207006482449645572) (lf 3391869) (lf 7231862345302922264590) (lf 1207006482449645572)) (node (lf 105015642742935) (lf 1117002668415320136) (lf 105015642742935) (lf 105015642742935)) (node (lf 1777815) (lf 102266124582958) (lf 1777815) (lf 1777815)) (node (lf 139104933028053) (lf 17181597708) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10268893331) (lf 109964249595934) (lf 936853187104210980) (lf 10268893331)) (node (lf 35738222010417) (lf 7084369463003828371480) (lf 35738222010417) (lf 35738222010417)) (node (lf 2072797) (lf 1116994970222805038) (lf 2072797) (lf 2072797)) (node (lf 14020088509751603462204) (lf 950367285326413872) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 10847144912192639614982) (lf 900827140743299136) (lf 8560172052492199690288) (lf 10847144912192639614982)) (node (lf 57729796874249) (lf 105564659515422) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257831) (lf 1135007169977909302) (lf 15638257831) (lf 15638257831)) (node (lf 3408159) (lf 140753462091886) (lf 3408159) (lf 3408159)))) (node (node (node (lf 10134560903) (lf 3391835) (lf 104464745021452) (lf 10134560903)) (node (lf 97318323159184) (lf 138549740568700) (lf 140753461821550) (lf 97318323159184)) (node (lf 53331750395977) (lf 116559507521582) (lf 53331750395977) (lf 53331750395977)) (node (lf 7449731119) (lf 116555749523540) (lf 7449731119) (lf 7449731119))) (node (node (lf 79174434898054) (lf 13087408158) (lf 7674647253467540111374) (lf 79174434898054)) (node (lf 12416639129) (lf 138548129792096) (lf 12416639129) (lf 12416639129)) (node (lf 6510288969) (lf 100067101638710) (lf 6510288969) (lf 6510288969)) (node (lf 16712130803) (lf 116008409333780) (lf 16712130803) (lf 16712130803))) (node (node (lf 12416393353) (lf 105564391079971) (lf 8781442903887011250214) (lf 12416393353)) (node (lf 565315) (lf 7379562404179991855128) (lf 565315) (lf 565315)) (node (lf 106994141370981130044981282) (lf 954875276826345518) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249042680) (lf 140752455090226) (lf 17249042680) (lf 17249042680))) (node (node (lf 128104984289447) (lf 1117002671837872200) (lf 1153022671622438962) (lf 128104984289447)) (node (lf 7969930299079227113608) (lf 136347495284766) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136904835915945) (lf 927843785336537146) (lf 136904835915945) (lf 136904835915945)) (node (lf 3162411) (lf 7231763262812585050120) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 548871) (lf 3506487) (lf 1153018270757289992) (lf 548871)) (node (lf 10994736881380318601250) (lf 7516979267) (lf 8707746009480191049784) (lf 10994736881380318601250)) (node (lf 59928820162573) (lf 105559559241758) (lf 59928820162573) (lf 59928820162573)) (node (lf 16846266603) (lf 954868680561950784) (lf 16846266603) (lf 16846266603))) (node (node (lf 92919001325703) (lf 3342697) (lf 1062950674377408524) (lf 92919001325703)) (node (lf 16443138213) (lf 837769595913191478) (lf 1153051262549065832) (lf 16443138213)) (node (lf 1728707) (lf 927847087629516864) (lf 1728707) (lf 1728707)) (node (lf 13577312605488510795824) (lf 950373879711924232) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 3422773267) (lf 83567380250648) (lf 8781713106670514438158) (lf 3422773267)) (node (lf 11585104750433446281242) (lf 819747501359153176) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 12765696388744587329562) (lf 1117002670294368328) (lf 12765696388744587329562) (lf 12765696388744587329562)) (node (lf 141303956185305) (lf 950360687585460262) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1581209) (lf 136352529481848) (lf 936853187506864170) (lf 1581209)) (node (lf 125908377247941) (lf 927825092565123096) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047258149) (lf 7822257256844736544822) (lf 7047258149) (lf 7047258149)) (node (lf 3547567) (lf 129756532932668) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7158066364012550996100) (lf 3522881) (lf 8781532959386884407304) (lf 7158066364012550996100)) (node (lf 96768634470564) (lf 83572548173848) (lf 130854635290684) (lf 96768634470564)) (node (lf 990906280989769924) (lf 1135020364117164062) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 13429734148749317144652) (lf 927851481917931592) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 1006739467) (lf 3277173) (lf 1044949469739221004) (lf 1006739467)) (node (lf 11437512781245968695334) (lf 1135009370343440442) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 729159) (lf 1135020367070330958) (lf 729159) (lf 729159)) (node (lf 66528306045013) (lf 14965768204) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 10268876933) (lf 1116999920173121560) (lf 7674593222366639472676) (lf 10268876933)) (node (lf 1423205656265465914) (lf 819738698689396760) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1810525) (lf 136350985551984) (lf 1810525) (lf 1810525)) (node (lf 16980599019) (lf 950373881993625642) (lf 16980599019) (lf 16980599019))) (node (node (lf 11611218085) (lf 927841584031383587) (lf 104465416290352) (lf 11611218085)) (node (lf 15503843527) (lf 102265856147486) (lf 15503843527) (lf 15503843527)) (node (lf 15369543845) (lf 918834385984782390) (lf 15369543845) (lf 15369543845)) (node (lf 3293455) (lf 1044951125180874820) (lf 3293455) (lf 3293455)))) (node (node (node (lf 13221666949) (lf 3457359) (lf 1071934784021839884) (lf 13221666949)) (node (lf 11142328842871013457934) (lf 138548129792030) (lf 140753326932028) (lf 11142328842871013457934)) (node (lf 8781650092566125297862) (lf 113261241761870) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1957999) (lf 9298113888429124780108) (lf 1957999) (lf 1957999))) (node (node (lf 147339658502148) (lf 3359103) (lf 6494001589552452780046) (lf 147339658502148)) (node (lf 9076626847213796245654) (lf 112159850496076) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1827015) (lf 113261241024558) (lf 1827015) (lf 1827015)) (node (lf 139104664461525) (lf 1004399483456716814) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 12282159239) (lf 10939531294) (lf 8560226089090658467876) (lf 12282159239)) (node (lf 175926222979120) (lf 819738702581776408) (lf 175926222979120) (lf 175926222979120)) (node (lf 193520556802136) (lf 927847081589604398) (lf 193520556802136) (lf 193520556802136)) (node (lf 141304224653533) (lf 1071979318672736304) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 127005875298439) (lf 105559559266368) (lf 8560226095687728234544) (lf 127005875298439)) (node (lf 99135754527527676485861384) (lf 116559775957022) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15503777959) (lf 7600923351756606799930) (lf 15503777959) (lf 15503777959)) (node (lf 3522847) (lf 738665108095467528) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11208351879) (lf 3408225) (lf 140748628738060) (lf 11208351879)) (node (lf 11289668611578869858322) (lf 105564660170816) (lf 8781587035567761784900) (lf 11289668611578869858322)) (node (lf 12396716465226540220488) (lf 138549740404782) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 131407344877774) (lf 1135023662652325972) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 113259295359110) (lf 102264245608506) (lf 104463134588942) (lf 113259295359110)) (node (lf 136901614297257) (lf 92369177526296) (lf 136901614297257) (lf 136901614297257)) (node (lf 5973286937) (lf 864793394579767354) (lf 5973286937) (lf 5973286937)) (node (lf 16577781943) (lf 950356289404665892) (lf 16577781943) (lf 16577781943))) (node (node (lf 2080595979) (lf 136352529449080) (lf 1062940778772791334) (lf 2080595979)) (node (lf 1630403) (lf 864774697781821464) (lf 1630403) (lf 1630403)) (node (lf 1876163) (lf 113256140750894) (lf 1876163) (lf 1876163)) (node (lf 17249009856) (lf 950367285863284792) (lf 17249009856) (lf 17249009856))) (node (node (lf 97318121808009) (lf 112163273179212) (lf 1153035865762168882) (lf 97318121808009)) (node (lf 8560262142083443753096) (lf 900819985864507422) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 128108474212521) (lf 102262098362426) (lf 128108474212521) (lf 128108474212521)) (node (lf 3309867) (lf 9002650693891923230728) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1106053) (lf 3359035) (lf 104462731935752) (lf 1106053)) (node (lf 129205167038635) (lf 138546787385411) (lf 8707800052675719594040) (lf 129205167038635)) (node (lf 100344827939109294114947140) (lf 927851479636181022) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040943819) (lf 105560633245760) (lf 16040943819) (lf 16040943819))) (node (node (lf 92919001325701) (lf 3309933) (lf 107756703416332) (lf 92919001325701)) (node (lf 16443187349) (lf 954863186225037366) (lf 1153055660864077932) (lf 16443187349)) (node (lf 64327672045637) (lf 1116998271979421760) (lf 64327672045637) (lf 64327672045637)) (node (lf 7986913395) (lf 122606552645644) (lf 7986913395) (lf 7986913395))) (node (node (lf 7748434236364146507923) (lf 878304192119652376) (lf 7674593213570546450452) (lf 7748434236364146507923)) (node (lf 105015911276699) (lf 1116985076766146584) (lf 105015911276699) (lf 105015911276699)) (node (lf 2056413) (lf 112161729675340) (lf 2056413) (lf 2056413)) (node (lf 9445854497302812229816) (lf 122608298541094) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 319523) (lf 109964249595950) (lf 1153029268155433002) (lf 319523)) (node (lf 8412634141899923931268) (lf 954846691403137048) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852564549) (lf 7379562420672666271798) (lf 7852564549) (lf 7852564549)) (node (lf 3227913) (lf 134154579509308) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2483101701) (lf 3227973) (lf 8781587002582412951560) (lf 2483101701)) (node (lf 129753983303844) (lf 11275468830) (lf 1062957271447273532) (lf 129753983303844)) (node (lf 1062970472298815684) (lf 7516979230) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 139104127639725) (lf 954873079682203720) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 2885804043) (lf 3408249) (lf 140753058463756) (lf 2885804043)) (node (lf 11437512780695877238806) (lf 105562780860480) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 974919) (lf 1135023665605214292) (lf 974919) (lf 974919)) (node (lf 13724936101522781798484) (lf 116012436029452) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1745045) (lf 11544059934) (lf 8781442902787499622436) (lf 1745045)) (node (lf 106115691405495) (lf 918817891967942680) (lf 106115691405495) (lf 106115691405495)) (node (lf 6241820749) (lf 918834384642424878) (lf 6241820749) (lf 6241820749)) (node (lf 2072701) (lf 1098994318964588586) (lf 2072701) (lf 2072701))) (node (node (lf 11611185285) (lf 864793393975787578) (lf 1071953475719888944) (lf 11611185285)) (node (lf 57729259987013) (lf 113260972589086) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274567) (lf 927841586313281590) (lf 7047274567) (lf 7047274567)) (node (lf 3277077) (lf 1071979320820219984) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1006706695) (lf 3293521) (lf 140747420631052) (lf 1006706695)) (node (lf 1369155863667154990) (lf 102265856852026) (lf 1044942878441013316) (lf 1369155863667154990)) (node (lf 8781650092016033906830) (lf 136350985945208) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129856897071) (lf 1117004865827897420) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 25840603750407) (lf 3473791) (lf 6494019603950962294798) (lf 25840603750407)) (node (lf 66524816023607) (lf 113259362123854) (lf 66524816023607) (lf 66524816023607)) (node (lf 1630359) (lf 136350985551918) (lf 1630359) (lf 1630359)) (node (lf 2023543) (lf 116008006680590) (lf 2023543) (lf 2023543))) (node (node (lf 48932092846089) (lf 136352529055774) (lf 1153035864822644772) (lf 48932092846089)) (node (lf 141300197744817) (lf 7379535382582227583000) (lf 141300197744817) (lf 141300197744817)) (node (lf 876645) (lf 1116998268757737518) (lf 876645) (lf 876645)) (node (lf 1153060609606910172) (lf 140752455073840) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 8486322021408760414342) (lf 1116998268757737507) (lf 1153035865627951152) (lf 8486322021408760414342)) (node (lf 114912455598217) (lf 138550008840222) (lf 114912455598217) (lf 114912455598217)) (node (lf 62129454227529) (lf 9150449853951027707962) (lf 62129454227529) (lf 62129454227529)) (node (lf 3260709) (lf 1044909887320064008) (lf 3260709) (lf 3260709)))) (node (node (node (lf 7305658333200028598407) (lf 3514795) (lf 104465416192012) (lf 7305658333200028598407)) (node (lf 12550856883) (lf 116559776448596) (lf 1153049061109858372) (lf 12550856883)) (node (lf 114912858316945) (lf 100066833203254) (lf 114912858316945) (lf 114912858316945)) (node (lf 62129856946281) (lf 1135043453861691488) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11879456911) (lf 116559172468820) (lf 140747018305550) (lf 11879456911)) (node (lf 16711688377) (lf 837753097467183128) (lf 16711688377) (lf 16711688377)) (node (lf 14564368537) (lf 1116994973712973882) (lf 14564368537) (lf 14564368537)) (node (lf 66528306077753) (lf 122606552842276) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1532059) (lf 100067101401142) (lf 1153035864956862502) (lf 1532059)) (node (lf 42336097181701) (lf 7600959361861928157208) (lf 42336097181701) (lf 42336097181701)) (node (lf 1892547) (lf 116554675683374) (lf 1892547) (lf 1892547)) (node (lf 3195139) (lf 1062965522885083192) (lf 3195139) (lf 3195139))) (node (node (lf 128104447385737) (lf 113262784806990) (lf 104465953161272) (lf 128104447385737)) (node (lf 13893214411) (lf 864793387331960862) (lf 13893214411) (lf 13893214411)) (node (lf 1049465172316979368) (lf 1135009369001164858) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3178801) (lf 6493992579054663139336) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1597573) (lf 3244349) (lf 1062924286098374664) (lf 1597573)) (node (lf 1053944578930204834) (lf 1135043458626453624) (lf 8781695115361749106744) (lf 1053944578930204834)) (node (lf 100344827939109294114897932) (lf 1117002666804314142) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9224444023324234301610) (lf 1135012667536048192) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 110512261243017) (lf 3375473) (lf 134148203708428) (lf 110512261243017)) (node (lf 134152768077972) (lf 1135007171320184886) (lf 134152768077972) (lf 134152768077972)) (node (lf 102762974726248130400632852) (lf 109962437984328) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443662515) (lf 122606955347980) (lf 16443662515) (lf 16443662515))) (node (node (lf 1243006692703223812) (lf 954852741401444376) (lf 1062930883168141332) (lf 1243006692703223812)) (node (lf 102816351084699) (lf 864785696656195608) (lf 102816351084699) (lf 102816351084699)) (node (lf 1826971) (lf 113261241303118) (lf 1826971) (lf 1826971)) (node (lf 2056315) (lf 950356289807319082) (lf 2056315) (lf 2056315))) (node (node (lf 1368227) (lf 116561319460910) (lf 7674647272159237783600) (lf 1368227)) (node (lf 5302198343) (lf 1116976278525444120) (lf 5302198343) (lf 5302198343)) (node (lf 16443580645) (lf 864791190456238134) (lf 16443580645) (lf 16443580645)) (node (lf 3195149) (lf 17181696060) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630618117) (lf 3162439) (lf 8781695088973470040072) (lf 4630618117)) (node (lf 61026184060971) (lf 102264245534750) (lf 1062963868517138492) (lf 61026184060971)) (node (lf 12322920481182758551622) (lf 138546787516446) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 130307497500845) (lf 1117002666804510792) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 11476885643) (lf 3539321) (lf 140753863868428) (lf 11476885643)) (node (lf 135802505339063) (lf 927851484065415240) (lf 135802505339063) (lf 135802505339063)) (node (lf 1777875) (lf 136350717116528) (lf 1777875) (lf 1777875)) (node (lf 16712114419) (lf 129757338238988) (lf 16712114419) (lf 16712114419))) (node (node (lf 3691192343) (lf 107214597963806) (lf 1153022670682914852) (lf 3691192343)) (node (lf 12886466746) (lf 83570400280600) (lf 12886466746) (lf 12886466746)) (node (lf 16980353237) (lf 864793387331960878) (lf 16980353237) (lf 16980353237)) (node (lf 14020088513050675347548) (lf 950360688256548912) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 56628540203047) (lf 102261024309283) (lf 1044939578966605872) (lf 56628540203047)) (node (lf 57729796874309) (lf 138549740404766) (lf 57729796874309) (lf 57729796874309)) (node (lf 6912794663) (lf 100063075106870) (lf 6912794663) (lf 6912794663)) (node (lf 3424537) (lf 1099008065611399276) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4764852231) (lf 3490133) (lf 1062939679260966924) (lf 4764852231)) (node (lf 106114751766697) (lf 116559508013140) (lf 1071971073275052112) (lf 106114751766697)) (node (lf 62127843434573) (lf 105564391079982) (lf 62127843434573) (lf 62127843434573)) (node (lf 7449960527) (lf 113257214640206) (lf 7449960527) (lf 7449960527))) (node (node (lf 9961593097067773902854) (lf 89620399390744) (lf 7674638246268285353998) (lf 9961593097067773902854)) (node (lf 1405189058732695606) (lf 1117009265485086804) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 6510288981) (lf 900819992575541302) (lf 6510288981) (lf 6510288981)) (node (lf 7986896951) (lf 1062965520066510862) (lf 7986896951) (lf 7986896951))) (node (node (lf 10330573028832560988168) (lf 13087637672) (lf 1153052357497307172) (lf 10330573028832560988168)) (node (lf 17248559289) (lf 837753100017549336) (lf 17248559289) (lf 17248559289)) (node (lf 942183) (lf 109957605818414) (lf 942183) (lf 942183)) (node (lf 25636585590) (lf 950367285460631602) (lf 25636585590) (lf 25636585590))) (node (node (lf 92919941079177) (lf 954873085252239432) (lf 8781713125362212110384) (lf 92919941079177)) (node (lf 119311039013001) (lf 112155286683678) (lf 119311039013001) (lf 119311039013001)) (node (lf 13282196222757368004680) (lf 900822187572265018) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3211559) (lf 6051171642093026263048) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1188963496369373188) (lf 3260771) (lf 1062946276330831884) (lf 1188963496369373188)) (node (lf 16308986035) (lf 138550009004156) (lf 8707908152260916215888) (lf 16308986035)) (node (lf 114912791199888) (lf 918836589839876154) (lf 114912791199888) (lf 114912791199888)) (node (lf 62129856913457) (lf 950352988990685192) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14026940553) (lf 9664462915) (lf 7674728318260832927758) (lf 14026940553)) (node (lf 136902151184553) (lf 927825091356770328) (lf 136902151184553) (lf 136902151184553)) (node (lf 761939) (lf 954868685662224448) (lf 761939) (lf 761939)) (node (lf 13872496542763149099064) (lf 1044957720103157796) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1810581) (lf 107215270019136) (lf 7231916403891613597738) (lf 1810581)) (node (lf 97926681079912863791333380) (lf 9150485864056349065240) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925283) (lf 7516979246) (lf 1925283) (lf 1925283)) (node (lf 3260675) (lf 1099000916973879352) (lf 3260675) (lf 3260675))) (node (node (lf 128105521160329) (lf 116554675683395) (lf 140749836877880) (lf 128105521160329)) (node (lf 13893197963) (lf 102261024309278) (lf 13893197963) (lf 13893197963)) (node (lf 1925227) (lf 900825486107148352) (lf 1925227) (lf 1925227)) (node (lf 3326257) (lf 6494001586253917896712) (lf 3326257) (lf 3326257)))))) (node (node (node (node (node (lf 90119) (lf 3309875) (lf 7674638242969750470664) (lf 90119)) (node (lf 8560118009301034107016) (lf 1117009268907638868) (lf 1098982775032021048) (lf 8560118009301034107016)) (node (lf 59928820162629) (lf 918839882200645662) (lf 59928820162629) (lf 59928820162629)) (node (lf 8255266859) (lf 927847082797678656) (lf 8255266859) (lf 8255266859))) (node (node (lf 1188989885655097348) (lf 3228009) (lf 104465953128460) (lf 1188989885655097348)) (node (lf 12416606357) (lf 9664593966) (lf 1153051260938453072) (lf 12416606357)) (node (lf 942163) (lf 1116994973444538426) (lf 942163) (lf 942163)) (node (lf 62129454063665) (lf 122604673794056) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1812111379) (lf 136352529252472) (lf 1153035863346249742) (lf 1812111379)) (node (lf 33539064487963) (lf 1134990677302820888) (lf 33539064487963) (lf 33539064487963)) (node (lf 1007691) (lf 954873083708735560) (lf 1007691) (lf 1007691)) (node (lf 136905641238745) (lf 950356289538883622) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 157232243326990) (lf 11544060000) (lf 936842186350624810) (lf 157232243326990)) (node (lf 112713432342661) (lf 9150503878454858579992) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315726437) (lf 7084387493895012302902) (lf 7315726437) (lf 7315726437)) (node (lf 3416479) (lf 116011630624828) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1335435) (lf 3408193) (lf 140750240153608) (lf 1335435)) (node (lf 130304007577771) (lf 837753103238774808) (lf 107764890763324) (lf 130304007577771)) (node (lf 130306155323589) (lf 1135019264605519902) (lf 130306155323589) (lf 130306155323589)) (node (lf 68727060930637) (lf 9298077857433082495048) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 7379454317793767399558) (lf 3178869) (lf 1071964470836232204) (lf 7379454317793767399558)) (node (lf 31339772698647) (lf 102264245846074) (lf 31339772698647) (lf 31339772698647)) (node (lf 9003002018649834406036) (lf 1135019267558703180) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 66528306159701) (lf 116010825220108) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 14295408787) (lf 107212585041944) (lf 1153035863748902932) (lf 14295408787)) (node (lf 1126002723126591642) (lf 94568201453592) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1663131) (lf 11543642208) (lf 1663131) (lf 1663131)) (node (lf 1007723) (lf 116011228807210) (lf 1007723) (lf 1007723))) (node (node (lf 160535408844834) (lf 837769590745808950) (lf 8560118009296671146032) (lf 160535408844834)) (node (lf 13893181639) (lf 11544100894) (lf 13893181639) (lf 13893181639)) (node (lf 15906676901) (lf 900819987475267638) (lf 15906676901) (lf 15906676901)) (node (lf 3162383) (lf 17181597886) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11074084997) (lf 3457357) (lf 792711602964119564) (lf 11074084997)) (node (lf 61026049810471) (lf 9664462878) (lf 140753058463804) (lf 61026049810471)) (node (lf 131405666967755) (lf 105564660367424) (lf 131405666967755) (lf 131405666967755)) (node (lf 1135037413930401964) (lf 927853680941187148) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 1207006482449645572) (lf 3416479) (lf 7674584203072756809742) (lf 1207006482449645572)) (node (lf 7010591510958326464662) (lf 1135017066924834888) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1728711) (lf 105564659515438) (lf 1728711) (lf 1728711)) (node (lf 16980582645) (lf 17181696012) (lf 16980582645) (lf 16980582645))) (node (node (lf 10268893319) (lf 112163272884254) (lf 140750240383012) (lf 10268893319)) (node (lf 1441187618913452080) (lf 7527091320773662916632) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1827023) (lf 1135009369000722478) (lf 1827023) (lf 1827023)) (node (lf 141304224768237) (lf 950373882396278832) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 88859811120685952352403462) (lf 927848738507571264) (lf 8707746005082144538672) (lf 88859811120685952352403462)) (node (lf 99135754527527676485877828) (lf 109962706092062) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16577847527) (lf 9298276005921082507318) (lf 16577847527) (lf 16577847527)) (node (lf 3440927) (lf 140753864646772) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11208302727) (lf 3440987) (lf 882796790993436684) (lf 11208302727)) (node (lf 105564995944592) (lf 11543904302) (lf 140753864474740) (lf 105564995944592)) (node (lf 62127843418185) (lf 11275075630) (lf 62127843418185) (lf 62127843418185)) (node (lf 110620845065368920025317422) (lf 1117009263874277460) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 927820697673220230) (lf 9664225326) (lf 8781451897892126474254) (lf 927820697673220230)) (node (lf 16711622839) (lf 136349106503792) (lf 16711622839) (lf 16711622839)) (node (lf 8120967257) (lf 100067101769782) (lf 8120967257) (lf 8120967257)) (node (lf 16712130791) (lf 936830091924209684) (lf 16712130791) (lf 16712130791))) (node (node (lf 7969822186296669536392) (lf 109962437656611) (lf 1153018272770555942) (lf 7969822186296669536392)) (node (lf 581699) (lf 7527136356769936703512) (lf 581699) (lf 581699)) (node (lf 1892581) (lf 112156629106734) (lf 1892581) (lf 1892581)) (node (lf 141304157634752) (lf 116010825252920) (lf 141304157634752) (lf 141304157634752))) (node (node (lf 128105521160359) (lf 1135017070347386952) (lf 140749434224690) (lf 128105521160359)) (node (lf 8560226109437932765320) (lf 138546786975774) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 128108608430249) (lf 954865382027067450) (lf 128108608430249) (lf 128108608430249)) (node (lf 3195179) (lf 7674485120582419595272) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 155659) (lf 3178809) (lf 7674647250169005228040) (lf 155659)) (node (lf 10994736874783047434250) (lf 13087146080) (lf 8781532985775163473976) (lf 10994736874783047434250)) (node (lf 59929625468997) (lf 105560632983582) (lf 59929625468997) (lf 59929625468997)) (node (lf 15906726091) (lf 954868681635692608) (lf 15906726091) (lf 15906726091))) (node (node (lf 110511187370119) (lf 3178861) (lf 1071957873766367244) (lf 110511187370119)) (node (lf 16443138197) (lf 864791193677463606) (lf 1153052362060709992) (lf 16443138197)) (node (lf 1990867) (lf 954868685393788992) (lf 1990867) (lf 1990867)) (node (lf 13577312605488242360368) (lf 1004417075240370184) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10134659219) (lf 107212584501272) (lf 1153051256509267982) (lf 10134659219)) (node (lf 11585104750433446215706) (lf 837761899868667928) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 1827037) (lf 927853684967718988) (lf 1827037) (lf 1827037)) (node (lf 141303956185273) (lf 1004403883113906214) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1581201) (lf 102259078152238) (lf 1071961176328224810) (lf 1581201)) (node (lf 117111747289221) (lf 927825093638864920) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852630117) (lf 837769592691966006) (lf 7852630117) (lf 7852630117)) (node (lf 3383707) (lf 129757338239036) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1089541) (lf 3547567) (lf 1153029265873731592) (lf 1089541)) (node (lf 1062946280693907620) (lf 83572548304920) (lf 17181425724) (lf 1062946280693907620)) (node (lf 1062963875027697860) (lf 116554675683358) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 13429788191944845590604) (lf 9150512912042392404040) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 1812045835) (lf 3309941) (lf 1071971067906097164) (lf 1812045835)) (node (lf 11437512781245968695318) (lf 900825488254632000) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 974937) (lf 116559507619924) (lf 974937) (lf 974937)) (node (lf 68727329300565) (lf 14161526796) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 14295441557) (lf 1134990677302861848) (lf 7231916400593078714404) (lf 14295441557)) (node (lf 1423205656265465914) (lf 837753097467314200) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 6510321749) (lf 138550008840304) (lf 6510321749) (lf 6510321749)) (node (lf 16980598971) (lf 1044951123436044330) (lf 16980598971) (lf 16980598971))) (node (node (lf 95119098552453) (lf 100062001020963) (lf 936845484885508144) (lf 95119098552453)) (node (lf 13893165191) (lf 105564391079966) (lf 13893165191) (lf 13893165191)) (node (lf 1892455) (lf 918834387058524214) (lf 1892455) (lf 1892455)) (node (lf 3178773) (lf 1098994320709419076) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13221798021) (lf 3490127) (lf 792714901499052044) (lf 13221798021)) (node (lf 1450033) (lf 11544101008) (lf 140753461166140) (lf 1450033)) (node (lf 8191291231262545068174) (lf 116559776645204) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7584211051) (lf 112157703012428) (lf 7584211051) (lf 7584211051))) (node (node (lf 1171471) (lf 3383707) (lf 7674593210272011567118) (lf 1171471)) (node (lf 9076653869361651826838) (lf 112159850627148) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2023647) (lf 116559775957038) (lf 2023647) (lf 2023647)) (node (lf 16980549861) (lf 950357387439915022) (lf 16980549861) (lf 16980549861))) (node (node (lf 1253401) (lf 13087014942) (lf 8707800041680603316260) (lf 1253401)) (node (lf 12953575609) (lf 9150404799263056248856) (lf 12953575609) (lf 12953575609)) (node (lf 193520556802128) (lf 954868679756480558) (lf 193520556802128) (lf 193520556802128)) (node (lf 139104664527069) (lf 1098994319367241776) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 819747502366670982) (lf 107215269396544) (lf 8707800048277673082928) (lf 819747502366670982)) (node (lf 128106595147973) (lf 11543511070) (lf 128106595147973) (lf 128106595147973)) (node (lf 9076870068535266164902) (lf 7822284280641524072506) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3178789) (lf 792708304429219848) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13355835527) (lf 3440993) (lf 792726996127137804) (lf 13355835527)) (node (lf 11289920815357227327522) (lf 109962706681928) (lf 1153035866970128452) (lf 11289920815357227327522)) (node (lf 12396716473473078771784) (lf 837769597523804214) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 16040935630) (lf 9298276022413756923988) (lf 16040935630) (lf 16040935630))) (node (node (lf 9731956873) (lf 107214867136570) (lf 882783596854083598) (lf 9731956873)) (node (lf 136901614297241) (lf 94568200781848) (lf 136901614297241) (lf 136901614297241)) (node (lf 8120901657) (lf 954865387127341114) (lf 8120901657) (lf 8120901657)) (node (lf 2039929) (lf 1004399484933111844) (lf 2039929) (lf 2039929))) (node (node (lf 3959676955) (lf 11543101475) (lf 140748628918310) (lf 3959676955)) (node (lf 1663171) (lf 864774698855563288) (lf 1663171) (lf 1663171)) (node (lf 1876131) (lf 113257214492718) (lf 1876131) (lf 1876131)) (node (lf 141304157634752) (lf 1004410481391730744) (lf 141304157634752) (lf 141304157634752))) (node (node (lf 128104984289445) (lf 1117004870861127756) (lf 1153049059901898802) (lf 128104984289445)) (node (lf 1663051) (lf 918834384642424862) (lf 1663051) (lf 1663051)) (node (lf 136904835670185) (lf 1116994970223116346) (lf 136904835670185) (lf 136904835670185)) (node (lf 3326251) (lf 1152999579059339272) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1138821) (lf 3391803) (lf 882780298319200264) (lf 1138821)) (node (lf 129204227498123) (lf 138551552344160) (lf 8781587028970692018232) (lf 129204227498123)) (node (lf 100344237589254090412032012) (lf 954873077803057182) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040943787) (lf 1116998268757999680) (lf 16040943787) (lf 16040943787))) (node (node (lf 110511187370117) (lf 3342701) (lf 114354578489356) (lf 110511187370117)) (node (lf 16443023509) (lf 100065222590518) (lf 16443023509) (lf 16443023509)) (node (lf 64327135043605) (lf 1135012670488936512) (lf 64327135043605) (lf 64327135043605)) (node (lf 8255348851) (lf 116009617113100) (lf 8255348851) (lf 8255348851))) (node (node (lf 1220629) (lf 878307490654584856) (lf 7674638249566820237332) (lf 1220629)) (node (lf 138001528610995) (lf 1134999475275661336) (lf 138001528610995) (lf 138001528610995)) (node (lf 1810587) (lf 1117004869317623884) (lf 1810587) (lf 1810587)) (node (lf 9187586568371679461560) (lf 950367284655325222) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 352291) (lf 112163272884270) (lf 1153035865225297962) (lf 352291)) (node (lf 8412670170696942895236) (lf 9150539907251877609496) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852564517) (lf 7527136373262611120182) (lf 7852564517) (lf 7852564517)) (node (lf 3293449) (lf 134155384815676) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630585349) (lf 3260741) (lf 9002947931467330224136) (lf 4630585349)) (node (lf 129754184655012) (lf 11543904286) (lf 1071964470836232252) (lf 129754184655012)) (node (lf 1695823) (lf 136347495694366) (lf 1695823) (lf 1695823)) (node (lf 130307900154029) (lf 9150539933640156676168) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 5033517067) (lf 3424633) (lf 1071986461069115404) (lf 5033517067)) (node (lf 105015777091763) (lf 1116998270368809024) (lf 105015777091763) (lf 105015777091763)) (node (lf 581655) (lf 11275206752) (lf 581655) (lf 581655)) (node (lf 13724936103172250566740) (lf 122609505796108) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 14295408773) (lf 13087637534) (lf 9002803831672416895012) (lf 14295408773)) (node (lf 105565935583414) (lf 927825091356901400) (lf 105565935583414) (lf 105565935583414)) (node (lf 8389369941) (lf 927841584031383598) (lf 8389369941) (lf 8389369941)) (node (lf 68727732084797) (lf 140751649718314) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 15369347237) (lf 878307492936286266) (lf 140749300006960) (lf 15369347237)) (node (lf 40136939708425) (lf 116559507521566) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047274535) (lf 954863183003811894) (lf 7047274535) (lf 7047274535)) (node (lf 3293461) (lf 140752455336016) (lf 3293461) (lf 3293461)))) (node (node (node (lf 2617319431) (lf 3375445) (lf 792723697592205324) (lf 2617319431)) (node (lf 167133284016174) (lf 105564391735360) (lf 140750643249220) (lf 167133284016174)) (node (lf 1712209) (lf 138550009200764) (lf 1712209) (lf 1712209)) (node (lf 7584211023) (lf 954876378217087054) (lf 7584211023) (lf 7584211023))) (node (node (lf 43432789794823) (lf 3506559) (lf 8781415869095107444750) (lf 43432789794823)) (node (lf 66524279136281) (lf 113259362254926) (lf 66524279136281) (lf 66524279136281)) (node (lf 2023575) (lf 138550008840238) (lf 2023575) (lf 2023575)) (node (lf 991351) (lf 122605076447246) (lf 991351) (lf 991351))) (node (node (lf 10330573011789929414664) (lf 138549404860446) (lf 1153049058962374692) (lf 10330573011789929414664)) (node (lf 17248559295) (lf 7527109335172172431384) (lf 17248559295) (lf 17248559295)) (node (lf 942181) (lf 1135012667535654958) (lf 942181) (lf 942181)) (node (lf 1139548161054703836) (lf 950360688390766642) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1035927981061849222) (lf 1116998268757762112) (lf 8707908134668730171440) (lf 1035927981061849222)) (node (lf 128107668906181) (lf 102258474074142) (lf 128107668906181) (lf 128107668906181)) (node (lf 66528037642313) (lf 7600959380553625829434) (lf 66528037642313) (lf 66528037642313)) (node (lf 3309861) (lf 1062924286097981448) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1122313) (lf 3539297) (lf 882802288551657484) (lf 1122313)) (node (lf 12282388627) (lf 11543904352) (lf 1153051260133146692) (lf 12282388627)) (node (lf 114912858284177) (lf 100066833334326) (lf 114912858284177) (lf 114912858284177)) (node (lf 62129856946257) (lf 1135043453861691504) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 14026940559) (lf 116561319952468) (lf 936853185627815950) (lf 14026940559)) (node (lf 12416524441) (lf 864774695634059288) (lf 12416524441) (lf 12416524441)) (node (lf 16711885001) (lf 900825490133680192) (lf 16711885001) (lf 16711885001)) (node (lf 13872496543863466164312) (lf 122608298524708) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12550627475) (lf 105564659515427) (lf 1153051258119880742) (lf 12550627475)) (node (lf 55531042054213) (lf 7822320290746845429784) (lf 55531042054213) (lf 55531042054213)) (node (lf 1892515) (lf 116555749425198) (lf 1892515) (lf 1892515)) (node (lf 3219847) (lf 1071972722139840568) (lf 3219847) (lf 3219847))) (node (node (lf 101716705222793) (lf 1117005970372755534) (lf 882806686598266936) (lf 101716705222793)) (node (lf 15772262603) (lf 900822184887795742) (lf 15772262603) (lf 15772262603)) (node (lf 9150634525732254580904) (lf 9298276008120105762874) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3211569) (lf 7674584199774221926408) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1138823) (lf 3277117) (lf 140746615652360) (lf 1138823)) (node (lf 1053936882281627786) (lf 83572547633176) (lf 1153049060304551992) (lf 1053936882281627786)) (node (lf 114912724082885) (lf 1135017065582231582) (lf 114912724082885) (lf 114912724082885)) (node (lf 1941613) (lf 9298276011418640646208) (lf 1941613) (lf 1941613))) (node (node (lf 6198790635083801870468) (lf 3457393) (lf 17180360716) (lf 6198790635083801870468)) (node (lf 134152365310100) (lf 864793392700719162) (lf 134152365310100) (lf 134152365310100)) (node (lf 134704738771141) (lf 1117002670025932872) (lf 134704738771141) (lf 134704738771141)) (node (lf 16846315699) (lf 116010288283660) (lf 16846315699) (lf 16846315699))) (node (node (lf 1243039678052057092) (lf 954870333587488792) (lf 140747420958740) (lf 1243039678052057092)) (node (lf 855786745484361882) (lf 900814493675225112) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1728715) (lf 1117005968829251662) (lf 1728715) (lf 1728715)) (node (lf 1024123) (lf 950357389318963242) (lf 1024123) (lf 1024123))) (node (node (lf 1400995) (lf 13087014958) (lf 8781451916583824146480) (lf 1400995)) (node (lf 6912811079) (lf 1134990677303361560) (lf 6912811079) (lf 6912811079)) (node (lf 15638241477) (lf 864791191529979958) (lf 15638241477) (lf 15638241477)) (node (lf 3244301) (lf 122609506697296) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2483200005) (lf 3424585) (lf 8781713103371979554824) (lf 2483200005)) (node (lf 26941189316623) (lf 105562780467230) (lf 1071971067906097212) (lf 26941189316623)) (node (lf 12322785372643846045710) (lf 1135043453861691422) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 139104127393965) (lf 1135017065582428232) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 13624500363) (lf 3187075) (lf 7674512145478718750734) (lf 13624500363)) (node (lf 105015642841255) (lf 954873081829687368) (lf 105015642841255) (lf 105015642841255)) (node (lf 1827033) (lf 138549740404848) (lf 1827033) (lf 1827033)) (node (lf 139104664576213) (lf 130856849883148) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 2080563219) (lf 107214866432030) (lf 936838887815741476) (lf 2080563219)) (node (lf 12886466742) (lf 1116976278525034520) (lf 12886466742) (lf 12886466742)) (node (lf 1810645) (lf 900822184887795758) (lf 1810645) (lf 1810645)) (node (lf 14020088513050675347516) (lf 1004403883784994864) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10846928735012479320070) (lf 102265520914490) (lf 1071961176730878000) (lf 10846928735012479320070)) (node (lf 44535120437257) (lf 11543101470) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040927463) (lf 1116992771199860790) (lf 16040927463) (lf 16040927463)) (node (lf 3490073) (lf 140753327775852) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2617434119) (lf 3359063) (lf 1071946878649925644) (lf 2617434119)) (node (lf 97318390276241) (lf 11275468896) (lf 140751448555600) (lf 97318390276241)) (node (lf 53331750412361) (lf 109962437656622) (lf 53331750412361) (lf 53331750412361)) (node (lf 7449960495) (lf 1117005965339394126) (lf 7449960495) (lf 7449960495))) (node (node (lf 9961593105863866925062) (lf 83572547936280) (lf 8560081961807954444302) (lf 9961593105863866925062)) (node (lf 1405189058262908952) (lf 1135023663994601556) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 5973385289) (lf 918834391085056054) (lf 5973385289) (lf 5973385289)) (node (lf 974951) (lf 1071979316391034894) (lf 974951) (lf 974951))) (node (node (lf 84122774184073) (lf 102265856147491) (lf 1153014974235623462) (lf 84122774184073)) (node (lf 17248559281) (lf 837753101091291160) (lf 17248559281) (lf 17248559281)) (node (lf 843843) (lf 109958679560238) (lf 843843) (lf 843843)) (node (lf 25636585582) (lf 1062965522482430002) (lf 25636585582) (lf 25636585582))) (node (node (lf 128104447402149) (lf 109962102308936) (lf 1153051258790969392) (lf 128104447402149)) (node (lf 128107132035209) (lf 113254932529182) (lf 128107132035209) (lf 128107132035209)) (node (lf 13282196226605860044872) (lf 9150485882748046737466) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3227943) (lf 6124958618387998687240) (lf 3227943) (lf 3227943)))) (node (node (node (lf 9740205143286557491204) (lf 3309923) (lf 1071953475719790604) (lf 9740205143286557491204)) (node (lf 16308920467) (lf 100065222246446) (lf 8781695128555888640080) (lf 16308920467)) (node (lf 114912791167120) (lf 927843789094633530) (lf 114912791167120) (lf 114912791167120)) (node (lf 62129856716849) (lf 950357387037261832) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 114910844559497) (lf 13087408224) (lf 8781532962685419290638) (lf 114910844559497)) (node (lf 136901614182553) (lf 954846689523646488) (lf 136901614182553) (lf 136901614182553)) (node (lf 761931) (lf 105564659777600) (lf 761931) (lf 761931)) (node (lf 141303956300021) (lf 1071979317867429924) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 14765211796) (lf 112161730093132) (lf 7674638261661448142890) (lf 14765211796)) (node (lf 97926681115941660810297348) (lf 9298059816646293913624) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990851) (lf 136347495694382) (lf 1990851) (lf 1990851)) (node (lf 3285391) (lf 140749837066296) (lf 3285391) (lf 3285391))) (node (node (lf 6789194545579406164104) (lf 116561319559252) (lf 882809992917844024) (lf 6789194545579406164104)) (node (lf 8634004080183119200394) (lf 102262098051102) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7449976939) (lf 7822338327135587500096) (lf 7449976939) (lf 7449976939)) (node (lf 3162419) (lf 7674593206973476683784) (lf 3162419) (lf 3162419)))))) (node (node (node (node (node (lf 155655) (lf 3359031) (lf 8560081958509419560968) (lf 155655)) (node (lf 1400875) (lf 1135023667417153620) (lf 140750240546872) (lf 1400875)) (node (lf 44535388872717) (lf 927847081589604382) (lf 44535388872717) (lf 44535388872717)) (node (lf 7181262891) (lf 927847083871420480) (lf 7181262891) (lf 7181262891))) (node (node (lf 92918464454791) (lf 3260777) (lf 882806686598234124) (lf 92918464454791)) (node (lf 16443187379) (lf 136349106503726) (lf 1153052360450097232) (lf 16443187379)) (node (lf 679955) (lf 1135009371954053178) (lf 679955) (lf 679955)) (node (lf 13577312605488510992464) (lf 122608298295304) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3422724115) (lf 138551552508028) (lf 8781695092272004923406) (lf 3422724115)) (node (lf 33539064422427) (lf 94569275523096) (lf 33539064422427) (lf 33539064422427)) (node (lf 614427) (lf 109962706288712) (lf 614427) (lf 614427)) (node (lf 136905641238713) (lf 1004399485067329574) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1288046537603203086) (lf 13087637600) (lf 1062942977796046890) (lf 1288046537603203086)) (node (lf 125908377215173) (lf 9298077831044803428376) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852597349) (lf 7379535399074901999670) (lf 7852597349) (lf 7852597349)) (node (lf 3449251) (lf 116012436029500) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1597579) (lf 3440961) (lf 7674728314962298044424) (lf 1597579)) (node (lf 130303739125925) (lf 918817896531591192) (lf 114361960628284) (lf 130303739125925)) (node (lf 130306960662733) (lf 113256140750878) (lf 130306960662733) (lf 130306960662733)) (node (lf 68726792429645) (lf 7822347338732888768584) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 7379454317793767399556) (lf 3195253) (lf 1098986069003108364) (lf 7379454317793767399556)) (node (lf 65424767508519) (lf 102264245977146) (lf 65424767508519) (lf 65424767508519)) (node (lf 9002984002601856041108) (lf 113260972736590) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 68727329415253) (lf 122607894986764) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1253525) (lf 89620399128600) (lf 1153049057888632852) (lf 1253525)) (node (lf 68723839311931) (lf 1116987275789402136) (lf 68723839311931) (lf 68723839311931)) (node (lf 2056347) (lf 136350985551968) (lf 2056347) (lf 2056347)) (node (lf 1007675) (lf 122608298573866) (lf 1007675) (lf 1007675))) (node (node (lf 1315106069256880132) (lf 864791194952532022) (lf 8781478938181588418608) (lf 1315106069256880132)) (node (lf 15503794375) (lf 11274666014) (lf 15503794375) (lf 15503794375)) (node (lf 16443547845) (lf 900819988549009462) (lf 16443547845) (lf 16443547845)) (node (lf 3211535) (lf 17181696190) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13221568645) (lf 3359055) (lf 882783596853706764) (lf 13221568645)) (node (lf 61026049810447) (lf 9664593950) (lf 1071986461069115452) (lf 61026049810447)) (node (lf 131405666967695) (lf 109962706878536) (lf 131405666967695) (lf 131405666967695)) (node (lf 9298226494919463764140) (lf 954875277631717452) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 147339658502154) (lf 3506557) (lf 8707601871202370748430) (lf 147339658502154)) (node (lf 9076653869361651925158) (lf 927853683088670796) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2023635) (lf 109962706092078) (lf 2023635) (lf 2023635)) (node (lf 16712114405) (lf 1004392886386851854) (lf 16712114405) (lf 16712114405))) (node (node (lf 12282175639) (lf 113262784528414) (lf 7674728330355460833316) (lf 12282175639)) (node (lf 175926223011896) (lf 7822239225953552613400) (lf 175926223011896) (lf 175926223011896)) (node (lf 1585320401323098192) (lf 900825483422728238) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 139105067245805) (lf 1004417077924724784) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 100616656707719) (lf 105559559241763) (lf 8781532981377116962864) (lf 100616656707719)) (node (lf 99135164195684672269221896) (lf 112161729380382) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040911015) (lf 7379562422871689527354) (lf 16040911015) (lf 16040911015)) (node (lf 3473695) (lf 140753864745076) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13355786375) (lf 3318163) (lf 936839987327189004) (lf 13355786375)) (node (lf 105564995911824) (lf 100067102031926) (lf 8560226106682844512324) (lf 105564995911824)) (node (lf 62128917192781) (lf 11275206702) (lf 62128917192781) (lf 62128917192781)) (node (lf 131407344877774) (lf 1135023662652194900) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 113259362508938) (lf 13087408174) (lf 7231952417295469838350) (lf 113259362508938)) (node (lf 136902151184567) (lf 138548129792112) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510288921) (lf 1116992774689718326) (lf 6510288921) (lf 6510288921)) (node (lf 16712130743) (lf 1004393987374891044) (lf 16712130743) (lf 16712130743))) (node (node (lf 1269787) (lf 11275075619) (lf 104464745201702) (lf 1269787)) (node (lf 614467) (lf 7600923333064909127704) (lf 614467) (lf 614467)) (node (lf 1925349) (lf 1135019264605519918) (lf 1925349) (lf 1925349)) (node (lf 141304157634752) (lf 116011228921912) (lf 141304157634752) (lf 141304157634752))) (node (node (lf 128104447402121) (lf 927853686511222860) (lf 936853188043735090) (lf 128104447402121)) (node (lf 8560262138234951729288) (lf 837769590141796382) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136904835899593) (lf 954865383100809274) (lf 136904835899593) (lf 136904835899593)) (node (lf 3244331) (lf 8707502788712033533960) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 548875) (lf 3211577) (lf 7674674271766769500168) (lf 548875)) (node (lf 10994736881380117200906) (lf 136352529055840) (lf 1153029269094957112) (lf 10994736881380117200906)) (node (lf 51132458639373) (lf 1116998268757737502) (lf 51132458639373) (lf 51132458639373)) (node (lf 15906726059) (lf 9150539929242110165056) (lf 15906726059) (lf 15906726059))) (node (node (lf 92918464454789) (lf 3244397) (lf 140749836845068) (lf 92918464454789)) (node (lf 12416491669) (lf 900819990696493110) (lf 1153055660595642472) (lf 12416491669)) (node (lf 1728659) (lf 105564391342144) (lf 1728659) (lf 1728659)) (node (lf 13577312604388730732592) (lf 122605076070412) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 12013707411) (lf 837753097467224088) (lf 1153052356020912142) (lf 12013707411)) (node (lf 11585104749883086422042) (lf 864783497632940056) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1810643) (lf 954875282731991116) (lf 1810643) (lf 1810643)) (node (lf 9445854497302812360920) (lf 116009617293350) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 12886147216) (lf 107214866432046) (lf 140750240432170) (lf 12886147216)) (node (lf 8412670172896167502018) (lf 9298086838244058185752) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315693637) (lf 837769593765707830) (lf 7315693637) (lf 7315693637)) (node (lf 3178761) (lf 130856044576828) (lf 3178761) (lf 3178761)))) (node (node (node (lf 872488965) (lf 3178821) (lf 8560226073697495678984) (lf 872488965)) (node (lf 1062946280693907620) (lf 1116976280136253464) (lf 936856480001851452) (lf 1062946280693907620)) (node (lf 1062970472298815690) (lf 116555749425182) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 13429788193594314358860) (lf 9298086864632337252424) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 2885787659) (lf 3252619) (lf 1098992666072973324) (lf 2885787659)) (node (lf 93696104703966975552176150) (lf 954868683783176256) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 729111) (lf 116559507750996) (lf 729111) (lf 729111)) (node (lf 13724936103172250681444) (lf 14966833164) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1220741) (lf 1135014318682636312) (lf 7674638258362913259556) (lf 1220741)) (node (lf 173731159187514) (lf 864774695634190360) (lf 173731159187514) (lf 173731159187514)) (node (lf 6510321741) (lf 864791188308672558) (lf 6510321741) (lf 6510321741)) (node (lf 16846315707) (lf 1062965521945559082) (lf 16846315707) (lf 16846315707))) (node (node (lf 11342749829) (lf 107214598307894) (lf 1044931877553012784) (lf 11342749829)) (node (lf 15503777927) (lf 109962437656606) (lf 15503777927) (lf 15503777927)) (node (lf 7449944167) (lf 9298077847537477845046) (lf 7449944167) (lf 7449944167)) (node (lf 3195157) (lf 140751649931332) (lf 3195157) (lf 3195157)))) (node (node (node (lf 882795696851320965) (lf 3539279) (lf 81367887151116) (lf 882795696851320965)) (node (lf 62126769446959) (lf 11275468846) (lf 140753863868476) (lf 62126769446959)) (node (lf 8781650092566125297806) (lf 11544100960) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129856929871) (lf 1117004865827766348) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 25840603750411) (lf 3408255) (lf 8781397854696597929998) (lf 25840603750411)) (node (lf 1515577) (lf 1117004867438575692) (lf 1515577) (lf 1515577)) (node (lf 1826967) (lf 11543511086) (lf 1826967) (lf 1826967)) (node (lf 16980549845) (lf 1004400582968360974) (lf 16980549845) (lf 16980549845))) (node (node (lf 13745439023113) (lf 10939662366) (lf 8781587017975575740452) (lf 13745439023113)) (node (lf 141300197744825) (lf 9297978751853001097240) (lf 141300197744825) (lf 141300197744825)) (node (lf 193520556769360) (lf 105559559241774) (lf 193520556769360) (lf 193520556769360)) (node (lf 1153060609606975724) (lf 1099000916437008432) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1035927981128999074) (lf 105560632983587) (lf 8781587024572645507120) (lf 1035927981128999074)) (node (lf 128106595147913) (lf 11543642142) (lf 128106595147913) (lf 128106595147913)) (node (lf 1908841) (lf 864793389479493690) (lf 1908841) (lf 1908841)) (node (lf 3195173) (lf 882780298318807048) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11208417415) (lf 3473761) (lf 93462515236876) (lf 11208417415)) (node (lf 11289920813158002606098) (lf 112161729937484) (lf 8781695121958818873412) (lf 11289920813158002606098)) (node (lf 12396716473473078755400) (lf 864791195288076342) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 16040902862) (lf 136347495825504) (lf 16040902862) (lf 16040902862))) (node (node (lf 97316511015049) (lf 107215269789760) (lf 1062927584633257998) (lf 97316511015049)) (node (lf 12953526441) (lf 83565970964504) (lf 12953526441) (lf 12953526441)) (node (lf 14564368585) (lf 102266124894266) (lf 14564368585) (lf 14564368585)) (node (lf 66528440393833) (lf 1004400584444756004) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1269907) (lf 11543273518) (lf 1071961176059789350) (lf 1269907)) (node (lf 1613893) (lf 9150449835259330035736) (lf 1613893) (lf 1613893)) (node (lf 1925351) (lf 1117005965339246638) (lf 1925351) (lf 1925351)) (node (lf 3162371) (lf 950373882933149752) (lf 3162371) (lf 3162371))) (node (node (lf 101716168319113) (lf 954876383787122766) (lf 1153051258925187122) (lf 101716168319113)) (node (lf 5302231115) (lf 100063074762782) (lf 5302231115) (lf 5302231115)) (node (lf 1117020816129425608) (lf 1135009369001033786) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3457327) (lf 7674512142180183867400) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1204357) (lf 3178813) (lf 936823494652952584) (lf 1204357)) (node (lf 129205167022219) (lf 136352529055856) (lf 9002947957855609290808) (lf 129205167022219)) (node (lf 100344827885064449117683724) (lf 109957605818398) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16846250155) (lf 1135012667535917120) (lf 16846250155) (lf 16846250155))) (node (node (lf 110511187435657) (lf 3285391) (lf 129749620326412) (lf 110511187435657)) (node (lf 101167016476820) (lf 100065222721590) (lf 101167016476820) (lf 101167016476820)) (node (lf 102762974726248130400632900) (lf 927851485676027976) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7852679219) (lf 122606686879756) (lf 7852679219) (lf 7852679219))) (node (node (lf 46730922074131) (lf 900827138058944536) (lf 1153022669609173012) (lf 46730922074131)) (node (lf 105015911211163) (lf 819749700382408728) (lf 105015911211163) (lf 105015911211163)) (node (lf 1827019) (lf 954876382243618894) (lf 1827019) (lf 1827019)) (node (lf 9445854497302006923448) (lf 950373881725190182) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 417827) (lf 113262784528430) (lf 1153049059365027882) (lf 417827)) (node (lf 8412670172895966150788) (lf 9298113859841822457880) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6778560549) (lf 7600923349557583544374) (lf 6778560549) (lf 6778560549)) (node (lf 3326217) (lf 17180549180) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1409392645) (lf 3293509) (lf 1153035862943596552) (lf 1409392645)) (node (lf 26941189349415) (lf 9664053278) (lf 140750642249788) (lf 26941189349415)) (node (lf 61028331806735) (lf 138546787385374) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104127590605) (lf 9298113886230101524552) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 11476787339) (lf 3449251) (lf 140753326931980) (lf 11476787339)) (node (lf 101717107957927) (lf 1135012668878323776) (lf 101717107957927) (lf 101717107957927)) (node (lf 974871) (lf 136350717116512) (lf 974871) (lf 974871)) (node (lf 139104933028083) (lf 127557509644300) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 2080579607) (lf 13086605342) (lf 1153018272636338212) (lf 2080579607)) (node (lf 105565935583414) (lf 954846689523777560) (lf 105565935583414) (lf 105565935583414)) (node (lf 8389369933) (lf 954863182198259758) (lf 8389369933) (lf 8389369933)) (node (lf 68727329366077) (lf 950357389721616432) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 8412490009117514285188) (lf 900827140340645946) (lf 882809992380973104) (lf 8412490009117514285188)) (node (lf 57729796874311) (lf 11275075614) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449927719) (lf 954863184077553718) (lf 7449927719) (lf 7449927719)) (node (lf 3375385) (lf 1062977069569114216) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4764803079) (lf 3391829) (lf 882795691481792524) (lf 4764803079)) (node (lf 1369155863667154990) (lf 112161461502028) (lf 1044949475510779984) (lf 1369155863667154990)) (node (lf 44535523156041) (lf 100066832859182) (lf 44535523156041) (lf 44535523156041)) (node (lf 7584210991) (lf 9150539936938691559502) (lf 7584210991) (lf 7584210991))) (node (node (lf 43433863667727) (lf 3539327) (lf 6789194530728616263694) (lf 43433863667727)) (node (lf 66524816023577) (lf 116557897007188) (lf 66524816023577) (lf 66524816023577)) (node (lf 9076798002143725928598) (lf 837769597792239670) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 8121147447) (lf 122608298344462) (lf 8121147447) (lf 8121147447))) (node (node (lf 10330573028832560988180) (lf 138551552344094) (lf 8781713118765142343716) (lf 10330573028832560988180)) (node (lf 12953526449) (lf 7600896311467144855576) (lf 12953526449) (lf 12953526449)) (node (lf 827427) (lf 918844280247222318) (lf 827427) (lf 827427)) (node (lf 1153060609204256988) (lf 122607492366386) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 97318121824421) (lf 1116999922857476160) (lf 8781695110963702595632) (lf 97318121824421)) (node (lf 119310502109321) (lf 105557411610654) (lf 119310502109321) (lf 119310502109321)) (node (lf 13282196226605860044900) (lf 7822320309438543102010) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3326245) (lf 1071931485486940168) (lf 3326245) (lf 3326245)))) (node (node (node (lf 40133852209159) (lf 3162467) (lf 936845484885409804) (lf 40133852209159)) (node (lf 16308953267) (lf 11543904368) (lf 1153052359644790852) (lf 16308953267)) (node (lf 114912724066449) (lf 1116992774421282870) (lf 114912724066449) (lf 114912724066449)) (node (lf 62129856946225) (lf 122604673400840) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 114910844559503) (lf 9664462883) (lf 1071961174449176590) (lf 114910844559503)) (node (lf 16711622825) (lf 900803493189894168) (lf 16711622825) (lf 16711622825)) (node (lf 14564270233) (lf 918839888643194944) (lf 14564270233) (lf 14564270233)) (node (lf 13872496543863466033208) (lf 950373881590972452) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 12550627467) (lf 105564660326464) (lf 1153052357631524902) (lf 12550627467)) (node (lf 55531042086981) (lf 900803494800850968) (lf 55531042086981) (lf 55531042086981)) (node (lf 1990891) (lf 1117009263874179118) (lf 1990891) (lf 1990891)) (node (lf 3227907) (lf 1071979319209607224) (lf 3227907) (lf 3227907))) (node (node (lf 128105521225897) (lf 1135020368882270286) (lf 936849882932019256) (lf 128105521225897)) (node (lf 13758980235) (lf 918836583665713182) (lf 13758980235) (lf 13758980235)) (node (lf 1117020816129196200) (lf 7527172407557188288576) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3244337) (lf 8707601867903835865096) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1204359) (lf 3309885) (lf 882809989696618504) (lf 1204359)) (node (lf 8633913990596238000266) (lf 92369178460184) (lf 1153051259327840312) (lf 8633913990596238000266)) (node (lf 130306155323595) (lf 954875276826345502) (lf 130306155323595) (lf 130306155323595)) (node (lf 68727060930667) (lf 7600977402648716738632) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 7379382255801213173892) (lf 3482023) (lf 114361960628236) (lf 7379382255801213173892)) (node (lf 134152767963284) (lf 900822189719748666) (lf 134152767963284) (lf 134152767963284)) (node (lf 134704470204565) (lf 112161461108812) (lf 134704470204565) (lf 134704470204565)) (node (lf 9224480056519836713138) (lf 122607358050316) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1243039678253408260) (lf 83569326448664) (lf 8560226080294565445652) (lf 1243039678253408260)) (node (lf 1126004372998078634) (lf 918828892184739864) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 2056403) (lf 116559776055380) (lf 2056403) (lf 2056403)) (node (lf 8389615731) (lf 1004400584847409194) (lf 8389615731) (lf 8389615731))) (node (node (lf 1466531) (lf 13087146030) (lf 1153019372953288752) (lf 1466531)) (node (lf 4899528711) (lf 1116976278525575192) (lf 4899528711) (lf 4899528711)) (node (lf 15638241445) (lf 9150449851752004452406) (lf 15638241445) (lf 15638241445)) (node (lf 3260685) (lf 127558315655272) (lf 3260685) (lf 3260685)))) (node (node (node (lf 4630683653) (lf 3490121) (lf 1153051256106614792) (lf 4630683653)) (node (lf 61026184060967) (lf 109960827043870) (lf 140751447654460) (lf 61026184060967)) (node (lf 12322920481182758551566) (lf 11544100910) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1135037413930598604) (lf 1117002666804641864) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 909820593553129611) (lf 3219847) (lf 1153002877996924942) (lf 909820593553129611)) (node (lf 105015642841239) (lf 109960827240520) (lf 105015642841239) (lf 105015642841239)) (node (lf 1777863) (lf 1135043456814514296) (lf 1777863) (lf 1777863)) (node (lf 16980549875) (lf 134154579509260) (lf 16980549875) (lf 16980549875))) (node (node (lf 2080563207) (lf 105564055535646) (lf 1062939679261163556) (lf 2080563207)) (node (lf 12819316918) (lf 1134990677302951960) (lf 12819316918) (lf 12819316918)) (node (lf 16980353229) (lf 954865381221548078) (lf 16980353229) (lf 16980353229)) (node (lf 14020088513050675216444) (lf 116010288382000) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 10847144912193109418018) (lf 107214866743354) (lf 140750240481328) (lf 10847144912193109418018)) (node (lf 57730333745221) (lf 100067101294622) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577798375) (lf 1135007169977778230) (lf 16577798375) (lf 16577798375)) (node (lf 3522841) (lf 140753327874156) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4765048839) (lf 3424599) (lf 801731996492808204) (lf 4765048839)) (node (lf 106114751766673) (lf 11275468912) (lf 140753059168360) (lf 106114751766673)) (node (lf 62127843434569) (lf 112161460944942) (lf 62127843434569) (lf 62127843434569)) (node (lf 7449927759) (lf 1135020364117311566) (lf 7449927759) (lf 7449927759))) (node (node (lf 113809185431691) (lf 107212585435160) (lf 8781442890692871716878) (lf 113809185431691)) (node (lf 12953526455) (lf 9664594016) (lf 12953526455) (lf 12953526455)) (node (lf 8120901717) (lf 927841590339813430) (lf 8120901717) (lf 8120901717)) (node (lf 974903) (lf 140752454795278) (lf 974903) (lf 974903))) (node (node (lf 10268876937) (lf 102265857007674) (lf 7231916401692590342182) (lf 10268876937)) (node (lf 1153027620231119024) (lf 9150422813661565763608) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 942187) (lf 1117002666804314158) (lf 942187) (lf 942187)) (node (lf 25636552814) (lf 1071972721737187378) (lf 25636552814) (lf 25636552814))) (node (node (lf 101716705222823) (lf 109964249792584) (lf 1153052358302613552) (lf 101716705222823)) (node (lf 128107668906121) (lf 116553870065694) (lf 128107668906121) (lf 128107668906121)) (node (lf 13282196226605860028488) (lf 9298059835337991585850) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3309863) (lf 6493893499862860808200) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1188989884648439812) (lf 3342691) (lf 140749299908620) (lf 1188989884648439812)) (node (lf 133603213631667) (lf 102264245534766) (lf 9003056057440805912656) (lf 133603213631667)) (node (lf 114912656949392) (lf 954865386858905658) (lf 114912656949392) (lf 114912656949392)) (node (lf 62129722695761) (lf 950360685572194312) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14027202705) (lf 9664593987) (lf 1153029266276384782) (lf 14027202705)) (node (lf 9150449853405433495704) (lf 83569326407704) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 1007709) (lf 105564659908672) (lf 1007709) (lf 1007709)) (node (lf 141303956300009) (lf 1099000915631702052) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1288046537603203086) (lf 113261241024547) (lf 8560081977201117233194) (lf 1288046537603203086)) (node (lf 97926681115943859833552900) (lf 7822338305145354944536) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990819) (lf 138546787385390) (lf 1990819) (lf 1990819)) (node (lf 3293443) (lf 140751649833016) (lf 3293443) (lf 3293443))) (node (node (lf 8560118009301034123428) (lf 116559172206676) (lf 936853188446388280) (lf 8560118009301034123428)) (node (lf 1679437) (lf 1116994970222805022) (lf 1679437) (lf 1679437)) (node (lf 7315742795) (lf 918839883542921280) (lf 7315742795) (lf 7315742795)) (node (lf 3195187) (lf 7231889363602151653384) (lf 3195187) (lf 3195187)))))))
set_option maxRecDepth 524288 in
private def p36851 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16ac1ca4649a5f64bb480786f30b0e34547f788830eea1e6c3d78819114e1ad42488495204e0da402685ab0c920e5a3dac3110cdd192680b83ff1fa20cc401b900f05a2046c00680c286373ff40c98d151fde4bec976900f063607b481785870de616d43248491092a409c1b4804d0b560e541d885db1102221c3b8877d0fb220441f58059105e3f92324cffd063607b481785b525f64bb480786f30b0e1a8468a8fef1d1619248138369009a16ac3da85db07620e541c98539094a13c481582db101e1dd445386b50e6640dc1ae876ca0570d043b590368f6b064c44088830ee21dd43ec87af07d60004003811c8c9334547f7803f06de0d8c18d81ed205e16d497d92ed201e1bcc2c381930c921dc43ec81bf07d601647f2882f101e1dd441888a706fa1ed435a482fa01e0b6c1a092fe8f6b4bec39987b520621cdc80b47b58b4a1904304860f205519261b18587105e2204452837f0bae1ad41ff86250e664be218dcd151fde4bec976900f25ce409c1b18593007e125418d902f0de616d432486b50e661ed43ec8771105e22041bf85d707fe189497cc64520611ed60c983eb00b23f9407982628f031e043da4649914e1dd440782db0682098218dcd151fde4bec9739027092a164c986900d0d4206642cf81b7002a3f4481b8d0f06364c4c8008733015e19241ff92f89a1f3f448138e8b206210b42088d0f0a7a12a2989d2fb25ce409c68a8fef092a167c986900d033206dc7e89037002a164c0c9831b200202bc97c83ff0c8615bc2fd86090be240cc37682450d6a08344529311917a1f8a18dc60f0c82087c3a5831b02f94c360c98d151fde4bec976900f020e1a5c151826f0ffa1dc441788a5261a4b9c81383630b2600fc24a86b106fa4c3e37686f3076217e4817530da5f64bb480782a303261a5c68a8fef020e09bc3ff87750fb61ff43b8880d03da40bc37983eb05b601641a08fe525ff03cc1324d15a5f64bb480781990092345481885a5036e075c0f68289052a3ff48179017201a40d40c985b50546161c34b92ff0e661904304860f206640041228303037e09b4985c7db261322fc3ff5305832e001c028826f0542074a97fc697032e4bec97692ff201d34567e8804925f64bb48078289052a405c80690350e6e065c34b858d1a2a4b9c97fc1d703da3ff481782a30de61abc45287710fb21ff41f5800704dd345681a900d0c3a4bec976900f0332409c216841125fe06dc0eb81ed1ffa40bc15186f319ba345437382cb09861c5297fd2fb03623122219c1d1003a0872216c4330a2210b297ed2bb02f94bee97d90270b5608a481890171fa2088c80081b3015e180497e8fef25fe403414590350b1a40d439b8fef006e02bc3008e8b260a18b4064930791261e8643387a0a60b0da41ff8393072e4c0e27793018a7a129297fc03706d202bc0ca8303020e083c3f187710f321eb4064811d07fe12441cb52fd8c0206541478289052a403c80690350606163439b8697041e1f8c3f387710ef2205c452880106561abc169826ca5f73f441119001015e08a48188601032a405c2c7841100764be48068303041e4ba697487e2a5f300ec1b1828905163fbc81a849501920dfc97bc79d25eb22bc41952e98ee24ba2976c1e903324b9c81392ed002a00b40248fef05060a448069035202e065c0838697092a04743d687710ffa09c4180830304324002977c0af01914bb60f492e7204e06640db828f05060a442b385830b4a3fbc8069035202e40c40838495032e1a5c39b86b3114a1dc43fe827106020c0c10d9000a5cf066402685ab036d2f1e0578fd092fb33244be8245049240047f28bc7016e08625e3c61520661864746821719922f1c97692e7200a4bbc036866308963432979c88f25e322bc3e852ef81e6038a976c6150c3233245e382170ade25f403581d5204201ac15c8333202e403c67b80e3068603cc8024bc79d1a3f942278d0d01ae2f1a975c619017a087a974c799019121e63bc88790ac54b9e7fe897d049a3324967823d047e3f9481980b725cb185410e46458c8a159c32452e3832a016412181c081d323343e040e781ce0074074503985a60b5c5855029a51a1bcc9104fd3a05240e42088fd2a5c301542da81c0a5bf06cc097829ea5bb05c496dc0bd0a514b6605b860f04414b5e2e392d58c1219c2969c34b116a22dc41352d18606330a967cffd200a08dc800502ba59e091481983bb20554b3e80083bb1ffd17e62fc85650bed4ac62a292b0879b0f541e684d6a59b18543354ead9d5a3abc26b52cb86220a042bb8220a59315dc10d52c7a57e199a962c32525871cc4397858087d716d40e143e587d612fc1f252c186d2127c2d38396a57f184c3088528a57b13dc0b252bb82de05c401552b990d6177e46288568bbb177c2a885dca56f2314435484d87f6114a3c4c78910994ad625b875aa56715141d283f308e21132958c3a508a14abe39687548cdf1854110466d8cde15bc33652ad8f8223343db52ab82da1c9c0c192a98eb621463e4887311a9185e10c821d02e6185c30c8528863f20c445f8850863b0c7c293831c8ccb16bc3018664a54f166c2f752a58c6218dc2c052a38c6618e42c052a189da0b5437b529f8cf219d4920529d89b614b42a5529b8282060294cd033206219dc802529789ce151a94ac191034d) (ReplayFast.packedGroup 6 0x9b481b82a10546343c7fe431b9fa202bc01b80c0854b3a2c12b9035063601247f7804d204e125415287330c5e012402681b3189a191429c84a88637405c81b862f038a40141a1831b044e4c94810835518b5343e2e181d30be201bc038870b0dfe135a448c7e30ee222523cfc491092a1e361cb9026854b18bc2d28fd1038a401480b834304ae40d4152878d0636089c1449001264a3fbc0ca80af006e0cc440b881b103a1dc43bc877d0fc622a43cf820d0192157c1ff86b309221254813883386d20e5a3c6c1c5200a405c1a18257206a00b40268049204e3fbc1b184950662206c3bc883311520df498786b4854b0b3c12b900d054a0c6c024829a854b065c31781c5200a405c1a1822720024c94152462fa66a01341b481c5200a405c1a18257206a40c439b8d0f036a163431783ff072e1a5424884ef11220a2480686970f1a1aca448ce8b260118be0e29005202e0d0c12b903520621cdc68781b50b1a0cc440d881d0ef21df445488910c5a18bc2af9332a67316f433453378b7a17ca99ad0271fa240c420881c5200a405c1a1842d204240dc1aa8c88a6671abc34092990dda40bc996c5bd0be14ca641a9321912e22aa687c257206a4b9c18d902700923fbc24a8d0e854b0c0c97c82a506551e36454877910360cc218dc1c5200a06640db859f0b4a40bc818868118a1095e80b831b0b520714994822726421e3412b81c5200a0a4480783430652206498dc7750fea094a12bc3010f1a07142d4831b2652089c99090050332095c05b866f044240cc2b793311ffa064c2db82910516403c8068343265a4c6a998c06b03a1095e7e881c5200a3f94055829505223fbc80780370686030412b932f8f3622fc3fa478d8636071480281990f1a0c049988ffd265e074400e806b0cde3f941209032a66307148028199047e08f48198fe5016e19ba997c1c5200a06642b785c7044240cc05b82411fc94cb615082a31ffa4cae0e681cf003a15bc110478d86364ca47e881c50b52089c990900503320a54148828b1fde403c80680370686065c0838329102e206440d87710eea1de43fe88830f621e34138811b05420a8c2aa855b05aa3ff42eb81cf0b8640ba994c31b0b5207148028199036e0a54148828b002a3fbc807900d0686065c9938329102e1dc45e387fd1ffa0a8c3c6532783320c0410c431ba64a40040ca81c5200a405c18d92f90fc60a443b8900f102e0d0c194431ba0020c0c18d5325a002071480292cf04724c940358fe4a64b40040e2900503324b3c11d81d10b8e40ca44ac79901811e0e3c18894a6374c6c1295323917a1f62990d031200a1a0494c902f206e4c7e2de87010be14c761ff80c8a6371fdc0df87dd8ef21f7243fc5630f0621fa98cc63f262f182c3068528a62b18243345313a59e4c3615e9020a5ff1f6445e87f2a5f7160401581cb0b0200ac375814b05994be67e892ed815e0822815c609206125f63ed880f917e1f920e2d2fb033207140eb84332002408440781b70026073415e900d12fa3456181901692fb4bec0e284332002075c8108199101e06dc00981d10b8e40cc30181cd057a40347e880af054240ac68a8fef0f1a20043bc87e7041d203e68a8fef0b5240d497d81c503ae4b9c2cf83e5101e4bb4807902f0de6160c2b28433200240ac813803f06c606640e781d100a201ac7f280b320420af480681070d2e0044358897d0edd10ce0eb8199178e06dc2b28567086540ae0eb92fb033206540cb9001201a2f1c0db85650ace073c139821a978f004c00a81d10ade08724bec8bd1149221e40b8328905f183c10e478d820e09aa0e2c1c5204119263be88028ac305cc19043eb9fa202bc1948209054b4c4440b41c5854a40d40e2901720620fac80086011ffa064c68a8fef25f64bb4807828b201a041c151830304d620043bc87e7178e083a1f5c2a5206a07142d48ffd032634547f792fb25da403c0cc8649036e07b4145902f201a041c151878d015202dc7f28fd100b200dc1f587db0eea1dcc3ff80110ac209ba3c6cfef201a041c2da81931d163a3410e82190af2186430a8301062e40cc13587ff0eea1f6c0df83eb049201447f2802b0226134c22580ea8c9340c40cc8015009a08747e89027085a1854208897d206510363fe88bd101907167fe82a5206a40dc2d4819325f64bb480783530e9219042fd86090c1e40cc80085b7048a4bfc7f280b300b208343f287750fb60714151831b85164032152cffd25f60c6c81082a5205e07b481b835304c10a9e9888798854b4bec8109017032616d415287330e6e40c481b85a506a619042fd86090c1e40cc800824525fe3f9405992e30fb61dd43f2820c854b4bec976900f0b6a1bcc2c38d151fde19242ed83b1101e1ad4452877125f64bb480786f30b0e34547f785b50c92176c1d8880f0d6a22ac3be8835054e0a94350882f0d2a1034813469586d201342d58392881b34547f783b1101e4bec976900f0de6161c3508e891d160d8c1b7803f077e0ecc1bf84b910ba217c3c6878710d223444438695206210342a38d1e8d2b21dc2da85870326169432185fb0ac61a543ad48878952129c295853b09e21524739482f9a2a3fbc1ff882f204e0d8c01f837e905f408468a8e8b06d201342d583950a721294278903706a61daa407c491092a409c3d7c369009a)) (q (ReplayFast.packedGroup 6 0x40bc819858b0f0e002c7fa81910476180c10587e7115e1f440d247198602002c7fa806b1fca22143e688bd0fc61de4800823901661c62744c2b5056e067c81585711d12073a815c19f056e0a0400f81cd1d130bbc3ba4d15833e15bc2bb81d5003e0a02668d31b0f9d1ed60cf801d004607542b88280856b40140cf8ffd056a08f4967823f1fca40cc81080b70f690ad615a88bd0f9a22160058ff50f0a0a1c81a47ff80163fd401c8fd08f0b06442ca81a4856b0ad43c29021261e40da314c5fd0c511e6e05580c08f0b002c7fa81911ffa0c043c287878ef2400215ac2b520411e163f187d9041608242ac800503811de618890208eeb0cdc81047718fa222bc40d83288e330644104471184424002295c4ef09ad095e01c81c58322162c0d4405d80964b02005c257035601740059001038a180c81985c70bf619a20e2c25700ba077481781c50b5e40cc80b877520421de415e83010a561dc2129c71109821c620e2d01704ae01740ee902f03b2403c0e2900506861dd414590350b0e1bcc81082bd0a561dc41808779206619ec12985d70fee1df645788848ef3017415e81990b8e075400f92d1050114ae02e800b2002071480281990a551dd60e2900504ae01740ec900f0686002c800900d06061dc43ba90208ee3095c0d881c5200a01740ec900f06860774817800b2002065410587e30ee21fcc40b8253065619ec3408733206640c430486408eeb095c0d881af00ba002c80081c5200a066411d823920663f942e3806b03aa1dd4678805d001640040e29005047640cc2e3825703ba40bc340902b0cd11dd6199897b258a1d3e0bb8175005514ae11d823920660fae7f285c704fb01ac0ea405d80ba0a0c806933b04fa1f9c3bc880100ba002c0e292cf25920c043be427d801607149678d1480bb002c0e292cf1ffa40040ca900f00ba09f480682a3037e1f6c3ba87e50ffe405c18189890abe082a13ec1c5201e4014668805d001607149678ffd2002405c145903504fa40c4300873726820c1a13ec257038a080c13e83098b7a4c5213ec05d038a403c00592cf1ffa400480290330c0609f43a78307832a1f643f181c1000a083213ec1c519a24012088c8bf0f35017612b81ab202e07147fe85b90ab2002c9679001032a0174105820d01664aac5de405d838a4014807834302223ff42db85b90b76002c9679001032a3a243f187e50ee21dd440687db05b60b640de84ed00ba12e442f878711a20fac184875c8223066412b81c50406167c7fe85b7206616e42d68559201e002c9679001032a40147458e8d054640341459017206a0d0c1f58309060e4cfc014827d0222160430492bf206214ac39b8785041a1f8c9a0c771102e0cc23c2c00b20023a2405a850b10c61e14467875ea67f002c0e292cf201e095c1018ffd0b6e40cc0cc82a3201a405c1f5830105420a042bb933887d707148028343001640040ca83eaa5f340c439b862c9a2b002c80081951a2a4be299ec7e70fba4b8a968c5770cd11dbe3b78010a593002c8008283202e4b448064cc186820cea005c1c5200a002c8078cc119a30d0c80b4cc1a67607148028199204233047fe8cd1003a02dc0808fe514ca29ac12090330c2a171c10d833303a933468108cc11ffa4cec0e2900503324cfc10c821d0c2a40cc67f8cd10666090499e8fe49983408499d800b201e066466082a3201a0c4410c90210016403c66082a3201a0c44150933b0332008c964828099834cec0e29005198202dc0808fe5047a2992660d0212676071480281990432087430a9033047e33141998cc0a67f095c0ee902f2676071480281990d0220bc818533d80d608742b781d4a67706ac12b498983260a8c13647738fb21d3e45e87f304a1002e3a7861500151d3e12b81d91ffa064c0f8902f038a4014819867b03560a441419017206a40342c386970016183c818873713121d3a005c00b04ae06ac1808199043518be3b980108017002c31748038b4a1902005c00b0ef91ff6457881a8efb095c0ec8ffd03260a4414790351fde1a5c08382708017095c0ec8ffd038a40140cc800b047a08fc7f29033016e18540d5821c8017002c14890348017095c0ec8ffd0ffe1dd43ed819303e240bc2da81c100b23f9405b800b10061df443d87fd0ee2205c0cc85870d2e158c2fd821d044e405c81893358e6e0cba993c5af0cf6175a992c8a7117e220a2abc3630b2612541bf42a588521084294425784ae40d4152900f264a155c0248fef04ae40d40269027092a405c0168015054a403c0d98283201a065c083811d0f5a1dc43fe827106064c9c8005333917a1ff23dfc15b0f171e2c3df45578aae40da992c6970c5f0a0c80645578aae18ba987c34f066d343e291842e8f031acc08e87811159155e2ab8fef054a403c80b8257206a06642d281b7044e0a0c8009325201a06541818697020e09c497c879f900222bc3f3475787fe1e7a3a7c5fd0b5e18a42b1888d117a21da317c55720623fbc152900f0506403481082a5201e0d3c3178301067518be0838257206a1a5c0cb90170e6e09c43fe8771102e0cba2abc2a5051e403a18dc74f0a261d5a152d01704ae40d40cc8e8b1d1a3f4431785a5054a154c2aa85570b0e164c817902725ce089c8009325015e08343f187e70ee21de43cc880106363fbc144900d0606) (q (ReplayFast.packedGroup 6 0xc4c3e688bd0fc60fac819823b0c06082a1f5c00f201e002c80b8103200a40041a183130fa222bc40d832b0e661f3445e87e307d608ac44143eb8206002c7fa9001033e0644107820b01664b3c98983ea910717ec30090310347220c320410380163fd47e880392042040c0c88e8d06020c4480081a3015e1f343e888bd115e1f8c3ce820f0bf61804301903120664c7444186429d1b0c4c3e688bd0fb23fbc8008e8d206d3fbe8108103033e002c7fa81910432086c01180b70aee185414092ab1fca40cc1508ffd049201640de4e8da0420d4c18987cd117a1f8c0058ff50206064413280f31fca0c541838ffd20660af468a869c915702ec29447fd8ffa1f4240ec4f509ad1ffe307821a8fcb16642e181e30be10e5e3048232860f180c12380b30419040e0cf83071ffa0e5c035810320021f9412e87ff261a07523ffc06b0fca0c4c3e688bd0fc615c40e485c72066180c3ff802301c51ffe0cf800b1fea06441408301041e02a407147e5833e4c340e6462d8b86078c9984397860e3ff41cb810320023f94316824720661a762e386688c5b040c80080b3060e3ff40058ff50322408415e83130f9a22f43f1820d0412180c18090330b8e1a7412d83348627002c7fa819106250c1e081900100163fd481083071fca0c5602c824303220c540e085510ab206943ba8756862b06443ec87db117a22fc3e687e5034a154c3ab43138ffe068a183c00b06a220740819001060e40cc7468e8b206e19b419d8449062a0c4c29482330e961da2183c00b1fea064430182450b6e0c1c0df88bd0fb61f3445f87e5041a000c316481d86a20a8419e478d80d2135a3bcc89710390e5e1cb8fd08eaf02cc121820c860f09142db83068d3b067c15e81ce872f17ec081900100163fd40c88039015e0e5c8188609206618b43e688bd0fc6083c1068301048a40847fe8691857a3452316c00b1fea12760c881a2872f002c081861d04650afe37381a989ea17b438a4103801e067c0058ff50322089480b90311fa2164401c81a90fa21f4c4578897111e1ecc3bc869d1fde0e5c15f82810046005c0148103053e0884337811d0ace17ec8198491093a18b431587330ce61b4481b8701205d12761ff84110f190e5e0058ff50322164401c81a90fa6225c45587d1115e1e740cf85690aee15f4348869b044240d400a80a90e6e1acc3ab80c8857f3f440058ff50322089481885910072003c0d487d1115e1e740cf8e8b1d1a40ac00a802701520854064829f07fe104481385a7072e0e4c2c0849d0dd60e9c26b82bf204140ae7e8800b1fea064411290310b2200e40d487cd117a1f643e888af0f3a067c337903320420a840058ff50072064415e8ffd0b6e070c3c3c00501811a760058ff50322089481885911fa200e480b81a90f9a22f43ec87790fa6225c45587d1115e223c0cf810f051a40d439b902b20424aac7fe869d054209dc3c382210cde15e4819802b0b6e01440e1478780163fd40c88225206216447e8803903521f44457888f0f9a22f43ec819f004e08543c385ad0ab216d42c0862d205e10442ce90268d3b043c0cf8e8b1d1a0a0496586910d3a02f405d86af0a521bb481b854306a61db2955c19f057a0a049658571003a0752815c00b1fea164400a804b204e104431685fb04413a2605b821c8bef150c3a8437f83ee099a15ac36308220dfa007c00b1fea17dc15a903100163fd414390350b2a003c180819103521f44457881b266a405a3bad3110f990ad615a819f00163fd40c88285050e3fbc81a803d0b2a06a43e888af0f3a3f447448774906f219c41b4e89815202bc8008225105d220e2b286688eeb002c7fa8039018118a699187cc8bef00f41428fee801f1dd47e8800f0c5217dc7fe47118b7e1602314c19f056e0a0400f81cc8bef3f4400782851fde1dd40058ff503220a1c81a8595007a06a43e888af0f3a1f3445e87d9033e3a3431487110f0e16b42da85b7205e40cc966822107f6008c05b844d05020e9417285f68f0f067c0058ff50322088401180b705023f94150805903851c467e89001015e0302314cfd1050a3fbc80b877500163fd40c88287206a165401e81a90fa6225c3d987d1115e1e7444787cd117a1f6431483ff018215e42b3800b1fea00f40cf8191000a0034057811d2002124424a8615204e40cc1cb85b7002e070c15082808c5317ec0058ff50b2a032405790010c1e4be2007c2851fde405c3ba800b1fea064414390350b2a00f40d487d3112e1ecc3e888af0f3a1f3c45f88830f9a22f443b82b5033e07dc0ef82e1205e3ff414085b5002e00a4081811d0922125481386290ace17ec1cb839507fe0ec406485db001e1a942b14629892a409c248800b1fea06442ca803d03521f44457879d0e2203241ff83970aca168c81887370c511dd63c382ef04ee1dd2388c0a9015e1c42314c00b1fea064401e81a90fa222bc44786290cd240ca314c6730c511e1e15a82851fde405c14390350f0e1bb413b800b1fea06442ca803d03521f4445787d3112e40dc1ac82ff029a1ecc3ce8fd10236221600680c08f0f1a442bb856900163fd40c88595007a06a43e9889711561f44457879d0d5e1ccc39b90310c7e19041ff82251fa24bbc800471986c612541be42b5a00a0ad47448301056e067c0058ff50e3207340ea81e50b8e) (ReplayFast.packedGroup 6 0x9a415652c9919a1f044658c47988e4a6a62ad3590695313645888b5119a22dc3e0886d18974e7c94d4c4989124c02623c5092695310e2448c41825213cc252495b916e21b42a549598f820c9c9a2482b905a20aa438c8d31097227c42548578d9e14ec3a847c98eb6151e9a9854a89b3175437c4261989e13641308c510ec2315438e88570a624ddc43488cd11964d8461f44a189c611a42a3426189b21da413084f1189a4a7443588c5108621a446688cb0f8214b427a8c4709f22c1c25f84bd10ae150c6288469174a063c09b93350302061462185070a120334396875d0eaa192c32a861d189611442398c4906e2104a130c4d90ed24a6458384e7188a2e9462884a118861f242a28c3f04c219b432b824f1e95128662885430e4e05b4250935d091214b462647c9a736215c3e48c410dce1c549648c470bc231442a19299160e139c622895912b605cc3968755187e093c438939708c2312462583f3254a4d062468528a593314494c8b0709ce3114234934110e13fbe2e185f290e331442a1939b10ae1f2462086e70e2a2e942e7854f10e221cc450868f0c3a1d5428f872d0942310a3e4c7c91749128642b872702da3fbc9ae88cd0a5a14bc4348c4d1892153c25084690702311a26cca4d189e215c9cd82530b9e4f0462193a718aa1c749d2853118824ddc373886910da1c4c46688b7097a12fc26c84f909e213d43e088cb107a2c1c6268c47174a063c09b875b0eba0614259864b019a314432a846918960f14228837125914f069cd88570e4e2e943e4816d18823fbc37388cd0e2621a4278929d18994efe09781b6a77b1b9c38953bb8e3a4d2a9dcc4b502a94eae38e93ab25354ede29d84a4a6d7208c41488cd10e61f04438936b03014ed69af93488f9720b43e553b3855a202645b8808a763055c9d7c86d0f7722dc3dd539d8dca1b8c2c0539b974a4e6c62787c990ae4e749a588cb11aa233443988690f924ddc280929aa75b1c9c9c193ab90a24d2a9d4c12500554e9e2a193a2a74b215c38e853126964d4c9bb502ba05606029d1c72d0ea14e864118829119a21cc3e0887103024e7e280854aa73b215c28484ff25362f1c9bb5347a68e4d2a7fecffd119522a645788a8a7370b94620539982da15249afd35f10d14e5e2338c50978f2f1c3e0539589ce05b49c9d2ad03014e46223866aa6af1f249ab8348a71f122429c84a4a71b05cc9c5c54102f94e2624484a4a70f0e042505377a53a152c62684d909ce122429e9376a70b150423983f308554e0e0a09334a70314c4411886911820d242a686830e814dfe2cc8640a6fb0fb4218537b891212829bcc87310e14dde5839375825212929b9c2e50e254ab69568156814f04dc99a40a5814a004c053537185a20d2a9b7c5bd26db16642f9536b895e152a9b4c6bb0d8e16029b3c24f069529360c68a4ca6cb09cc18e53638e420c9c39f531b84e60c8242bc85726354d8632b875c978f2334434485790ae310c35086c9189a14d45e38c45189e136c0c5854b174a2c1c434816d26bf04dc46687c103014d762a5886926b723347f7c7c111964b3a5e3c535064e3fbc98688c3096e23143e193351749215e3648c4d26b6215c58384f90d8a1b1c62a8959024e313c9aa8c41028e09cc0b28297008a06da42bd31b10ae31145d286c9189a4d6c350853526ba0b4462086e70d8e2f1c9898c4e978f09cc09b8959022a0a5c0db8173002a05f428685110a260c94627929d187e08745e388690c2a0b2c46684d30f82061406680d708a6312a9aec6c9189a215c6228ba50e3a04dc627929d187e21a443888cd10e61f044658829030a1d74120834a8f73138424187b8a6b71b2462686c505ca31546209355189d4d66438935790e620a242bc2f30d923134627852d09b6120c35089590d8a1b1c62a9355253a310443583330dce09cc462831d058e215c5e3849b036e045414b52f9a5f2215a9aac71d253a4d2c9a9c86926a32334465534f84e60b94164534d90d24a729a5c6df0eb54d26273854aa68f232c9a2c8cd10460d1a9a1c86b0a954d061278c3ea67f0e941f4533b918a230a99ac16d03014c6e3628c54a627120c26d849b261f4ae494e530d8e3a3fbc3ad88c325f3231446747b98936055c42b88c50f714b3e95a8180a5971cfc2a592b7a56e230a964c47318914b0613982c8a533062452646c18d6e1b042c0503590e61f22817c87110e622e2815c347201f1f047fec8cd10453fbe38e873e9d1b1b24668c4f10e25069e02081a6998314e41c084a291070b5c276815a8fb301fc3dec7d9117a1e3a2e4c5cb0b92135a1f5c6150cd10cde45c831590e61ef20dfc5990be1040e2ce83cd0be9003e8108103200a003c0df92cf07d60c4c66087d0837f0c547f2800f1ffa0fac18987cd117a1f640058ff5020640140cf8191016e40843379033047e16dc44181bf06820a8419b4315801e3ff418987cd117a1f640058ff5020640140c8823d062a016480081c10b6e16d4819902f0fc7185499c400f87d60c4c3e688bd0fc6040c007819f00163fd40c89021057a34543da8cd104423f9480083072066171c0e7933904093346035827d040a0732441c3eb020640140cf80b725b219bc94c8cd106250fae1f5902084fb170c13e47d18f9e22fc3fa825087d70c040058ff5020640140c883112002)))) (q (q (ReplayFast.packedGroup 6 0xbdc87392ab210d4e66423826108ea13d42f683e719fe33e41cc83ef270f195421d532b84c20bdc98982050bda16741c75313836206bc4195071963614b494b886f113a21ac2ef8869108e03a4273813707fe150423b847319ea33e467f807700f20e6c21e80d701a241c424c836f078219549be530582d24fc2838c261163625e44ba8151022e1dbc17b87990fe6030c128907082ff05fc2528313963633f42738bc3026e09844bc897519f614b494b940710da0b3c41e87bb02aa045408b8119062633dc46680ed011e02641c88cf506e20f1c85190fb25db0e7c955c79b01561ddc3ce48cd801e002c14b431392ee25ec1ff854106262316043808f25f90c4e1898fd111871f543d080ca82ff33f45e184a502fd22f6373871482ff2c6c273826119f614b494b886910d603a442385df117a33d40bf8cf706e2126424b811502a21a8417b9209117f1a5414f417f963622f467a807900ee04dc1ff817f09320dbc1da938519f24e1c21e417f963604dc130897912ea054408b82f72112032c3ce877702d602ac0bf48bd80ea2c6c09b826112f225d41d884f50bda50241f483e519f20e641b7843d0932034406a88b78062045c03f862f0f2122d622a83cb107a21b42a48cfc915f192c22848a78086011c251406780ce135a451c1490055227e0cd93048c2f067430b489982da230a44bc16d27b1222e273939890fb14b498941a78b2e069a43dc311255521de0ce932a8fff06743ff475783261d5a15ac58f056921ce0ca92ec837b064c0de426f832e09ba136c19704d909c60cb827084d7065c13541c183260702106c195041908260ca8208841f0654107420b832a082a1bdc36306f50df61b1837c834b06440d2449b8906126a24bc483092d20fe439883e8eef22bc3bb47b1915e1ec23c9c8af0f2518be45f862e90cf22fc4534831917e20c240cc8bf10311f3e45f87ce908b227c4224699916e1a6225cc8b70971219645b88b48ef723143bd4843918a210a41dc8cd1075204e46688129043208444c48639042222a41cc8211071214e43388528f57219c3d5479590ce1e52408c89710211ece44b87b290c322f443043a3917a0e8a3b7c8bd0edd1e9645e87a48d33228c34c456390f6158a430c8770ac5217e43e85628a172194285483b90c2142a3bdc8630a1512e642f84b8874720ec1d140118ef600423bbc7770021505e36a872702da4aa2a0ac5b50387064c0e1529989de14e494c52a18dae4a829eec4f927b9155e01f855684fb066c13e4307832a0c1a744c19d1d110afe17582bea663066c99852d9833a4b62a09c5c7259921362a2884c8cdf0674337438f86d20e3a1cac36907291a7e246869e8227123c08941b7833206da0e9c19b03a507560cd81d48433067410c41d1833607420e7c19b039d07360cd81cc8953122425444a38912128a253c489094d0ff61b683fc87230da41c8439386d20e4a226c545089908860ce82208437067410d421f833a087a10ec19d0439113e2a2844e8897151422544518a8a1142229c54508a53fd60058ff4a01b003c8064281833e0a02316c19b0c594bae0ce92ea8867088c21944a589e214f42448133094950461d384d6a81f0dc41e3540d99fe340c81b847719ee1914312903ea817119c3129284a8030454a008156887b05fc283843ca8130e9423a83e8894b1b24252540789ce056c9d79296a80b139c3df929ca8070fcc21747bf8f7e21d29cac13727294d169a286f6a80304dc5e153ff8b361b449fec5710be14fee29e86a1026612929fcc13b05614f1e29e848902664f1a9fbc3cf09ad216e42d88c6a7eb192c34353f38b3e17ca461c13711854fc609b8180a7df1b1438953ed9ffa0d2a9f5c11527114fa641183488e571cac3948580a7cf14549f2c5270ea920f645b883ca7c71be445888cb919a232c3ad4801915e20029b9c6e70d8a4dca9f0c72726954d769ae93df895e12b495453dd8dce0bb438b53db8d8a0be4129537d8d0e10ec30e937ca7b31394393935ca7af1b5c37c482d89e620b224cc4830931256e4ad88b4a7ab147426b47c18f82233445886f8a01f13c480753d383320a629e8c46708d2118467b8cf5256633e29dfc299277e0a6a9e6c80905611dfe00888670efd20b6367882ca5cb067497253b7826e055a9d4c483022a126a9c3c0d71989216e439885a908f233442353758e5a1b143a8482f833a20ba807c489201d4a66244938699831224660489d913e227226ac4c309aa1c4a807c6c3276d20b6244853b26e91fc641687f08fdf227c3f74c53840e0c92461c7210daa4aa2163c2c71185314609b8347201e4cd2412d33b1049313e27693cc949b4ddc37b4261949a0982622c1352751310626984d1059130fe1f98528974b1cb498d4b07891214f4620426184c2313a3e4c5310e3a1f22130cc3f174a09846298c4509ca4a6458382d7026e4e841a5824f18a14f3e284875aa79b055c19b86f6858f231445942c5858a135416352a9a55206029e5c5130a2a0c829e4c4830d52126a9e3c6cf09494f161938346a7870604807834aa783111c07353a59ffa0d229cdc27305c60a6a9cbc6f50eb219cc39d53778bbe22ca986c6d526194b2e272853125954c0e2449302902b231440a535989060dc424b4807919a201a9a2d35111612176466885d097125664ac9382a603) (ReplayFast.packedGroup 6 0x19aaa19ca4d0935216e42d873aa77321c43ac43cb87960f2424a93b8a863141439d542f8ef20042a16c543285704cc0be54298a4610c2a13c1c90dd61732a12c1730e5a501a04fc061013d4fee38e86d527f5508e468813b0971507642587c6a81b1cac29454078ea61d4429485a10c1a190a9d4c6a12751500625b86f6a7f719543ac53eb87ea16029ecc6e904ee1a7a9ebc5050eb14f4636a875884eb15c43684149829209d29e3c0b725c90cde8fb8337254133fe67f934a82ff05fc53553998e4e4dde36a875aa6870dbc21652bf8d424faa224d2bf08920ff2995c2d527ad4ae61d2844ca52f13bc9e3521787ee10aa8fbc13b05aa056a892c6d50f91448e02383909147052c4514cff91aa33f681a818499f7059c67cc11502f933de41985a30b4e1d5267ac0e910d2152a662c71d0e7525ee350875492ef4ae424b417f99fa05fc67f93d108c233e4662846719ee0fcc2348cf501be03842a2897712f615049c28385070200ac95d8cfb091e4a7429488690e364d449b0511f813213d42f69408a2331264889c5df268521662a092fc908b0dc424c8413108a216285fc1b90401414e24c85df10d615223c4c78911413b9609986d09a071b54680c71d0eb533ae273854e978713d42f68b1ba52e0f9a13ac275022525e62d3839292eb4ddc24b48cd87e6112a462c659088122fe2a492b9093522d62e381d48c4322fc25443b98efe217a007c00f00160a62189c3b910b905fe58d817f1a0213b45e18cfd026e0c4c07a80fb01fe188467d853d27b221b4437883d0f7622744628155022a33fc45a86cf278e12a4277836f19ea17541e548b599fa340c2988d0119fe1db4a068fed20163f6467a80ab006e03042ea879d0f4222d497a87f9056a09441208686918b2c6c0bf8d0119fa0c4c9ec886901d2188467d853d01ea2f0c09b88c5059e054409988cd0d9e4f1c25484ef02fa0a7c2938695084a1d52466c97912ea1db485f905300a600bc0558ceb0181231658d817f1a0233f43108cfb118a233266cc865280e507c1b786a10951231629e84ed02664f6436793c7118a21b2466cb1b02fe34042768bc3026e33f468185310a9621b43dd8157006221a40748621062603d4130897912ea233466c82e10eda43a4847879b00a602ac675c79d0eee05a40c048cd89da14c42a5886d0f7633eca0088650a7a122495086a127f6231625484ef06de33d4a038cfe8c9f1dbc3d64621862603fc07d8b1b178604dc67e817f1a0213b4296854910d221ac43680e9108e177c3dd862102aa045408b8119273233dc4668cfd0a5a340468186a9092e0dc467a876d2819188658d817f1a0213b467e852d0a9221bc44e886b0bbe21a42418313178604dc4bc8975118a054424c849b006a1bc435286ab0de6217402b83b519ea01fc23a84770f1e33fc67c8cf707422184310864f0d0d231658d817f1a0213b467e852d0a9221b43dd8865178604dc0ab8115118a23362a1817d02e6222c67548c5963634042768d030d521b5437b439d8d524a82189c26112ee25ec189853d23ee0e7409988c511990e768fb831316362f0c09b8cfd02fe34042768261242e054416a813327b221a41ce86cf0ece44921cec1331dca14f4680912327121bc437984ef10ba447c8928cf500ae0e743b6873322320a7c19881dd1036444c3ee81c2a42f47dc1898b1b19fa05fc68084ed02664f6490b86cf0ece486290bc86d107a14f49c49217095213bc1b78cf5265612cc37783c4a3ef2c6c5e1813719fa05fc68084ed059e50748fb8156a83b2c6c68084ed0f765072a10d02f0a9d507e2ea86faa83b21b42a7541b81d221a42a754198e5a0c82a03c83d10ca17541e284b30df147de189811523ee33d41678b1b19fa05fc68084ed04c20b8466c86d726564f66276854ea65721b443286f90baa33fa8fbc53d19fa2c6c0bf8d0109da13bc660938919ee1a84297854910da21948fb52ed87de10ea8fbc26116360b849508cd886272c6c5e1813719fa05fc68084ed04c233ec18984830a5a01d42a4886910d621b42ef88650f764bb48fb84990936055c1b780350d521bc416a885d19b20e6402b83b500fe33d43c883e507c61f3c40c84c109861274198913d22324c4e14481dd059547de03a8cfb0a5a2c6c276826102a200c48fb86a1092e0dbc9898cf507821bea989c3e50b9e1bea8fbc11519f6485c3548495241247dc14f83312626207c1ff87a101964222976cb1b02fe34042768cfd19f614b42a4886d0f76219443480e909060c4c5e1813704c20b3c0ab82e119b21b5c42e805725da0ee437c52ed963625e44ba88b702d64a6a94bc4d10e2941c6278825326f64e242f48fd380960e4a328c6570ebd10f61c085ed07c905fe1308b1b12f225d45e18cfd026e139c0bf80f501f603fc2528cfb20e214b494b940710d221ac43682cf01d2211c2ef883d0f76055408b8119273233dc995843d19ea0dc47e78fe325da0f1a21eccf70dda25e44ba83b108ea13d42f683e719fe33e4268839907de1c5421e843b0d421b1406a80d10ca2125c322876f06ee3f4c44085daa73325e44ba83ff08ee11cc67a8cf9073610f406a80d701a21dbc3cc87f3018609447e652ab8e3a4d82838cb1b09ce09844bc897519f614b494b886910d6177c8388cf726564e6467a807700f20dc424c8151022e)) (q (ReplayFast.packedGroup 6 0x55f6147817c8e733aacabc8ec10e72133c25e8ea7068655f40938164aafb3b147558e9b0a36146426684cf2af60a241928ea32ae60c0c5d58b0d18f2139c1aa9421059231b2abdc51b0a1a05f2abcceab1cee3a6c28d8519099e12f4148828b052a059475383251d463a440a88303161955be74d81ab0a36146428682291d763aacab783251d460c0cabc8c870e6e55d476055798a36146428695778eaa55d614a817caadf3aac75d8e770a32133c28684bd05120a2c1418e910eaa3b040b2956f1d4d55ce7558e9b0a3614641928ea306063202ab8c45918f555be39b8151162955b628d85192ad951d626d9474aadb09cc192556b84463a7a407c0b30472203c12855698a8a19b2ab3c5c72661559601c849caac71514ab0c0b700d603aaaafc6631f410aae0a0949105650aa615584b705514bde01d837b25ee030aaaec0332529556e30782251d114bce2c8955725e618aaa79c5af29e555660579552a9e7162ca799556a72318242e39390aaaf00e494a555587a61a52aa9c60304760954407c80f0419553e02c954eaaa3095499780c4aa9f16d4aa6c23d04aa4bfc0e045518aa21564315554b80fe552641c8796aa8f02bc11b820caa8b1d849f74e458cc61d72715ce2b1c4611747224e259c4a394423384651c79550e233846108d2387a715c45908c638aaaa0c6090c7d548e078847e9c4b119c2348e2482bb018c0ae9522a6f713c429d86c326f5503629f940caa7f0f642ce804707292c6e27a8b1aaa7b138c22e8548aa03138ca80553b89c6153aa9cc72726c154de23086552a6a1d6425684b30a9250f421d553591a623544259379087612ac2a445e98bd21c52a99c0470b3a0f641c955318c1e16941138642aa5f175464c552d8252128aa95c221045554a644e886eaa4f0ec42f755258b46169c18d55238086028aa90c29f021e0a02a8fc18b14c954760d886cd0531546e50785d513bd54660af809caa2f05e4294551590364bc494a55138606463aa88d5112a26278423389d8aa2711a423189eaaa2328344ef845f13e122fe26d88beaa1f185410d54498b8e5122513ca2d08ce289aa86c4e50a95542e21f84fd0a9154262978548aa0f14bc2338548aa0b012402684a2aa0715cc2bc866aa96f14f49bd549b82821b5c27294b72843526c2a5464f80624fc40c2850302d605a402984b9023a0d9432752bf90ca1eec95f44d989ca11a4a1084d8aa0314c42a454ff8f660472a7ec4ed02ad4afe27692bf254153ee282843aa57f4afc0ab54f9a5461d4aa7bc3fb005533062778cc0a9eb05c40b7808f010e00aa39fc7210e7d53ce2ec94f190c61f5a465c727119553be26184d307cd2f1e5e3929aa9db0eb4070844ca17f173c85f54eb8b164a5431481c0a22714b48895471a8e20deaa74c53f29cf18f43a954e58bb201fc444c7951111538e223847aa9c31164a6fc3ef087d4e1e23283ef07364e1a526c6a914994fd630e93f4a9bb18943908740949b293424b52ad82824ab494d54dba5e21e72a6cc22b25b208d2a67c4e5299d4e4e09b9392a9af012c41954d58caa2d5aa69c4ff0a9553469a98548a99f137c2768b90a99b14cc24d54cb8b8216fc26b54c98a5a126aa63c4db09c213745bb54c5972a139c732549f8b36527aa61c1a50ffa0cc2465c8cb0a91530629987b8a97f04ec0ab54bd86e212629a2c71d268a1d6aa5dc4ed10ca1eec37c84b702ad52e600a821ca96f140427f92a8a96b096c11a54b384261602a58c4df0d5214d4a1954af8dbe4ece9d988d0901f203c3fa54ad82824e841a354ab8f0618aaa54c33304e64f2a465c8cb10d1529e3dd886d2539529635486f6a77b4cec3e142e785ce4ef2422c4dd1089528e05b802aa9430ccc1af549f8b320c6a401c60f1005527694e949ba59221a2a45c54326e929de9bc929c873b0e74817929c94cb05fc0c68a6514ed51e636f87c8a8eb14b42a44bc7978e4a72532c17f14ca51d2a3bc5e30e552996532817f28f251dc590852d15da5234a45547782fe51dc53254998a8651be3b0937494cb2994a3a817e866f1aa419b4a6582fe51bc0bf929d10d24d440c68a7b25562992a4bc619017a0872960c4c309820ccc960549582da060aa49c0e9253552464058809206a523e4688c46a91b05b4393935ca9172e9458c5477a8ee51e22f5c5e50bd61602a3bc18d28de4a7443480e928ee2e960b98333174951e6a379479269952261438320a8ef51dc0538a68a8f34d440749477188e51e2a43c6090b01521681792a0a90710cc18e548190a2029a42cc01510b14e5e38e86d5272d51fe97b837aa8fb06bc027547b8bda1c5aa3cc18d14cd51de0c68a34a8eb063453a5473a52a51c641c87d6a8df0634539546d8b460e4aa35c37124e951a632c868aa8cf0dbc21854658b4e0e3aa31c3f7086151863e588baa8bf4de42a5545d89a20fa2a20c3a5089550c631294310825022e04581452881516e1f7883aa8b31b8c34f54578a4a10baa2ac5a70729514e1cd92eca8a314b426d846306e2414aa27c0e10055444e889849aa89b15049c283f328970e542d1842ea89301ac0ea5447a8521d52a22c27f0d3d510e2f48580a88313e417e8164a87f16ac419543d909621ba535c45925d905fe0bf818914d550ee9a888470e3a19543ac84b3088150e63048642a86f148c3aa54358b7a) (q (ReplayFast.packedGroup 6 0x3d8a3b8d57f046a08ac307843d0656067c28d850d02fa04bc0918f630ee255a43fe81fd040a21ec2cc85c310ee26442c0827704f61ed411047fd8a8a026404380fb0ffa00ac108833b10ee353c6a58d4708ba3e7243bcfa12a8a3d023fec5450ae6270c4e289cd132219c422e86631f651dc628d850d050b0a140be443d8ee23d8a195c877065610f43b8c5451916316c3318bad01ae323c648866d08c23b7407a8fb2887b21dc52a832b90ee55fc1a785451ec6097411a822b0c1e06741958e05087a1dac7a98f012aca1f3c3fa82590caa3ae221ec5451c0a273417b829926d2178c0ff81c90b8e353c19e955e865710f41a7957f10ee0cac39985310ed252347cd8f010ee25592195c32b10ee55fc1a7852d110a1dac7cd8f010ffa0cc2442c2f705321b143648e10865710f41a7957f1ec6097411a8877291a0cac3b582f72b260a62195cf9b1e020cac3fec7fd2ac910f6abf8f6304ba08d430e88770a8a132c25e8c0b180e10f4608863d181a301432a84610a5e0fbc2a6886910d621bc4238843113a4e1c209868718060dbc2e7809907cd10f638e8531087a21ac436933b0f761cec3508299053a0b3c17082f5022a2fa457a84e7297d10f62a6854b2a7a4a7422a845909ca300c6048c05181e026421e48778a3614647b18885067a0c84767957f045608d496c88771e823e0c7d383430ed60bdc7b4487790ee3d0476b8f13047a316462b93ad174d3b3e2a2825d01fe03cc3368fa11f3a3b5c21b8ca90cae3182442cecf1dde0b943b588851f4d3bfe01c95972ac93bbe76784cd099e22141644ecf869e55fc77795650faa1e843e9877900723d8c06080a9015602bc7678f1f01e608d43078eff04413d8e28d850d2b0a05f277fcf5706020cbc060873301563b3cab1958905ca1d9c7b1488586760c04150957f069e146c286959105ca05f4149959d110a3bfc34b826d2666205c19787330ece3c02442c0392aca1f343ea93330f422214135559d9de63e54ab286970f9a4ccc13655919d6255fc1a784cd099e0a5c14c82cb2ac63aecac88ef31daa566e01c95652b3302acacbd5870fa95646ac2957f2b2208d4ac995959f020d0c7a955938e921da2ac8d57f069e089407f958f9d263ed47808fbf1f86102c33a85fd25e55616093818eaaff146c286957d2afe146c28c95851d620c8aac2d57f0a361434ac295892b170a240be55898a36146426684cf06420b2c19e55858a325624113957f042606ac0da8199099a562c34f958d0ae65612ac6c1d100421602ac5c5190a1a1d5426684bd04f209cc43d81cf0b861c543b38fa6ab130a54abd55878f4203027c8cf911e960d0c7bb5585aafe06d40d981990a36146426684cf0a1a05f4091828f052a0a2434f83250642084c108833d0b0200acac0c1cb059555fe0d5851b0a1a55fc5d68c8f18f205f40999583191955feabf9580ab0714b4a465581ab02146c28683391f0605f414782891ed23d641a183031e82088c7935581835655fc19c8c6d0a3614340be8127051e2c341688f68aaff146c26684cf0a1a05f4147828906760b22ab6c0552add5516120823f1dae558c789532783c24b5e0328ec18b8e074275ed2d71e253ae63368fc29d4701540e14e9787861762749c5190a1a1da43b586c50ea90d3e1a795691d793a3e03080ea9cef180c10647398cf616bc2ec4353800a01fa1a7c353049a3a4c39c823504563a3c75584cb099a133c25e8e77034a0d3c3e787f51d8a09441a083430ed63ab475382e506220ce2747c23f04823a5cab18e8e9cef162c2ca8eb91d823b1438087490ec50d3e0d287d30fae4c844318ec51d4639dc76082990d2e4c9c39986af0dda1dac1a78eaea64f1d8c17987689cef1d243b186ed0e024c9c75c43539d261ce426584cd099e12f474f8e770f9a4c8cab68ead2a8a3a5c7628353067a0af415c957785321da4362876aaa8b1514abb8e8f2a8a55e602c82492add55de2a280b701ce03ac12f8051067a19b41508ebd0b6e070aab6ce9f1d5e0d44758d56d06793a46032802a9cef06440d3849d034a00cc01e858b0b2a3ae47588e771d223b0424f953eaae71f740e05571848e293aab7c5b7038155b6ab6833aaad70d54780554d8c6a1602749c7391d2550d602c954c9d771514a094eb58c2a50d239cc7390602132c26684cf097a3ab4ab7833a9d3702dc33747398e7206ac2a284cb097a3a6c6538bb71902084c632866301ae3af4747867101ce16f407680f51d7239dc1f48eb50786326274dc7392ad6089c0d585451d363aec5d98ba70cc655163368ebc9d77146428d954506423aec755850d2ae20cccabb8545099a133cab98c8b18b6325406b87371d1e3b04ab18291059555ce1a18ec51d4e0b943b35571867a55be1aa8ec4aa8b0c447574e9b9d36151463e8bab14a603d474780d718b13a6e2a28c7d0a2e143475a842f2ae11ce60d5851b0a323a6c39c80751d5655ec08a828902be0c94751957306062eac586813709ce05543dd886d02664a7463f4739aade3a7c74d81ab0a36146426684bd1d5608c4abc8ec10e7255fc75383432af60a241928ea32ae60c0c34b8bab190e0cac63c881b2a8a2004642949b04d955fe7608eab1d3606ac0da81b30a36146428684bd05060a3c1928ea31d224e241818c7f190e125431e88331d611ce628d850d0e72) (ReplayFast.packedGroup 6 0x86290bc2df2581069e2a09216832306440d342b580760ad2829c4db0a5a414aab5c72d10ad558e38e935ca9ef114422783ad29ed54b6250846910de2274347452b891214aa258c0e90e424cd40b684b11075112605c8448aa370a7c14b869b0da153761b4853d094704cc2515443864e53729b9c45308f14c6e362831aa613130416552e18a823eca788c53d1e2149ee354928e9f8f0da47884fb386d20db42184fa3a4f6472c33b927c9f4311dc2154f958cd2114a7c8c1eb036d3dee2938752922f24ac2ea89169ec7546c5064f5782da4b3a7a7c4b703010c5e18b85289e831cb43a94f3d8a860db42458f3982e61cb42944f1189e654b204bc36906d6025c27b83e29e1b13e49b94f0789e214f42514f0189f2122c1b586e7028e135a77dc2250c853bd616b94fc9de706ac14c4ee781be0fec226485b8a6a216c24d4edf893e0e5276ec6c3274d3b5e2f194428e8716f430885808e7b1cf427f87429dab4d4c9f04ed189fe14249da4ecf8f96235c3ae4ecb992632343548c949a3b198c68e4285850a13340bf4ebb81ae198c76e4eb1833e067419242ab8dbe0aaa757c61b0b013ab60c992e09d57041c01887818d2e1e02749c06501393a061a58ffd0ebd21ee9d0834a8ffb14bca4644cf83fa0982266c4cf099a0d043fe8e812af63d0428d851910f60a2419d83252ac63b9c19e487b850a098443d8eb09d033b4476a83431d951ff61a08f63099e13340798ed71d023b7c75887fd2aed133e2678341050a3e9c13082f70ed5346e15c833c899f0d0426748858b86073a286c69704e1133e19e828505c20982266cd1b110a0d0428d850d1d2605f4149828f0996133426784bd1d5a3e8c77a80ab0b2a3a9e01c8efe9d270cf4172876a9a37346c4424e878b860ae40e74d1b8a3614340be828f1e023b1428d850d1a360a4c0be4d1b807202ac7d98fc6910b221468d8efa9d0b1e4c3f34d1b910a0d047438f6301fe3b3c1a0828506763aec2a28fc31f6a10dc66586571a353a0628d85192af60a2419d8325086656224c4c59f1f4122167578e8706820a1426684cf1d263aac0cc85a5110a3a0474295691f22564cabd8f4f05123ce49df869703ba4c4c7838339131255e2740c3411d023a1626684bd2af60a5438a876a9d0322141a18e871d5e3a4c2d2819906820a1426684cf2ad23e44ac982411f2a3e8474280532af60a249df8f5703ba4c4c34b8f11067255bc4c4c3010fb64c244c448859d5e3a4c2d28ea706823d8c14288851de655a47c8876b1f423cf41208ea70156033414281011d02014c130854503ba17b478684792ade0ffc7b6c7db1e2704440624ef3899a12f4778c76b2b261c52442cf63050a00b4017803b036e3a047b68099110a0e52755ceaf1d263a9c7558ef100720d04ac98f7b0b2a3c4a755ce871d5e3a4c7538eab2b363bca755c34106863aacac98299057a0cf2755ceed1e0e55943e69569264655e47c84ea79d4e3a7c1a18eaa9f4307cc7cfc045036d3a4e1a08e929d77146428d83251d765622757ce870682146c28c8eaf1d9e0cec192958908660a643a48e929f0709cc19e4eaf86821da2743ceaf1d0e3d067a08f6906863e0a7cecf9d0fa93a1e1a08f631d0e3e9a7cec79500f53a1e07f80f91f4200e498d8f9d1d0e3e7c02983c32aca557e03f95458f2a1f5298dc0ab06821dac38080391f463ece2ca8efe9f4303fc07c8341050a145c26584cd0a1a12f474995930ed61c542cc8ef503da4b9c1f1842b0be63d662b786429e970fbc38e95369e4f206c400826c9e3f00e4789c0ab1dff565c94a4efd80761e6a0e9c5c303a53beeaca8f9a9df31dac3a847758eea4a52777c60104193b9e26684cf059a0b2c767c7fd1d613b1e32a8d709d7b171c0e7481f866203043d0881e9d730d743a94e8f80d6073273cc5fd0c55199621b86649adb146c28c931a995301940e84c6180ca073243bc0650ee3170c0e8434f8a8a3182142c2850ee20d3c0c6854501ce293c5198a5901ae21da630c6570caa31823e8c54518ce198c654434f8ee20a141a781ab04b60bbc115887b0fa221de1aa8ede90e7014c03f47d181563bfcab54771850a0d041a788730356096c177822b2ad221ec43b87d10ee23bb476382510fee1fcc3fa87dd0f261e9408895791dce39e40f38efb0cf615146b68a85086e03ec77c4e798156151473c802f00a601fc06280dd07620ffc22b84791df11f463e88f4a8ee30d3cab287cf0fea1f543d0803910e606ac142825b04560bbcab4887b10ee0d043b8487b816e21ea439c5190a3621cc1908f8306020a141a0834f0a1a0ca440d92f12aca562c77a49c380a601ea439c28510e6270c0c68a4e938715144e18ed71d1e2ecc519866304be3e847a08ebb047a3c4a747c54501ae063452c49c38a8a039c05b825f0cde21da439c2850a8a21cc12f866d0a8a039c7938ed72ae23e82439c28506820d3c11582311e823e0c79388730a8a08ec11b8ebd1f4121ce12887f32622146c2868f2710e60c0cac58f5893234bc4ab247d19dfa1f44ab248858a361434a15487b8a8a558c74781fc8ee31e6c1288eca887b0ec423c432b8c5255e2142c43d065655fc28d850d0ee208ac3fe8f411f060d0c1428f688ffb0c4419d47718ee23ac47678f628ee355fc1a78545044a3d8c07f866d2b1d10f621e877104ba))))) (q (q (q (ReplayFast.packedGroup 6 0x150c1ae8fa71f4a501a187c269040e0c3a196d5db031a585cad995e52bce585c0b9818d0a8640a49008341112e533c1964f69a9220ab2196c6d5026e0cb41aa93a30d423d9e37b88b101d24d449e793f0865b1b54396830106820ffc1af832306423d9c8f982691ed24ecc3a49531240a421489c832d0d5600e4a8a5617abca2e94af353b39ae636d49d994c4ac2b05bc1405613832a065c18756118daa1942b05c1ab053d5486a908298a4034804b04c1732c1d579681495e4a40340a490086a10a7a582c1ad96090ea2149cb07c1332c1b14f40be52158cf64852b05c3ff24021a840e7c53d026618820e6c1cd039e01bc2e4520182664802ae2c0bd04410d3e1a78fc2aad7183c10f552f810e071c0fe54618332067411552018a7a40a41ff9201031a2b8cb05835b2ad5106e10285eb254d105e20b84fd0835480681492010682225c376960905de1b3c94b952f0bf20d6c94752018a7a40a41ff9200a4074a84a309382a403582caf24f69a4023da48d085290d0619dc8ff95c52405582e3678620ac132e74aeb8deea54f08140fe85c3254d48860b68721061d40a681492210d52063456b5607ac02168c29487310c7d581626f93c8a96b06aca5a56018b46183431f5029826640a2affc60f0c7d57ee2b7863eabf3183c11052938982130c164526580c202722bbc5670aee1b42814d5f9031a5804814835b069a57fc9325029ac020d0444b86252bf214dc39983ff2bf640a414f96032526487c35486f3251607b4656560384521912814c18d053e40a4aff9292a0531ccc3768645044e16940d5863f2a8215bc0df91a9198a1aa437990291ae6476411d9196ac031a84910c3412442225aaffc6a915ad57f6afb95e2abf30d0444b86252bf60ffcafe95f9069a4982afcc7330a7a57e431f860f0c8a4c0c1ab822aa60714f41489302abfb0d0444b853d07fe18843509220ab670b5454a52218c4a14dc662d5b3118233128d4d1a9244219ec90e44bd897a14a2afdc6ed0e661d8aafcc5a10b4612a2afbc5690aee18faafac4df09d238c2a9ac3ef08b2198ca9a875eabe71164a8455f1822a22caaf7cba514610b1e16386f6a89f037ca2755ed8e364ddaaf5c4e5224957a61088322abcf0634aec55e5831a2b8aad3c53d26074c0cad355e38b421b42a47c7c5291d578616a86d710ca202495082ad0d4209a414d55df875a114aaeec53d0a51576e0c68a2aabb32a94aebc137282d575629e84a8a603202498055d38a8657463a895cf8a4e05f2ae6c52f0a9505260b78148ab971b549bb8d032b5e1c9c5b055c9a9fe0042ae3d48d1449570e0b98273279605f2559c28b23c9225eae1889703122acaae2c44508f5570e44b8e13181a56c45b655c18b46535a773c3a51dcd56fe0f095bd80ca02824bbc46306e225dc2a44897912e56e2addc44f08a60e9423f55b9831a2b7a44bc8972b6f139429b854b2b6b21a4ad9d3511a05568e0c68a2ca713523455346218c424e22a41c2df066609cc1af82c529060a5a310c4ef0c41225e44b8c3b2b46062c5d055a39ce256b443493512b4639c2ad3c6950951225e0c58896ab4b066414b559588c62b0244bc897186614bc58084ed0a9621a443693510f7656549cc8bfcab2b56545d28beeab2b05cc2a1813b05aa33e4a7e4897ab2a569caca889702e613b42a195b11b760b5467c88b2ab2b2e94aca81372b4a56c6ad695ab90d24d44ad1c6d52b5d5656aca8b990a5e1b54272854b10d203a49a88b3b0eb61d7c284864b0cc6060c5c680cd256211d45165595ab2a06345235595ab46565444bc8971bd64eb46dd48978a5e225ca4d8d8eab2b568cad3872d02e604dc1ff95ab1c7236ec36a82d529220ab465a826905de0634190847f2b2a0d5490c55a3974a568c09b8ba52b4a14bc5d28897031a2a9aad7ced10eb556b62979348ab570634ad4d49b152d569e5cc949b16955696a0b8deaab471b545cc8b7916ba14bc2728463119556869db959fa75e4d22acec61d12f556562318adeab27093c54455918eaa563ea98829898a30c9c62847898cb2537c3c4868a9d03093c36a86571d01537e32c94deab1b004c00a80e2a55b03a49a8958c82b306ac09d86d710ca20240ac92a1055a04543508269053922ce09d8157255a1edc284935126950c5636b813705ae22c445988b901d2201c99d831527e20ab477a850904d2045439d86a1053956369bb850927e1562e0749351030614249bb558989da0b5c37c558588224702163c2c70e7555fe17081ab03f91bee26f86fa9eb306fc2cc8f5892f33c4427989792af509e6907921f0822423a089c2790286044a911c17107f602fa8f5c19f03360b2a88bd223222e12549074ad3875201ca4bac59d106524ee8ca91eb060648fa042c46708b62b4a041c0830002021237dc9750df51a6e14f82970d360a0249cc939127600aa4aac95512ae00aaabdc129189155de23a92b8aae314dc1b88a4caa87340c54d54bd8a6652f20acc13b0dae13b443287bb101247dc0ac82b10b9e01d40dc81ab0401507e0cd958c889314442244cff828233fa77dc4e3283d1f463078efa869f0d3c3e84e2baa8638aa98fc59b263d54660219518a98b1b7c32848bf8a5a22fa995d4cf298947de276932a8d3313b48fb4485890a1a621d1c36507453b7e2d38edea58316f40df4219816e) (ReplayFast.packedGroup 6 0x55ee0cf819d06395496a928832a94b093c59852f98356097411a4de3a5f211a422e8de2a5f337542308dda918b340c97c94ac8f1b0e6c462406d80da1e329dac5312769523e29895a0a89704dca0b8dc889bf137ca5254318a6e50c20bad4d326ed044e0ba8112a64b512c2154cbd997a093c63546b38d664c942ec530b82da4a6c0538b4e8d4712c4272943310ea20ac436886510d2201c07486d705a605046258c4d25360ac437c834b030a1a8c0b480590b6a08f4138930b038112c6a4784e5286621d4415886b267621a440980e90a6205b419384b08f3f362c660879f1b0d55c61f98473085d1e7e2348cd88bff0454a5d44b18e424d8c2589335061a060c1a4830b0e821a8c2ff813d016608e43cf826eaa5f0844192551d819a060aa8dc5972529514e03580e2a6af4d5c0c0445788ae514a9cfc4e50daa04dc9568ed110d24e7c95454c189ca50caa56c5352c093c461c08f10a92714d49b1548f85a62562625c6d702820ab44059379206a312a626cc4d135950ce298854aa787093c9e15401895e50023cfc79f041950be36b82d302820ac437c834b2a9e0612a15c4e505a652b2a08c2d318e14e6e9cc8dc6a68b0dc4969530d85ea582a96dc34323814b4e26f8533092d478629e812902f93f16093939a9ecf1baca084def80ba4e9a6dfc76d1f890ba629e84f3025225e445382e8904b168c1c742e9828e0ba40b2432d904a0d12008c011065a150c6f781271ece36fc9d68a95198a29727b3c32d1bde00444168ad70a66049c2a18abf06e236fc26f9399275a233c54a85df05c6125c350829f14ea06ac52e4cc5828e026c17492bc865b0cb46f78ae315ae2b7c29b86a9198937be0c48010998b18946624d9b83122afa196c32d0022366c29e84f3025255ec350818915c614dc98683271b7f26ec5524db5828e0b8c0b24d9b83122ac2627c7dd0f392d2635086f4949b045414f4a13a5a61bda508c61907f927ee0b9942a93f309cc77943c5907a0f124e5c27313950b1e163948e93970b8414d49bb82e605f2491c115298124860888790923f564c5734883904e0d2a3dcc2d709da1b547b341598ef61f0a008c32d02b22dac49289210f7205cc0088b9d0e5a220c980812f123e0b3c1698b49162209cca8e8ef3064a1afc10982110b02228c37581c90595247e5b58b391d022e6202dd2db0c2d00463dc81591246247c1968b6b0a6e2c8cb0494cf1722120c35489bb16921b5c16981410dee50cc52688b1007e03a442e8181030a016c0b4816b00221ecc08d49bb8d5209cc36a8d03119e23442ef88652c0a1bdc08a82cf052e06ac58849ad8dae0b4c37b45ef813216642f7496785c206ac12e952e9107056459147b982b20cb45918b6b0dda2ce419d8b11145609745cc876b049e46fa163c2d710ca1eec40491f725423bd444182ad05621a5c08382c6862b3ab402a87d8853b34941278cce82b3056414e831505ae272a18ac3150539193e632824f19690c5616b8137282e35047408dea858f09c49858eac8557144cae74159865a063c14e864f0f720c0414e896705ae04dc155960904ba0b1c5098a111b7e35fc73386d702b258743e288271dea4a6c0c28347022e04640b580d3285e0cba163c2ab03561ee412e82350c3a582414e896705ae13b429b82c71a7235cc36b831529490b1e29b82ab03561ee412e82350c3a0cb4b04829d12ce0b5c09b89ad0dae0564163961d0f8a1aa477a8883253606144fc89fb006205a40b580d32b9126b61ff86ed1b6a1aa43b68dbb2bfa093c8f04899853e1684a8d42ab853a259c44c8193032e0aac4d64967853a0cb43dc89bb0c9f32e44b3864e93771bb43b3827305ae04dc17091e3032e22640d58ef3052e1a8408a86d5189d22663278d288f730a7409b94171376193c6f7429d91320cb414e82d51b360b3c3dc832d0e5a05cc13983250a8613b41ff9301022a04cc70592ad10aa53343509590a60305cc7c1c54302f933e6b0b802a91330cb414e82d51b36323c1678e17113209cc29b8d03119e177c0bf96090356382c14b81152c090a763dc829d139705cc2a1813709da4ab43db8cf902ad271e1928f8306451ee619695d71b9d0cde292817c853b0cb470b93451b360a746e786d70a6e272c4e3813709da58247058483066e1aa43dc9571254222c4074885d2536015c0b588b6858f1b5c27692a1058e22c42849492853b1b5c09b832d07fe4e0c90187c526020a729a2c32d1c2e13b41ff889904e61b549a2829d8d421aa470581332b4e0a7244cc32d1c2e0cb444c8dceac3b1edc3dd80e9100e209c0c282b1047a0d2ab0dc77f0fbd193e16b813709da1b5438e875b255a234446a88b10f6e40d437b888302ae1aa4327561988ea4ac2a6fc45b01ae537ab0bc8a3038e021c07083ad00e5061e22d80d7030e5074a6f55fb8cde5714af3c1710a51579612e822aabb70b5c628432d83160cb2ad9c51d08a554562b295faa87f15ac2b985eea80f07f413e82049f2b15cc1b5857906da3e529d9c56d0aea17c29d1c2250c89481603080e2a4030dc454f51f3a6a21d7a89cc04d287d40a61b88b589f4f12e4285432d865a0bbc588832d20520634af38ae31f4b05cc2a1872d06b60d34a4493a29d7316843e8432dabb6063419695e50a860ffcaec81730e5a0d441918fa5044a3ae27d2c72d02e6)) (q (ReplayFast.packedGroup 6 0xeaca064b1d89ca2df42a7939f252e2de42308b732c562c725bec86926a24ddc38d88568d5713949cf86d50f922e846e5875f11aa4de42a7962708c22df43558b8e9b97195c59f4dc7a73e2e5a5a3c4e5273e2d1cae74b7da73e2df26c3cb67026e372a674cb63026e371a660c431085a0fcc23e49b3a73226ca166c33b059931369cc8c7898974e646e64b49a8ce05f25a3c7550d4257ba4d3c86926a24e623e0c19f2b491e7e04692bc8d671bb436a876b169113ee1f9844e896318f43aa43b7876e0b4c272814127420d2ca1586a30dae4d9c258854b0a9e140434287c1253512c636b814110d221b4074880710ca4e0c0c282b10df20cbc02c85b52ae6206a1dbc4e5189a0b4c625869702824e8435186d7282e152c94e854f0a0213ec94d87c510ca12e437c83b70b0e16cc3594057a936015a24fd29d1d550ed6216842f093e50da02bd411031215040e784e519d212c408a81790266015ca53942f278621ac43685df0f763bd45a78b470c7a0ed4296845526861262258cce9282206242a084e513764e2c0b389a719825004ad493c310d221ac436879f01d2177c432852d26164f2425886a905ae590c77d84771b0d33069c581670a8213942488cc1135256a43cf94332c4e36a23cfc86910da03a43cf84b1261526a636793e4934f33a49c58167282206240e78b43134e36649af929c934f2d0c4d389a91b3a4e2c2a086ed1982364c2ff82cf2c5a53d412e81ab254e0a7a674d4110312073c67481150266015ca1795ab278713942a5929d0a022d1c09b82d7278634daad5c05710da1eec58b8ef5826e3bd2a53c4e527920b5ca47542f969636dc09b94a71de9015e1ff84e51b3a2d0c6cc852d253a21a4435886d0bbe1eec24d849900ae0dbc23093851b2d33a6a0881890a82073c27289bb19d23394a17929d2c4e336c94b8ce0a85f50440c485411376335c43480e9014e2c5a3cfc4e516820b5c3cf4ce982fe2c5c67495db19ad25ee2989433256e1d021dac63d0a820ed445f852312f550460e7818f024e4e5cad5882d285e299ca00c54109ca18f49f2938b28ce1a8435f81670a4a05bc1b78281085e11542a7886910d621b407485df10ca0604a0082cf052e06acaf79410906b0dec08d87b3106957be2968496ab97123c2468280ab57073c0c79397151a2a6c2588a8aab53363c2588dc2a9072a2cac18a92a85f073c546541790d250bc43653c98d461394a19886b0bbe14c42588b41137627ec08a9605168d4e5e093938ca6174a6c9858d909c974de42a74e25a9362a2a61fc545187d289e08a89ba839f062c0c681cf145a073c0c695a909ca59440e7818d15ce04dca0b8ba5154d1aae1f984712c8917fe27285d52c4e11a443685ff19b1073e0c5818d09ca1bb40e786ab144e1ccc29894330ec621a443593510bbe593ca41811502664f249558b36944f073c0c586ab031a57bcb2746ab8d5604cc0e781732c191aae355818d2c9a526c5494a25822a4c02355c1cf02e6062c0c684e50dda0ccc5d294a904e6485c16f876306420c741628c4129060d7c291872f0866045409982990d421b442d085a70b3610c43558531286621a4435886d26a24cec43293968d5704dc725886d0f76055403a83e71c4a22fc56e41cf8316063427286ab2b56289ca4d81cf0daa2d14297963a839f13940c686ab031656ac513854f10d24d44ae586ab039e06340c586ab2b561394513854f10d24d4451241cf8d9e073aad5c1370d560634b2984672b55594ea0b8aa0ab571394ad5854e8d57062c0c686ab0a62571c35584e52ca356aca1946ab831606349cf86ab2c9f526c51146aba73e1aaa512d5cf0a5a2892ae7d39916b12896272854f10d24d44b1e46ab831606345128a31291a14b43558a28a8cf1504a3353e58a8218f49f2938a8d571b3c35554678a4a10c2378c50125511aae2a0813309524e3c26184c105be0a6c0cf829f0d560b341aa95cf10ad1aae2a086ab0a4e4e2a355c3690eaa587c31e81c925cd0ed631e938b0a820454a33905280af1aac241813709ca4edc0aa90530de200d442e83b500ae552c1bd564dab564a7240cc8190fb5592e3078430ac9315044fd4149824605220e7c2df039d591e1f98471288158ae1f985430c7a1d4c18d842f08e2149c291962b02f91fbe0c1824b0fde1f1a9a0c58125864d02b22c541070210aaa85c7c701d2212c434950aac87150424b849b06de0454b20c337085558fe09988570a4e5832b1ec4e50daa1d7c4658657165958ee4658b409c97153c2338b871c9614b49a45635ac6a233aa9ac52f2a6958e633083b896932d243a856378c7a4be26e5d4171b95371ea0b8dc6ac6b205418656338b4620ca44bc8971c0158c60b98eb0ac5f526c5a1562d961e0b54637562b88623b7e0258edeac4b11a4b125629a6d60d22b13c4690a9d22e637b8175916205d445c562590d254ea9c9d393276e1404acf52ff84aa4bfc0de56238c3a54b2a2fc011193d4f8ea2f882892b71b549f186f909fe256a9f1c6d527c5588629f863d2ae1587e9ec92a50ea95136239944ca05340a45aa4121819a5862089c1210225587606f92b2ab931394ae4542f81d2201c432942eac2f05040c255c9904620a40bad35126f205d2ad3d5290d19568669e824f1bb5564e0d9822a95a7071c5695591a6a203a49bb85090301) (q (ReplayFast.packedGroup 6 0x4df2496cb711d564d545a14911a53a50cc70848ed9b3e38749aa8e0e8cbf063c0b980d10cbe0ccc13983210e3623b45108a2d145e4d8425288d514ee28a2476c18f066605cc13983210e36034427388ed094a225c43493511222063c1998d6d242e0b7c1398c4102e60c8428f86e709ae052c252831d2af605249c6812f00560844532491192024d8447348ed95ca2a1c574943326a64d8232fc0d10cbe12944768a3114524d5451148ed81a2197c25284e7112e21a4074935111d9243e03c811902a923b66238a97153622be9558a7c912f50cc6e54723988e2d2c5a792ab16551ace09b81848cbf28bc57482e985d22a621bcc4e728650ba629884e72841060604d82e882eb13940ba413f825e05f2068c897019e150c02b818101a20624093882d028e0b8c3e08379257a023404a813f0a5e523447692fc86f320b409f84e50a5e152c43585df108621a4a468aa306f2118c54f4379a6a24ddc38d8505240226ca09fcac90a5a523455040d1912e033c02b81cf09ca1bb458e86b30a5e152c43493512bda225c37681cf00ae033c0c78b1d09ca1acc297854b10d24d4449688af0a861394297854b10d6177c421886926a24e7c36a948d26ee1d7cac587230e4a564448789110a0a192c066813f027a58645ab845913660de41bb80d10cbe0ee24d9d2d32b3a104a496c4e500ae225c37681cf019e2c74359852f0a9621a49a895ed0d661394297854b10d24d44457886b0bbe210c2a1939f291a4ddc5a9850508c60dc4209861d168d22be9cf95ce8d6724b4296939f291a2d520c0c8970302033c02b86b3031220b41db94828d6713941db86b30a5e152c4349351255a4e645a04897819e3bec0e780cf0302015c27286ed115e4c0408a88970a5e152c434886b10da4d442ef87bb1dea1dac5c78b372c222e4a44bc8af09ca1bb4496929d10d6177c44b492da73e2dfa457c1732859225e3b58b8e8d674e7c5a2440388ea3b9a0c0c181039e033c02b8403024e0aac41686b30a5e22bc171814709ca152c4349351136a26cc0938543112e4af4046809525f922bea4d948d1b09225e62584e50dda2df49cd46b39b92560c6fe44038302033c02b81cf031e1acc49684e50a5e152c43493510a4e50b4625886b0bbe0aac08a849906f2514467484830e361ccc37688970ed6119c20184751b0e0fbca9b4403a47e42c4201883b02d6207a359c1cf031e0604067854300ae1bb458e86b3115e02443768b1d025e1394496852f0a9621a49a88c4b10d6177c3b585f70d4257bc1b7804f035e3132457c4e5125a14bc2a5886926a2312c3768b7d19d11ace0e784e500ae0604496852f0a9621a49a886ed019e2c7462589b5136621ac2ef818f0a862df467486b301124bf408a8b6729991ace0e781810dda1394067854300ae24b4297854b10d24d4458e8c4b19ee2df467489b5136621b443288af031e225c3b584670bee1a8445f81150d664bf407a814b15a631324dad39913691ace1f285cf0d652df6297897716cf1a8477c4b1d8ed658fa496d44b16c922be6ca95b12c5d06060678efb03010ba627b94ef02c906060e78057031e0604099811505d23aac5b28b2f253a514436a953510d22d8c5b393512b1611d41d2875f0d4b033445742e9ab6259346fe4181a602033e0e7805705d257ac5be811509ca049c0998dc7163a14b4434886b10da03a49a885df0f76532424c8ef50b261a941b1892d170e0de436a958b0ebe4ddc2848725030204fc09e8b3f019e58e25bec4e516fa21a409392ad16e13aae093813316d10ba6af582e90312015c272939f170e2cfc29786d50a9621a49a8875f0cae2e82725c2e11c0706ac14b4cc585c20812311c6230c4e0ee2174c057039e063c70195eb09ca2b44297854b14c621ac2ef82f5076e2a6c6628ac505d22b749a286a12c1629ea701cab709ca56d45be4dd785a60d2a6cad49b1b292df6a19854b0a5e380a55ec3f7017d20d631e82328d9b587c35f85810d9a587a1c5c343237d015e7558b7d0716062402b81cf1069296e72588d4906b1bb43b58541024e3bec41a86a12ba120d61ff84e5106a4a7456c8a5b2c4e331455e48358daa1394434886b10da03a49a885df10ca4ddc9cc86f50a12060409e88350baa2a9a41ac14d1bae21f4af7803f0b1220d26ebcdd7198a31fa77dc12726013aae5be838b0312139436a87c91b9621a49a89399272e2aaa6e6c1271375372e94e8adc96fb0e2c0c4882d160e1a8478884e50daa1f245be8ac52c4e2b9a5bec4e50daa1f24434886d26a221943af86f516fa17545734b7d9c82195c6b0438d85c60a5a1c5c1cf0dda063c3b5838b071a4e7c2728b7d1b964a74b138b929b971504434886b10da4d442ef886526ee4e6427f871b1b962d74234963c9b9713945c786b30baa2e4a5bec6d509ca2df42a5929d0a9e140427f8b9316ea11843ad8b8911aa0fccabb90352a392df636a84e510d221ac9a8958b0bbe4e643af80cd16fa2e3c5a98b5d256653525c7d301274e045435094c896fb2e4c5ba865525662e2258ec4e528664a746e346ab822a4e321c6c4e5273e1b543e48dc717424a746e591f310d10e2e0e786ed0ed61aac24481cf031e13949cf86d516fa152c2a7850109fe11543ad88d5206a060c0668b1d2c4e11744948927171a15149c283f329da0e2c1c6844d2576) (ReplayFast.packedGroup 6 0x371c8ec867923a5371e33e867b250136e60298db3805e01fa6d8c5850b6a0f0c33f85d8879312bc25a83c8934f269c6d0c4e50a9d10fe4239351087d367e38e875d10a24fc26cec4ed05ae1bda6ccc01d03a1365e27c87129b2b02ac0624d9380b208f40e04d878dbe0ac227ec5431e8112ae44d88a1108e4de42a6854f09fa12ac21d4d858a5e516a21fc441087e12cc9eb4d81830a060c25a84b70a0e14249dc84429adf0f041bd4d35862219ba68ac60f1d1133f60a386e719f912c62a084b099fb0bb48f54cf982da1c9c9ef854e93634d4407489b099ef1f1ca85884b09561102674d41b014d1126292844899b3136caf74cb18dd25112638c4e52be9318e2109600989b1374a5e46198c3257123dac2bd06221ed468a822098970b5495f43cb89d60f2a620c4e919b12f0e2a19424972b14c4ab14b8f8a6e510a173c4f10ec21b0c1734b8982da4d440748727259d2df60688a78969b195448d4a5ba53a198c48e4a218caa2662501d25b24b219cc92b49ff8b8e0faa4fdc0b728a504a6094900e915b4b2445649d383c6099a4d8c183030a142495a405ba72e016a4d5d3b10a9d266694e891d90d2246e07493510eba1d7c2848f4e9223208c41493a126a24de4a6992b4915b21a42a648a59dae0812391c5e10e2d1b369d781548c6f1c743a044398cbe371202dc4390682063c0688723114a15044dd812f022a27ec1a0828502e6244413988ad10fa1a8448d872d1e7a4e9c95786310c7a271c75893d90d9a1dac31b805b0dca0b9425d851d053228849df491b8ed226cc5d148ad84e60a140b9854112362e5c48e8b950e5a1b14957863d2c3e0b9437388ac92232444a4e854113f62e5c5ca86c5255e18f459049118a822d345a786c5255e18f458b48ad938e18dc9df805b0bc62442452c541137604544e984e7026e0d0418083ff27263b4437882cf02aa01d44cc852d253a21f49ae886910d61a840b5816901d24d442ef81852b5e1d7424c80530dba1b641b1836f0b2600d43579385114a22b499193330ede1e8441b957904d6030c1bd83b1078226ac139829920be420c2cf81dd1fdd26ae4d889aa933315044dd812f13f626644ff8a0308e60fcca26842f09ea591c30493392811280e139828502e615043368a030e5a3cf436292af138e3ac49ec961f0c6218f431b805b277e3b5c2629426940735e45a18e5893ff15044dd812f024627ec0b98d77140a39b45018cb116861cb472b89c7289a33e405b92b2933326646388db9223e51324e9c4e705a24e4a4cccdb7171e36c43ae846114b51c8e21c8341031e1ccc3b48b7d13321ccc2a089bb025e048c08a89fb13a64a7443e88690d4203a49a8872304e626ce17289b293a72cdc48d891d168e2e2423983f329da5134b0e802a93330d043998769026e139c2a089bb022a14c49a4886d0f76055403a886b2676177c434935101d2523c16882cf0e3a558c3e4875d030a05ac0b486dd0db2014c4cc887d09321a84356836306de00d49c289d304e626ca4e9c9b11a6a4aac6d949998e3a14c42a089fb13762f0c13989b30d421aec14a873b0c3a4b844ff92ab18c626644e98ccc93ff27fc6578d2113a708cc10989d2978734dc9558db69363195432d89b107712e3e6db86551b612df62a084390682063c4dd811513f603445be8b9f172a2cf494e935325552df6298934910d6177c434935109ce1c743ae8b7d09320dbc9c28b8f25562d1c7304b8f9b0219546b74b7d9cd24aac6bb4b6781ae06125a3c71d1c8a2d0c46a84af168b4de4a194b439c8a235406b8cfc96371c743ae46f18f6e1eec074886d0de12b4e03a8bc294fb0eac2264a21852a06c438a81a91dae0e54b2549d5831a05fa4e9ced704ba08124dac5310a5a39b2496c6571da21d7446a875ba6f240d4378d3490a024fc232fc4e7026e1b7ca108ed10de110e621c80d1125a06341428f3d260205cc3968eb10a82197c7558b6f09b614b43629421255e2d0c31b863d04e60b94373961f277e0c940e4805b09920b2a32fd301025e04541428f3d2c9205cc3968eb10a82139c32f8273064a4e4c167875b0d8a1b9c95793d9053218dc318863d036e016c76b891189761c523adced109ce04dc4e989d51aa6383c296929d26ba21a4435886d02d605a407493510bbe1eec0c2875b0eba532424c815501a61b7436c865d0b2600d41dc465f826e4c0408a96490a82244436292af0c3a26d428084ff0a5a197c6cc49b589ce04dc9a4942110d621b44378d991b3a177c3dd889d09324edc0aa836f059e01d49c28d9708c2195434385cf07822c6c6c9491189ce04dc6cf8911284124b621c96490a8203440c78ba528de28bc09b84e71222508454c49118a0213fc2968db90cbf1b7c95444398872197a476c4f1271d10e60c6854101a226ec08a843911da24445b88eab165e4a74434935125562db2488c2730a8226ec4fd818d01a2139c488886910d64d442ef8769022a24b44d986a12992353470692ab1c2126ce373829904a61c4c2cf84c309ea0b2c9898fee925b38746a992ab1c3123b616782e516de3874273948e887315044dd811513f6063406888ed125a139c488886d0f764edc1678769122221bc44e886b0bbe21a49a8884701d215046238da11b323674298871d29921264350836f04a64e142e78d9708c250ec32a95370872)))) (q (q (ReplayFast.packedGroup 6 0x133479e433982e60ce2a2cd33b292523c60c488f0a89713347804db789ca36da253c4f3094d511e0c688f0a88b147c28c84d69ef714547bd482190421fb238cc58707821c629e8c2231f21444e30095469a5b0a443874d29a86612b46804cd589ce51e243fc1930b6e21fa3acc6550eb110fe2308655087d29de53b88d4858f1b5c0a093ad058d220e441815a97a70e6c22f865529f64f42594c6bf222529ee6948bd314f62ca4696892d19a90c4e09d86d723ee0c4c34c4a7b831229ea253c12d094d31260a094911b0d29be2788c4894db29bc2318a6ca8871b9c26b543b83ce21da2adc0350ab51f0609387c0a86f11dc217542f85723af29d7d3af1e2102060a88031010150b62d785d911024c8c1228eac8e3300fc38c4dfd820e37f2a15c1e31fdd1436083850c9f2301147c85427808e51b2a12c4d10e1d506e01784070ab5505e2038ab88f03041c3c040cf8e66033a625c13b1895504681983c124d53d5e46787c30e4e3d5a9f4c4f50dce0baca3d535f97120c9c9f4531b8e4e1d7221fc43f28e9213e282935e8fe31fc44274f059e763cdc1518f04a6273cfc39b8f4ca2271ca49ec4dc3a90a54326e0c53f0c7a3d026ddc053027205526dbc6a9222521c643892ec91db1b244764dada5464c6a6c7c61d0c6d339627c82f902c931d63698d9697df192c3ae4b4b8d92310a569d4cb0be52a5e3508cd8825304a45f745f78d8a0c6c2fb931328ee094a094cdbb025236dc54b8b4b273e2b4c6e04a97952e20b46e14129825236ec0688dc10a5a2a5c6e1948b291a363a094cdbb28222a5c6e1876b15a62d2c0948db70a5a52346c7872d02e6150c362812705f24abc14f805b2a62271a569cdbb0de212946db929d0a5a21aca4685df1b1e31d46728ad300b636b2672ca972602370a54bcce5152d369e0998c4895a70bdc08a8127169604dc5694ce599ca36ea569c4e715a53396a0d8db703122d2c273943310da1eec43585df0a6231d4a0b8d8f17de04dc068805b1b8236b417b8ce5022a2b4e24d9451093205543508da706de2b4a672cc7517de03446e082f7282e363c399805b19ca06ac12e822b046a0a7c10985a10c7d506e39984a51b82033c5f743fd8c260ff2441c7bb1105505e54b818916962fbc9c18dbaa823063454b540d8a7e18f4a23540989ea0fa26b7c19f03360b122adc5891add09be0068005054609bc2ad81c29ed316dc30182451ed15006991931125c615643ab53df83ee17ca7f2cfe52201441e88390fd07823fa29eed041251a0f0493b51918daa1d7a7f2cfe5078243ea800d191078240029ebc3c1228d2b2632b8ac926cd4f3e0688010a793166431f53c3a49a4624122916ca77f0c9c1a452eba5d6183c455821ea773180498542a7854e08329cdc3c125ed4df60a28066a53f104497b52698b223bfa841c5952ab93a8e2df94cb079a0e5427885f8903b17cc2f886e710392b7656e929f247219cc91d4adda47a490c33f924695b7493c379924495b300ac3a795e895af14fc31e92ae85fb13e417e947a881b16042f892c30d7609eca2c42dd85ba10348414aaf80663a8c549c62925292a062c895569487290c8a6858f228d290e2cb859124d11d66423935125da12cc3ac44a18daa1282514c147059123ce521805715b6034456b4897842200aa02bc89711e62abc549833329524cf4a37814715ba28a402b886926a22a02549ca9326fa2b64514538f88ce153256ccad70cbe290a551cb45118d2a0656c92ab1501015e02b8ad6912f2a8c56b405789ce56b402b889695472a8c9be8a29148605b4a4693b50a5e015c56e53858eb62354a9c538382da4ed29bec8f303162aba479d37d11e62b629afc4b308854d3e17b81ab1dae07fa564c91b1045015e02b8ac8a67b1b9c9a74f4f80e20742539c53109ce4f8c7a74349849e0d2247ad3830e420c9c074938091e72b7447988f4887f10fc43448f395ae290c47980cf15b523d656b85310e3a2a4c9dd86df11aa4d449bc87c927021534273832708ce28a45519397159123ce37383410ed22b7447a88f3267a2a8c0b9935f028e0bb49ee8d970b3609cc1658a730b864b141099368a6bf2b7438e8ad71452139c44b886926a24d7a99ecad70e3a0c9c99e93808a8f13942a39398a6fb2b5c521937d15b12446411891126d64d4425693cea6fb015c564852f08ce1534434891b0cae2a0202bc05714e54d7e9b08a80a68f138c234868f11424de4b13534582760b540ab534385a24d1a02bcad726862b6c02b8a42a6874d0c36284b0a6872b5c31e85430a461cb42178aa308aa33e4521533da6a254e45404cf999f22e244345329829a063a989c6c70b32094a985d33d0ead4b4e2e193309d5f122c246851d0a3e3aba954c59325514afe2ce8394a57b10141de837aa553125438c93290d693d9e0a384f71ecd4a9e1ec85f486570cac94a529b8b6e50d292dc2271311496633b8e78a42f19d473c52018b264a5424a91f3a9fe1f4a841c69704dd386601a8e1900fd417e059830701ba1eac3f54dfd854637f2817c7e10fda3da60e0800504193d3e16893c49e230b44a5f45f58b3a17d2773c6df1ed1046e083811a9d5740741e092369d130fe42294e618cf61a049484e57aa2a06fa70cd545032137f699193331d46156c1374dcbaa920dea250c4e50baa128481786f49b8f) (ReplayFast.packedGroup 6 0x4a1a00dc09700360d8402b40978afa27342be80970036015c50a801113d21b5468188d110ca265c376818f124a07547b19588812f025c00d80570ba2053c0e788fc8ba306340a7c0d11399025e1a0814f012d0d860e78360812f025c4df857d8036034402b44cd909223445e943498dae04ec42e41758cc61d7a00dc01b02ea25344a884610af2015c2728097127a15cc33386551f863cf44ab853129a24fea00dc05700361bb40c5876a8037025c49e817512a2015c37695030ed61d8c32a8ba51e7a243400d8029004e008449c82d51f4a3dda02bc05706920d844e6434980ae253404b89bf069205d42bc80270ae600842e884cd142a15f479e44cd8e3a13347808955124917464a689af0282516c50a871d11dd15f64ce80eb0ce23aea256c4590a5e12b42598549287a4bb202bc057069215f42e8899502ea27ac255c461095517461a4805702ea11642be85d10956267a2e8c1750afa1164297854d169a21a22bec95102ea251422c84a90caa2464a3a8869108e29ac2599535126d15ae48e953a88af138c22b8847122912ae06b866319ee3602254c52f1e95015e1a484a911ce12a4471817506d212ac483937b14b6015a255c4a911c605d45a388e6895312a404b8189122607544db8de32a7621a42558137127912ae074809702ea24f45b3898e895305d41b4836d031a4b842a0861d0856016c22a894112a21954255868b049e24da1a4c9530692025c4e0805b141d0d26482818913da05d4507892b09ce57cc4a98869026e03a45b389a0829f0a1479e40978692053c04b818d1209129e36a84e511950d261a480d1029e0d860c688fc8693053c0c688e2829f0d841a4814f129a004447e81d513d10d861a4817506c2062425489a686c3129c46f834909ca27140ba84a90a9e21a407482d7014e0d82254c46112010d864a8834909ca27140ba846106c2153a253c34909ca27140a780d1121a0b5c0ea8951128a541c1b0c87510564d9c49b4349812e05d40a789d706c1053e1a4814f026614ec1b486cf0951053e2b5951108f2129c6388097287e05d41b4857d13c2283450089eb0736120ca3a852d28a20dc44bb886910da499c37786f3107a217490483c712d2053c17a89288afb15aca888479094e025ca1f81750afa19644c983690baa499c4ca8371133515f604b951108f250fc2be85d52a0649f22bed51113be276c4ec947510d2211c0ba899329be250a2b5c349094e15ac06892e10c7a24d22b5c34925c218f44c344a7812e05d41b0ca0f142e2814230947510d203a44a9949501ae26821a4c097287e27140ba83610eda129c48b8349141e23644f189b51436281423095010e420c9c435933b26c61d0435686a70c3e262c4f885d10ce625ac43081ab0f9a0694a81915a869315f42b58097138a1db425386d1287e0d247b18a1524f627f21a4c57d0ad605d404b89c50eda129c48b86d1287e0da4230834913ca281c2ea947524e64a3c4368495224e049c49782d729750d260ba8097138a1db4253891708c231c419385310a9221ac43a933b10564d8c3548348922f278450b8a0d1432280422e94750d52516443544a7812e05d41b4891713c2285c5068a1908ba14c4a80886b10ea4cec41593630d42129c49482d72789245e04b8175122e283c4f18a1b08c2540439083270a6221ac99d8b8f0e8227b430e85391f65245e29e89ef012e50fc7e38917125e27c6193924493df124404b943f06d20b5c29e89f10e420c9c09984a90d4227cc4f7921c93e74b2c7b149f185ae28542ff89e493df27bc1b492730afa15ac77282870522449c8f69155007e041c8f9929493df0da493985930b2e4a3c148915493cf04ccaea49c5939a025c4e249d789de53724e2c9d701a225024c1c4db12ed255609b88ef968626720eac36906da15047d04097812e07544778940922b21a4af948ef91de025c0ea891512aa27320eac1d5031a239a4aac16d276a4fc407487cb10d2235c0ba8947253a260a0eac9550ae615e43388301004e08840ba8663004203ac0ea89c521ee43541a890f121be0c0c11b90e5057a433a4e2c5790602009c11080d7138a46341aa9198938b090c11c893504be46f48b182bd137346cc181919c83ab15e401382210ae600840ea833f21ee45bc121918c92ab238c47e88ef11be4e1448048ef8316062404b88ee92931184560491986d2006c0148027004225249bd8954812f025c48c8925132f062447e409782ea265c04b83691372255c9bd8949253a21a49a8894712a126e60ba8997012e33e4a4684610a5a260a04bc7210a62025c0b6935c812f006c01480270042025c434935127c2512c49c40978a6254f42a6894308aa025c47149979232243467c817508c224a24c1c36914024dec50c491982ea24643908983026e05b45a193b51339260e390894d09ce260ca1949199232255c393891902ea0da49bd8949129a4a744c1c86926a2391449b491982ea029c3e588d71232251e39386550eb9246605380e910d21294506929d14010d261a4899a91e34ec4a1946f79182367c33b863682eb265c0ba89f711e224644f884e7286621a49a892ab13e505d6a3789b913e205d44f7852d291a251a0bad447138a51bc4dc88f1123227c4273836926f627d416b86d50a8e05d437b852f0d42260c4f3813327c951bea2389c528b7)) (q (ReplayFast.packedGroup 6 0x12242de822f05b2066c00c8f0300aa01fc1d883bd257e3ca2117c24d04ca068411741e59cf600cc24e87cf0fea1f543ca87cd2646093422a81e50762267c796846f08fa3b24029807b09d612e44248f028973093413281a10902364c11e85bb0b7206f412a813b10ba226c9fa822c88fb079423783b1088e03d423e446f9cf609340f2899f1e5a0ec42378f3083cb39ec019849d0faa1e54126826501263c840d088731d9208bc03f80551e0626b4796859903ca170c25c85f0935b3c6c13281a11d3208bc9c88f310cf653ca4cfc26503422674117484981263c840f285f909731c3479a446f806612743e787f50f9a4c8c0498f2108da3c0c0f285c326da3cbc33b825504824cc4764446d847e55b2221c0330b161a141e188730bb21774236807f010611bc2d785b30b6213b41f7813909722124221499d89120ec41e08f29084a20924cdc5bd05b1265e04983571e410e5e4d688bb1056375a137c5210a1e05f2132c0931e42098417b80931e420984177876b1e69060611f956d0fb61f3c24e4093834209bc781819b1e46099478d83430126170c4ce87d30f9e20443fa825103023b241208f311e4a0b64116827c85b312342458599290d09f60bf83551e6906067918f1b0686122413e82a105b205341158a648127099478d8f2306863cb42c581a50f9e1fd40498f2f0d020962049c99b04de3c0c1cb8e7b00ca3cb42c581a50faa1e840cd848b0912123c04980472c6600ac1ff89971d31024e1378f03072e39ec03282651e363c8c796858b034a1f543d0834303360b3c0d0848b0912123c7948e9904560984532809302be060401589af132f02a4064439784ca0b3c0d08075040a08ac1304265932e26d41378f03133e3cc42e381a10a3a13147928025089a19a407f839704c926d64cf866d1e61267e4db899704de3c0c4da8f2d0b8632a40e889d31cf6004c0288033093a1f543ca807f01fe0ec4795899f077a3ca24dac9b7132e099c2d780f901fe26d433c8f2a936f265c79a826f1e060b3c0f081e31e5a16bc4da86731e5e131c25d8ef0936b39ec01981c50fae218c2c582cf0342122426484bb0bae176437983b107860f047998f2b1e52519476f84251dc205941198151164926be1ff84071e5626a607d847e934f0f0464e44cf83c221da137c489133a1f543ca826f0b2e16542c58f291e663cb4a9f8e991cf600e402a807f00f60ec40a88edf1dc111ae2cd8ee484df3a644ce846b1e5201043e988110f9a4c8c79281a1099e3c8c4d48f3304de0a844d3848905b60b64379814d1e5a3cd45328355045603e40fc826684df133c4ce87d50f9a4c8c99987d308d63ca40208f23059e26a4247848d0f4209bc78e828106021de426384bb06520cbc1a083430e663c6c79a80f904ce07e43b2c7150ec926a64ce87cd26464ccc3ea87a108d63ca4020826f1e3a1484287828d02f9269e1a083431e36009407c8ec900b20cac13281c31e6208cc2d6931484df09bc06044cf933a11ac79480410faa1e543d08f2503720b3c73d805500fe39ec1de8f2b0082068424484cf01fe00944798ec906e23652267c22b099d11ae3eb88630faa1e543d081a109123a6401c846b134e39ec02a807f07620e441ff80ca934f1234244953f1e5a16d44d38f2b133e0ec42ec85db0cfe1bb43798f351e5e3ccc3a495e2933f1474244850f133d269e791851f0912143c1e9839128aa10947998f2f046626863aa873714f511ae023804b1cf63b8402a846a933f4c941c8499daaca3a624cdc0391d31265e1ae8f34897b12ec25e446b806605447ce9294863f0dec18f846a932b10dc4c9d579131f1f7c3d580dc8acf15942b3866893173ea41e08fb081c72b2c52293cf15c1009e24495dc8043008401380e289bb13749ac409b89ee026c99f49839572119c55f402581e60d44012818e92fb260c854926d081649d24bbc3bd282d00961a8833d067609cc01241618a3a112a012c35106760cf44bb816112fa051c07981270049260e4c19285080e42da4c1c405082242c2012d58d02ca0094902416192fa051c079958d09820584165802528a525f60b9814701e6144c0bd8325016e2494a29930902c925de1a880f3067a0b84133495ba112256c845496b87e625a62a0842e92b7101484349578cd20fac1cb4025803a009401392fc92ab0ec4a364953862e3a6a4a6c603048a25324a8c6e706792536ab6897d04190c5e18c83168e231dac3b487010ea91ba63748710928b2a0c1278ade92872d1446a494187820df201fc03f255124f6123905e807b00f49004939807249a249bc0d1199d24be272895a8ba301042e8492b805e270a494c4ed2689249605b9204923b163c95e49198a5e260a42cc02710b1200e1138802922f18249bf491583ca3a1a489cf950035112628e8448817b02f4508441b914a106a487c13b2bc124366b792fa920f1854afd453b88d231021dac53b07691e2622d878891fb138448748ef89ce4e4a473c1411dcd2116299884490b3009442c48e3826626a246cc4e32c4d1d0627393b68ddf04cc98146cf82da14c419396288ccf1cbc658461f8a8214f441945d18b2e51c40c8457d8b224a522b4c23901663bba105c20b06c3536c540420b8072102c06241d588b22b520e7c5912ab9053e2b493fc812f08ec30183030415015e94092850ce6) (q (ReplayFast.packedGroup 6 0x2c4e60f8b131c92391c3ad8ed111aa4d846b14b1384ca2dfa56ad34b05a24fb252dc6571d8d286e231953a9433102c4ad4a178a2a0c9250ac0550b6a53922e6c4bf09821732508c72d0649283e2888515017d28363d587f8940f0dac1b6844b00352806500844a940b12fca124a01a78e525c22649fda97206da26ec53309b9105e2328371082d1526272854893ef132426382c884eb159413a49f58b3e17c24f9c173064527c63ca892a93df36dc47949ed8b9232a24f5c21d11a127a6293851529cd27962b892d093c7297c2338a568f3f05143cf49e18dae56224efc27b0d3d276e2868ead055d24a69a893791a5108763dd890f022a24a210dc21d292e086c0bb852893b305b49b5834693af150c95749cd89f20be49f749c580c2111c07880e4938719cc73c49c18b1e00ec1bd40e5816e03924dfc9bf161e40e458949bf937e31bc16a8c92937f0b4481c8c76936b16941148f91084a26d23dec07b0f7a55b24dbcf130f2126d611487af25ce07b41f449af818a1e7497881c4935b24846d949a78c06091410649a1848a0c524cfc6b70d3d267629f842e862b00bc18a499789e20e5249cc539280522c62cf81ed0be522462cf81ed0be122060ee956690c34caca6784db09c22e6a429cea30be5212695b873a802f005c0504839a89245b2406cd210caa345a3c7c30125b11e0612082548ee74cbc12a46539f6e3eec3798f728b7319dc2fe84110c5516ce05589388b631474244850f22721ebc1e8842e8abb01640c993230ede15746c944b983b250ba24ecc4f045d122e00e866e88fb50043cc446f8912131425d9633104a011c1f4437f8b0a18aa16cc595252909f60ed8ca8834322440a9c23b1ced027611d860325d20832049c8390f46032a00cc0191dd21484287957d0a42143c0be80191dd20664049827d04c208c416c899b1e6209f400c8ee9034201140a98199024e063415b809d1d923c0c1248a4e85b33c8413e80191dd2054c26384bb1e5a09bc14a837f1e6509f60d0815300323ba4290850f03560bbc0ed81f302fa3cb47818f2100323ba426384c909760a541448f330e2a3c7416586f30546339a0d0c1530682006477481a1035609f479241a19d3239ec017809302a60d0400c8ee9098e12ec130823103423c84137829505123ccc78e82d91e5a0dfe38a86f3031a298216cc0191dd206d40cc837f0dda266c79882d91e06170c00c8ee90332266c79880931e360dfc3768697091a122c24485810bf618d42f9913907623ca41b1859308de1e3c406807f05b6014415081d288df065c999889f10c201fc3ca87f904a2194c12c42d981263c6c16c932308d90b6602a80191dd21e3c406807b05b6054415182d91dc10dfe0498f1b25820dfc7988f03088711b411f877286ff170c2f8415380323ba40a983058366070e0d7826082a7024c78d8f2300323ba40cc85210a3e12240e1826f05120a3c78e83251e420d0c0bf81ab06fe027473d8b0f18f232340a98305191e2eb42968cf527e10276290851d0916123c04e437f9e423c7426384c91e060b2c1acc2a318dd0ade0769264813b0194015809d01da02fa0e1c12704dd024e00c8ee9012606ac00c8ee9012608a47978f231d32147c28e850f03863ccc3aa873714c603fc795842f081632920e1c0191dd2148428795748127006477485210a1e55d404980191dd2147c24484c50a1e12ec799826f056e075c0f481ed1e063c8479685870de6070c89c87af07d2109479189a11e5d070e79685b51cf6015400c8ee91e520f042ed88812646070c15182d985123c7215bc0191dd201247998e7b098a131c25d92e7051e06dc7948f210b3e3cb438a83e70de6269a132c18911e5024e13780191dd2024c03081eb01de5462049c1a11e42006477481eb0a3e131c28784bb04de0a5479980931f2226242d28f2d0e2a3c8c3aa8f2f0de61cdc65f409380323ba413782951e66068402281990a42147c28e848b0912123c2878229017e3c8c3aa8f2f00561cdc03280931e063cbc74c8f2100323ba428e84c70992143c794843108220a241658f1d054636ba0d0c0191dd20a3c1374093a2721ebc1e9842e803300640498f21034207d407c835704cd068613281a1045508be2da8d9283cb011cb1941df8b1616d42ec413982c6029200cce7b03ca3b24029803300320ec4aaf849c8033077c7958e7b03ca3b2402980191e520ef470c401981263c8409c80191e3607dc2fc87071e6616540f28ec91cf600cc2ce942b27be3c0c2de832b1e61079600c8f1b01e604e400c8f1b03ca024c1bf8f2083cb00644cb8f1a83bf006478d80931e420d5c09c80191e36024c79081f704ce006407f8f1a82733cb40498f211cf600cc00c8f1b0b1612743ea87950fae218c09c8f2b04ca06840ef899d0465077e09c8f2b00fe014c02a8ec91e063cd407b81df06b2099a09cc3c300fe014c02a8ec91e06077c99895670b5a3cc433c85d8803339ec01980931e4212743e687d72646218c0f28f2b00323cc42368f031e4a2454796858b07861ce200cce7b03ca3cac019849d0f9e1fd43eb88630faa214c3ca80931e42120400c8f2d0b161a141e184430bb2177412c887300fe020c27385b50b6616c476481391e062174a2488b10f6e21a415b8d9d29fa50cc94e87811e39006673d81e51e5600cc24e87d50f2a) (ReplayFast.packedGroup 6 0xad42dc9475249a21a40748479086a111c8798053015615a406d80dd231208f48b6922d0f6a47940cb892b0ede042c9f8464f94da407407b864e904b55948a0464f831a46d484e8f991f36193c56092370d2a20942d1853d1fa60aac0be8173115608ac42b864495830ef42038df71aae093c711464fa36a427492586830816344c3278e2294db03dc80e823b158229b423f923e94db42747cc8f9b12ee48dc34a88250b4614f47e98a6d13760aac455822a95732ae423395949583427411d8d7b2495193e11a83bd0c9d1f461dd87d090b3032c983921681ef03dc84e823b158248fc67a8858958303f423f485981f22ae23e8c4070f4f162497b43518b0a10449cd40f781ee48fc17dc0ff08fd03de84e8859048603dc922901d0476115471583c305f6119c2038351158248dc29e85a31fa605f42928c9b01e6113c12e943885f700bc061879d25e24bd4a0d92370d2a32a48a04243815e02ac17d918881ef407401785990fa250ac8c4916d015e015472d923f08fe11e407b843521e6090c06e87a702221e6a72dc23b1cb6119c2318ac1193609746844e5ba03a1664a15916d0fa24624057802f0476030c3cc8ab9280203cc8794859a03a427411d924b1af6216407f923e90b3492c205802f01961e7497892f510b248dc34a8a81228135ee23f923f08162ae65668469157133d620584072496509c91b4c6f8816104491f8aaf87a648da4c1d24d138a43ca08fc151023d25461278a4e8c9f1a5491b43518816101c78942fbaab643ca12fc227105d08ee11d8ef11e3a097ca3091b5213a063417e835112a2004417d8aaf01ea48fc203840b130648dc925864f06d2168c17593e9071e0e4c29e84f120e21ae474c4aafa36a0bf48798913155e08f411c824122da4624637924c955f46d44a882fd1e3a51846be898305d648fc07d948b25f206ac4fc95f708350bee11d818d05f5260e6bd8d7d0d0a119467a924492a33b946ff4945888e4b32327cf2b049e39ba1a8cc3317c2093c60542fd8c9e323a12fd22d004a3bc411d8f1d245a097484e81731f323e6c87980ab04be396c489843501fe03e480e8053005e03043cc87a501ba0bf49268451049212fc26984d11b2a45b217ec2a10ace0bf48b6819b057a171c1f592c485fb090c8c4822504460fac92591410b5a1644557425f9e3a097c17dc33d245908ee778823b05f646d44a28ab085f748b411d8267031e29147918adf12a20bf423f8983247d08ee78e8351236a29147918a5d05f60d7c1998f3121e62a0c11d9189123a501c113924b09fa3c02798d1b5150608f411d824122da46244ff924c86a309341a84f1d9f323e6c5e18f1c916b553c8b6448b891622d276ad2371daa42724c1cacb08ca260a797c4651595396e72d866d249a35ae32b8d6a9cb7396c336924d0cc635ea796d45f196d3cae6ff80111c293c961b88bde9de33c947784f2982da4d5a792cf25031a20e65228adf14562a9405387cb11ae54e4541423b846e08e411d88389157183c30c88ab04413c960c58ef09e472b84790d3cf15953c763228ef924953c6e5c793bd014d2a4e2c58a929e27492c41292369e07078c8b6415982da0562780cae31596189456f4ef99df229ea0d0d5310b4a4624aa080af034249325cdcb8115fe00445cd4ef99a4a18946884ef1867648b2774cb89118135ae32a8d6a899b1914a3543c5899a17541e24ee78cae19546a54ec7a5863b1a772ce4d049e359241cd24d107243ca770c28b142136761398d9c93e327c43ea4ec9802a3b2276ac41124953b261fb93249d8f52cc191487182ea198c4384ebb940e53da4e1c585138525062c48940841702ac1054ea381ee538a229c67908a532a601981c4938310444e049df8e5e277a4cfc6e3133d2476076892490b300d448e401d803a2162224c5170891229607b93c0862713b418948518aca3a8a332cca9114917de17b85f6869313b41a44453848e19921b6c851128d0dae1b5836d08a530fe61f92c69d33229ca82841a90a7052c0e382ca879b0f344294e77a89e5862271c4e30a95378e6f189b088b3116473b94e09d1b0b446a08e87a98a3ff49b34e7b8cc612b4a9a4e798dce0b9438a4e77a87a153264ec6251939395637382e51d19392631a952a93f30b844fc4d978a2a149c77c49f79b2e0a62162c27326ca0b1494989f704261724a0f46eb842608442c0802b0dd65602723c12b03660a5a427c66302ea213c7224de38482246a514c6e71451219e2c980dd0d5e219c3d34dd783660a7a5bfc2d116fd36be67b842d085e0e0c9f54d9d83563bcc6cbd3a9052d365626b8d758b923d3a6b4d29d10d24d44a628a889ac73b5494e4ca9833606640fe474f8e9e051c1398113059600ac65482110b9651141924d298296228c3a7952e9a2f07240ff4cf78c7655323c6c45f0f192e9e1278ba699eb17b46ad4cb1878628522f4c2e526d2199c2f48580993b119c345441b8456084c20d4c93874e19c2638cc711caa195c6b44c718cc619546ba45758aea15ec3354c6f83920faa627c5230a4a0c825e9c5110a461d421aac679235d0d461aa91b506a248b21aac35517a5310617686e71b2d307e289852308552f4e1ae91aa8f1b035c3c645a98b3e16a438a445388a6006a5bfc4e7068e2d149a14b478cae246a5a2c4ff27c52c968e483c12015)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x94406c813b02d20b4481547978b7a167ca0981dd256617ca2fad25908da270c2c7858d22da491491b924f0b86077402683d10bea1b24a2a4219862e08623bad01d0c8f027c1ff914100664274321c0cb13221e721edc73303da22c444881b725ce0ec437686c5009248dc927803f2239077e0199597195107562c7929e839f1f3c0e2411f8f2601f208dd5292a0d03de0ea8acc813f427404f83b101ee48dc0e785a3023607941e99533247e49140ef811f231202bc1ed91b50d0a554c926825f04aa1fdc3f9877d262208342a985590bb1097e11c823721e645b40ed956683bf450407b9237023654cc922858b213a00e404f83d3247e073c0f2853d008e168c1b483b11f36097c8da868504ae53cc3ea87d7249a1e8443186090f3603040ef85d921e602a4057916d0b5a01842249189033619bc95d934084bf162c84e803904863bfa08fc60f044e4a5c323411ba03a427407b9237023644e401781cf023e030405480af04be462208dd09d203a00bc04f83b102364504ab2909c8c2f00bc161c79b124221ca105cdb9111217620e7c0f7246e0da404f83b1213a492c0e783d707a6011ca998c6f247e491433f820b033216ac89c861f159a02243cb420ba48a492c91f867f213a4504161916d041608d4689420b9f323e6c10590f301de07849988e8f24ca051c2e442c383be53c454041cfa49603dc91b8369013e0ec484e901d005e073c0cc804d0b5644e430f8617236a1dd487982c3247e0f4492286810b0a28543d642c3a03a427404f80f7246e492c0e782c32271185e07b9237213a027c0e785ab009a187c89c8199203a0da41d88f991f36190c91f83d1248a16143ba90f31d4649343398617231250b43d6d16d00d61e5e09992fc8c2f088c05b86168eeb03dc91b9139213a00bc08f879a8c8703dc91b909d013e073c89c901d058700bc20580cb023f1e743d884910dde04cc8fd811f2239073e80e802f076245040e7811b8faa1e843ca8353018103de04f80f70762046c161909d236a16e4925864307ba49142c49531231202bc3ba90f301e2538c92681530fce1df439c4775815e00ec3cd879d0f321f74988822f02a645b4412924c8c8746d484e923f080e00ec11d80cb0aa616243cc92452622496c15a91888b730ec404942c3823603dc161924b08f716941edc2291f210b0e08d80f7013e0ec484e8c6f058648fc1ee9245138220dc449858f25ee270c055924d1d4643ca161c9c1106e224c2c792f7242e02bc055924d231243cc11193c6823703dc84e803b013e0ec48a08597023646d411d923f07ba491412b87d50fae1e84431879b0e7243cc92680f129c508ee01d81a1880e51fc065411ba13a027c07b811b2496090c8a0859707623e647cd92f7080e48fc1ed81a1231208ec926847b1f323e6c0c887cd26464c447b4916d03c24cc4747922d0586172223dd24d0b2e427401d90f30eea0c1a11dcea3264e43cc8b694010f9a06420d0c22513524e8a08dd1410b2e00ec1d89473138103de84e809f076203dc8da901d0126492c08d803b08f60684922858904761e743cd80c121e60014057807f23121e5c11393c710c61ce4926423b8efa1e4c39c807f10e6493402a90f3272245b20d0d09d013e03dc8da83b1203a046c23d84550126492c2d28199007608ec7cc8f971f36173ca9881a12312150c05780c10f3a1e6497a9311056a054c2a986050c0e49341bd837d0b7a14bc26d947510d221ac437883b0bbe22740b3868702fa045424d86a10ea21cac9638475120111ee1d88093249600ec1b7923f07ca101c065879d0f324bd4988837b0aa60ad4a989188856b02bcaa3820d22da08e42e181dd266243ca049c03b0125046e84e803b2282064470c87d5000a561a07bd01d213a00ec04f8f991f3603dc2dc82290b4a50e415a96030c86150c305860d01fe4c5c3a8847b02e205e4148828b2b764474a2991fb23ca45b40a88dfd0f5a046a15ac22904860dbc1d8923f07ca0ad40f685932c063d64362924e8b73427401d809f0762492c049c4110126270207bd01d213a00ec04f83b12282165c07b85b9249526a65e187fe92f343cc012922c8b73090c060879d25e2557215ac40725ed03de8a084110ba1027e84e82b501ee48dc34a9123008e54cc8a08979248a00e412b87d50f421e6c2dc90f3247e03c404f498f815608bc02c898e90af03c4050476fa31202bc0a94569a282165c01d929481ef15a484e82b501ee46d43b795312312215c4d4923e90af02bc01d85b90fa21e649229311088e054c926476fa13a00ec8a081910faa1e843cd90f30b72548c91f45b999ea032a2b4c569247e427492584110b1e03dc8da803b056a11fc07880cb21e61e743d192f10f0616e4926876f088e4914340954f22da20960ed92d6888f16f4223476fa52a45022b4d09d249610442c780f7236a00ec15a868310b2032c926879d25ea27041dd92450b7a15a2327c23d01b915a66898235088f07cc9f942b5a13a40740178a6d0c9e48fc15a92370d2a03d4879959910490ad684e80f7236a407432782b5249648fc536802f08f210d42b49531231202bc060879926221e940a9924d088e43cc029823901b915a684e901d005e45042cb92950faa1e843cd80f521e50ad61b1923f005e08ec2c7841101961e743cc87a325ea1e4c98887a50f06) (ReplayFast.packedGroup 6 0x4f0c879862d04ae4912072d24d2496036404f83ff01ca49144e1888d2622057410c901d04be45b40df9189134e02bc84e41bf83d606fa12fc04503d63e647cd843300ca462418390f301de4cc493280a118c2051c27b85c884330574926809f07fe270c44987a1111e4bd43be888d264603647cc8f9b0ab648dc12f916d1b623ab4abc923f278643cc20e842304460864916425f81b2027c1ff843323124274057802f019105760ae924c84b3427410fc03925dd057604f83ff1386223c978914104ae4272072d24b249a036404f83ff01ca167c0f6909d02ba40749e89189015e21dc8b6821f134d057606c909d249a027c1ff802f02ba07b40dfc22304c10396925924d01b2027c1ff9141213a00e4072815da31202bc064879926220c1c77790f30c5a4f0a072d141013e036492580e5203a427401c83ff02ba43cc055836101910576077892481cb45042c8924d213a0574072916c82bb0364aae87cd264655e44bc40e5a282036431685b321e503668da81bf247e09649228685056a057407280d9013e0ffc84e83692312097c0578773018d0da62d28045044e4f1c0db90f303b622d215ad14104b2491404f83ff06fd09660ae830901c905768da924d013e0ffc0ae9189213a02bc10f815282bb06fc926815d04b203942d280d9008a066491f91b50cfa281c04f8f991f36089c40181b70a7e17dc0f78d2b23f62b6c3a3829526024baa12cc0e501b246d404f83ff24b64624301909d056a02bc10fc5390fd5057604f83ff228211748a081bf247e46d4926867d02ba43cc12c929b22d905760df923f236a493433e809f07fe05748b6823f213a00e43b980ca82bb057406c41e79eda55e20dfc0e5037e036404f909d084a48dc01d91b507fe079c92684b9248a087c8c480af01921e743ee882522da08bc87980f12781087e06c81bf03ce493425c924501ca1694022809f213a109491b803b236a089c4e281b721e6076c3cd849d22d9079e07281bf0b4a0364022809f213a109491b803b084e107c8da83ff1f323e6c04e91890c1e496c1139245036e19ec0ed916d245a08fc18b821f0152554204ec0af013906fe072809f213a109491b803b01b20ffc2b487d50f421e6c06490f3015e24748c4415d83ce4b4a072c0d9236a027c1ff924b037e057492286810b0a0da491f909d0aa24934412916d0b6a553c1bd90f323120184076896b01c915462c289c310b2224c00185398f42031a1b4d24b02ba49142c291b50d0206fc06c809f07fe0da4926882522da16d41bd9189138a553c8794369a496027c06c81bf02ba42741b491b5248a1a041ff89c311261e0c3d087fb0a7245b411f82548a73011404f83ff03b6154487980ab018d0da606c85b9155d05760df819901b2027c2cf898903e608c40ae85bd0972185421683692a7e4a9c2c086b911da13c49ce828f0e2505760df80d903e6167c022809f1f323e6c9268539085a54fc1ec85f30bf221440ae88ec8a73492c8da867701b206fc0f9859f008a0f7429c916d0b6e1544a1a90f28aa3018442b453987ba3fba25cc3dd088d06fe04f83ff228206fc22ed24506ff427401c88c304ad0dee3008237295640ba0dfd24b236a06fc91f86832282164406c809f07fe427411a842d007254fc06588590a721e8c926842f0f060fdc315860125ca46220dfd24b236a450404f83ff213a08d401c81bf22da0964922868104ae4bcc3ea85fd0c021e849269189019202a497241bf807246d42c880d9013e0ffc2be87cd0faa1f5c98887a10f06444c0df4259a87603620dfc79b24b2260c8c44103805e02ac4db8db881b3040c3ba901d236a027c1ff80d9247e427401780cb0f3a1e643d0877d0f264c443fc81bf06f649141e186850bba09646d9861701060b5c02a90f323f645b40ec956686f7027c3ba8103236a407406c909d005e0ffc065879d0fba1e6498881bf06f6462415a855906fe45b402a823703810dfe2de8609110207749b792b30cd50dee081809f0eea46d480e80d9213a00bc1ff923f01961e6498881bf0f4a089c9e390f302021e5c02980ab22da08f453a861708ba03720dfd09d236a49343b7924d247e089c68a90f3020213ec21b8a7081b3027c1ff8425246e427401a80cb0f3a1e643d087dd25ea1e4c98887f90ab649140df916d00aa11b492680d923120ad411b8559038106fe84e8425246e06641ff85c303ba4db40df83b108e20dec00d85530b260ad492791890c1e4da2081c775203a46d404f83ff2496427401780cb0f3a1e643d187a110021df43ee92f50f264c443c187f906fe462425c923f085a1a0c2d585510aba040c92285851d2d040e84e802f013e0ffc06587a30f061e643ce877d0fba4bd43c987a10ff24c441bf9189097248fc34185511f323e6c081916d00aa364c03f90f307623a6cb0487ae820706642d583690c2a16f42c0804d03ba22146cc88a30dd208846ca81030e0a277a2aed23f249646d4926921708da270c2aa858d22da491492785c303ba0a4414a828b0be647ec88e91e50762227c040437f8c020ad4922868106fd12e61ff85f5249a3e647cd80d9248a1a042c2855b0aa2096491b85d7083a108c25c916d1b2643cc4a9922c89731574879892b05ae48b425c91fa8abb171c4a240d98f4a00bc2de894521e6014c055879722da08f40de855d00f6)) (q (ReplayFast.packedGroup 6 0x4f4a3ebc6ff27ed1f4633991ce8f5b0b3c14f43cd8b3a0f323d3d0b3211e1bcc85d47a390021f744ed47978d4229323acc45b0eb1184616a86108b1b123c2c64783805e1e6a106c1db04191dee1768a2884c71b8c13147758e52267a20dd46108351bae0ce86ea8bd31b9c2f444598a5e116234cc9b5227118be4ef8ed70e29110606b862e812b13dc04a424b84961fc4220449fa9fa127c34c4773828e4cf23b8c8c11252231a3b7d539199d1406411891101d24d4428084ff259d1ba62528b5e86174a745c942dd894a23ca09ec30b095e04f416e85310dd11cfe35d93d88e0b150461f46e995461cfa338c4830a6a1dea095d07f0ce2477204ac2e3028e04ac04a81648d732104209469f9f5e3ef42088ec28d3b40b47ec8411207d19c620891c88c8f0dc48c946418dce051c17682ca8c5f1e34a0e94948c5b4f8409445d98a6a1762315d1eb1d22079a314c727061902d605a95528c271c9cb1a436d86da029a308c6d727f118063318b8c8beb04dc79445ef8dbe508c9dd45dda74a4e622ecc5371625134e2698d748baf00cc1e1857daabe32a2073c22725cd02e607394530172112a1b0c3610af903de07b8ade8b7300d44a045918156077a2c6c54302de14a22c2c1ff03fa16f42f7457da472405c1e0922e8aef1cac34f92a28ad31504b20455d8a863ce224ad04f2126125484d455b83ba167c213c427110915660ee83dd008a56f2213c5c30ee201c42134557808a01941068f670141114e41084528aa7009491440678b7a2512031c06300cd154602a8db28a7f13c427a87ae8a73144c68745158a2650a222ec51528ad10a627a9409267e324a213c06f10390f6e2a0957086ff167c99b437b8c2219a21b4c5bd0cda19a42b3861325724cda1b0c36124620f0c80a436187760ef480c425385ca094a1a8c729293e1d0a13ac57704ea19c215ac615259a100c11042a78d2a24e43d742638d72334212fc629045d096669687168487167c99641d38b56074a10fc01d271a088210dc4a5227108661e08872841b011474941e791460b2a0dbc0ab036d032e0a2937d19c9031e0888003818e000c06541d3809a12941ca40a58142029427c937c83471f7406c411f9f263e1424a8ee281cb4c447b440d9847e55ba064c5af0b6e45a2061c3b10725027e06c80c901ca068c11485a50c1219040f3924508f6407404f83ff213a090c01781d322da015408f8425247e0f0c061892100fd047e04f83ff01b2032407281a3045211ec2d286090c82079c08f924483cf16f41ed41a3a282039406480d9013e0ffc323901d03ce48fc0d19189213a00e410f879d25e24a540c8858b246e49140fc83d926dd068e07280c901b2027c7cc8f9b044a20bc0d1909d015214fc2148917246e1f4492241e781ca032406c809f07fe3e647cd8425084e48dc84e81a32312087ca6d81908347182411287ff04361cb40d141078c121a72072c107013e0364064924b01ca49142c283ff03ce407499381eb008a45b42da820d247e10b433f85ab27a24624300930b0c5643cc44780ef00c21df405083b10bb10836993916d03d603f410690f304324ee48c442198446098a106c0fd2781079e92580e5248a42742c2802f03ce45b4106923f0cfe32c2106c0e5248a079c8b685b5013e0364064924b213a00bc08383ff1f323e6c10690f301560d4406192370f3a107421187dd25c646249168223062e543a106c0d9114a03220f3c09f01b2032492580e5248a427401781070b0a0ffc0eb95671d7a10cc879918901661e6c300835102061e8c91b83b107861e0c3d7923f0c5639542ea80ff14c1041e083914083a701d42e381d703a24b9c02892371d56156c01a954a81cb027c06c80c901ca45b484e85bd020e45042cf81ed1162079c8c481d3203a12e41ec842c83a7027c1ff8055005e074c3ce92ee83cf088c30a89fc83a70ec43c98db2820f027c84e924b07fe00e44618a8081cb03242de80d91f323e6c0f18ebd03a201c403785671039032606c809f07fe493407280c908f64074083916d213a090c01781b721e6556c9e18f6d2ad906de01781e6820f041c92280d901ca032423d8229013e0ffc0eb92e7023f427491b8eab04861e9a083c0d901ca032423d901d0b4a08a4926809f07fe07b484e81b725ce090c0178049246e44741069189023e45b49e18055020e1f6cab64107832a0d8c418862f0aae041c559924e823f032407280d9045216940f681b700924474009847b203a42740178243013e0ffc31687e52856074c87982e50762014c8fd80c302a2047c3ce420d8192039406c82290b4a07b40db8015213a11ec80e809f07fe556c401956b21e614fc9ba85f90762040a0aec05301b903268a0809f07fe0324922858b02ba462484e81bf843e536caab415da28203240ae80e52282491404f83ff105e42740548039135d03268a080e5249a036404f83ff0192462430181bf2786427412182a7043d06fe06c924d013e0ffc31690f3060e1fac3d08258819303640729141249a027c1ff955b21e606fc267916d00b2092484e8243007203243ce87990f4a083491b8425247e10dc06e420da5e2546a0dfc0e52282057406c955b21e6493480e8033213a1e6c3ce87dd04c255e4781415d81ca493406c809f07fe089484e91890486180c10f879d0f324bc4988820d060e) (q (ReplayFast.packedGroup 6 0x226c34342e9968e5892173ce490469001e0c68006803739dc00d8475140d096e55c8abf1e5e2b7a10ec9e9271507fe3008b3a83672a541998a44820b147c28c94cb0e55001e1748105043a001c17388f3031620e494e886926a206cc51d8a372a72291a0d9c52d03fd001e08282e9043a1d84003833f06be096c52e82dd253a21a49a881b314764f8451c41b38a5a136c0d9882085d30414a4c821c85671caca7c421d843a2b8410e8a4905662a1c4968ae4843b062c082821d05d2087408280d1174a10e4190852d11c623ca190c4390a5e2902174cba514565764522421d843a0ba451c421d85d2292400382e90642291410e88d110da4ddc27f950c86431e5c174c32105d22a52190c32105d22b82190c2e903160c84199d3ad15490c86515887709da0b54af8938c85d3034454c818b01a2197c51741ffa71206ce9a68b890fe104160d98a4b0366291417481ff0366139c5238a37020a28ec4a1953885d306cc3cb41ff836607fc52441b383662b8c0d98a8305d20c84552948125562b7a190c1b303fe041457042e9873a06ce0ff81b315d20ba4555948d0a5a0b72174c35b00b62b4457395ad106e21a2082c105000e0ccc6b78320836706cc29884a511e6136c00382e9269221ac2ef8803064221a49a8948d14fe4aac5534321820a05241998173267a52a49b2802106ad0ba6174810506420524199877302e64cf4a54936511be0d5e0a5813f112d0c8667e88da85d3062cae341b38a620ba49a4886b0bbe139c0ff8105000e2414a468aa9066605ccae1827302660c84479872f1b3a06cc4fb42e983fe0ace0c58a2e83ff07fc57181ff01a2292a0ffc1ff10ee14c40688439020a0cccae18115026627ba0ffc1ff148a0accb0481ff03160d5a159c1ff03161bb443082e9185a1c7415988cf1a050ba60ff818b0dda0ba41abca2b11221f2c46b8d0285d30414199817304e60c8439793650422084c2a0813f0292001c3b1802106ae243411282230a2a0a641c1945485671aa429a85410bbe4cec15941ff8a6207fc17444398a8e28ea0ffd60903fe14c4174c5470f4507fe272943310d6177c9c6811503fd0acea5684970e7604541b7861d169107fea5688f2820b041454d8105152a041444481290a62139c2a5886926a222ba0dcc119022e1dda082c2e9020a2b8a0b7c16f0d3504161748a45020a0ba421c87bf094a176438e86df0276001c5418adf159623cc955862509c2233c4688a5d0bbe4cec404825b03561cec4fb86a104d20a7c1598115037231340ff85ed157d1efe08282e90872008438e86df094a04ec00388f915062b7c47992ab0a6a138446788d114ba20542ef933b1012096c0d594b513ee08ac30e863b0c6a09a4103873b273a0acc91086a103722a944ef934e88730e74174c2e90872292a3cbc18b1439188626e879728a110e608284a511e614b426d82e90f7d0d6e0c58a3085d30414157c4a5110104160828ae10316041421c8a2f05d22922082c105152a041457182af000e1c741ad42af873a041644787ff055e034452580070266041451d9399121e2342082c1330a6204ec16a853d020a18843508dc2855f13940c582ae911f034451c48898316288a3ffc7ff15c21ffc54a87ff15c61ffc44788889123029c552488f85aa1b5c4798a450d5252c40089203022a2b2c446d38d154922261ce87ff8ffe062c54c843911034d5447947ff831621843ff80d1110244945f848819102292a3ffc18b10c21b543ff87c9169d1ffe0c58861055f0abc06887fe855f0abc5824439887230f2424c6251092541a0acc159014d1c8e627842a890f287c5308a332bae294a1adc9eb26ed0d5e00394a085e71a8414d42f18dca13d439142ef8fae2b4a003c18d000d0b7e8cf83032301038e297852d1625001e17982ef1466001c17880e305be0d6c068835686b7389455443578ffa2b3a178c2f10c7a0d6c1ab848690ef3c8452242f1831a0bbc531800705de0bc416f887715d62ea466a8bb690ef21dc63993ad190121de298948d18da197c58647b181a22b8a3d1c0d114751cd69bc8da08a1b544c8f4434d889a113c1d583ea800f0d3428680070e5a05cca44450d800e0d6c9d3448786360a4411a43a3884a08d2003c18d000e0bbc52e439d831628aa1a4cc371ca2004473941bb9e5a2eda003c2df000e06ec0c68a9a837706ec003865f031a292a189d59f0e8106ee00381ba855f526c5d141bb831a0bc4518400785e6001a082c4e702e64e2c08a88f0800f001c0c68a99298221a49a89542800f0634177887702e60c04167835b14c204ec27383410dae03441ce94c110d221b440388650f764a8437c94fd02b60454018938b013e0ca439a881b102e20043d887a30a1a04741578487000e04145d881bb06920c4c6c283a291030e744794877831a0bc451780d1143921660a094af27751efea108a9a887310e45d140218042244a366d57b15b115ce27381370f7e4d2226ac4e7026e1b349a442c5922603d42b941b3a6ca08446b6957b036606d445182c4850350846734017803e005a014cf0d0d8a273437195210dca13543f2829b19ca0a044c480291b59215ead3854a906f2d1c544482f808a010c14f4821a84204a23b9c3330ee5200e0cf819913ed1ffea3c8af08fe32d1c53f45798d8e0a7a2b9c5730af219a450347e5833e) (ReplayFast.packedGroup 6 0x518400d422d845a006a1b5c72d2c610d7e8a691510e92454a179c4e705ab4dc45a28ad482ff05fcb0b42c580420674a5142b189ce04dc16886f102b50aa609d82d5093d046e08d8c9c80430b1401042818e4e2fba130c71d1d9d08ce1dd9022846308c400d42178d8a2b5a0e1c2f9024e1b1414d4007800e006a0e0c233003506be36385a9053d06a69d7929c8327064c0cb82a882ff014c08b8031100e120c09d81b90efe1ea440281a9047a05fc15841a98fbe014c40380dd0352217415883a1038106a640287df0db61b8413881c1055105fe15486db04e1035628083468037035400d869b038612945be8a3501ab006c34d81c302fe12945e880d52bd629ea0bfc1c30352035453d8531291a05fc0d78cf281ab035400d869b201e063458e41af83864e7c0e181af0312034459341af8352035400d869b0386403c53d8531291a062458c41a98036582434d417f80360f6a06ac01b02661a6a00dc0d5003606240e184db0a5a152c43585df146a0344a4682e3024e29e40d48a690d8e09cc0bf89f68353051c7e282e3024e33cc27c84cd19c905fe1718273028e1b9c67282cb1f3e072413e40d5803606240e184db0a5a299ca108a348037070c26d852d0036035458b942115d9035600d81c30b7605fc09080d514cd05d60d885788243136c296854b10ea20ac43687bb10d24d4440386df0ec21d7a06ac26102ea006c0e184db0a5a152c436883d10d24d44074897312e2335c5df80d100b626c414095af27e2337436984b30a0e05ac0b482f701aa06a40a8812119b6118ca0741218386136c296854b10d2048466f8b4d025106a60e1887d28a21a840d48cda81ab136c296854b10da1eec43588430e8215cc08c8053116e1ddc23183710f3a03520bac01b0386136c296854b10d24d44a4693e1177d006e0e184db0a5a152c4349351003652345de9539179d006e00d8bc11632330c0e1892d19e1035606084148037070c26d852d0a9621a49a885bb031e03543148175003604864cc89b10c96048200dc475029224cc0d7864b003651040978511137506be23a82170eb905d60e184db0a5a152c4349351108e0bcc5e48bbd035e05d43318505096610ec2308bce85e7070c2dd80d50c5203444cc805b06be1efc17985ed04c10bce17284f50dce1da438b41af979239145de40d581aa2ef40d78657179d085e14281730e361c744e38a7b292e15742628a00835f16ec499893502e6070c26d852d0a9621a49a891910eba1d7c5e8871b0e3a1b4c4e38a7b292e150c36287bf04c212f44eb86310c5d035613981c301a2016c06a8b27163e0b94a288919022a0bca06ac1c304c20354300892d1a5503562dd87bf14f6070c26d82730a5a152c43585df05ca27dc401886901d24fc40b4816b26a256bc36c86dd0da621b43dd813711fa266432589b1019a0dac0a48853035e00ac10b85e916ce196c06a8cc912da25bc32245e983862664665865d01a61bda10bc36b109a488c25f83ab042e17a237bc1c3130225fc686864587721ab448c46298386136c296854b10d24d442dd8bc501a2016c68587bf14f6331c9558d088b7712441a0951e8b0b136c2968848838716140e18a748b0b062453a44cd853e262473c41c3979a27545918d2504c21fc416881c319c50f6e252869a80bf1c74270848305a231242f788b3275633fc02f85bb022e04640b5961b1b250a7619385f4838729d40c4818d179a2c8c0bf81c314f60a7469395db0c8a33ba14eca75038629ec252869b0a6a06340bf818916462f3414e8d19223e1334677816d17124d7c19386f707b5133625284cc87b71c7429a848302da3d5c9af832702b2367c40a80b50c51070e0e1829d1a31070e5948bcd05c205244c289870386349c0088d1108e60f6c1f992a503920eac226844b289e03cc0d78584838706245918bcd026e06342528d25038633bc05387cb11ae1dba322cbcd02fe004468885411b9a26ec591811508074ab43db8ef4853b2f34667829781ae198c6c087c70f96212c46b884e838709cc172817f179a070c2018d191a4a19540b98ccf053a2d0c06b85090e36314c3f741c384e604bc0e182968807052414286e7130a261ca27864509ea100cabb83a511464f52322c69b1a0e51343df8d111df219141c8876928d5133634d8ccf1a0e13ac09b87330a6a1c745a18d1905ca09cc6928769168e215413089f7035e1ebca268d111df213323f8cac9199d184e3099398867f0c0419f479781c652323b9c531064e2762317c2f70c5d1d86273947902760b445bf8d8727c20d2c0ad832f103211b234dcd1f17961d84670865f0d351d860688d230ec21dcc3cb8a7b14ca0d043e8c05b0f7f150c0b9872d04e60b9436289c72b1e4aba3cbc7731642139ca19886926a233349558d208ee71d840688d230dce13e40a382ed04e6049c7e282cb1b6a0a5c36381db1f3d1d861328ced0e4e2c84a46875b1712038c46a88690eba192c690880d11b2591c682469b84ca2c8221cc24d0872125a300c93719a517660ce94b28a331bac50845159b8e477c9468685250d13fe27f91cb23aa19d48eb44ff89fe19fc33c91da89ff1f448e644979f4619f43419288887319ec3429282873b0fd4217435f9a3a334a1adc11509a90d5e298871d0ee21cea199c92d1a8505de0bb821114210c8622d87590caa)))) (q (q (ReplayFast.packedGroup 6 0x231675487371d7d1be6290851d091e022407880bf0055075605781d48987130c23b81990a42147424684c5098e132428784bb000e10c431e8665271606ac093828f052a0a2446283e70e2a083437c48c5898e13242e185e10df30b2c3b689bf1efd130e28e850f08550e5e4f18a5c855b12fc2618072855304ec1a583971046209c414880710ca1eec9bc82ad0df250cc2c382a891870d2c411882926a24de4a69934a9173139c9d78378916f0b4462a48818a5e4e3a372c341031d10e63f284388bc7178c37248598cfa55623a9c23d131d04160ce810482eb0bdc0ba4705899a14a234dc2e30d351b6eab487048aef0b8444045578c7215da281c1c90aad0d960038d96832f55ec36d405f89c2140c168885906ca065c02f45ef8b761d4a281d3ab0a0617ba0c6c24d031922d62898a16915f001c55a4017a562005c75d48a5835608d2451c12f024600aa44fc123025e0b1244bc63d0859157e988933304d609b4006855f041d1f6602a87d908d904162de8104888b09cc448438d84e60e3218ac6e706290ff622283fc909f1e443a7c1110f051d0e3a1867d0d064a423a1d2850cee4a1a372c2eb1a2d008e011801f01d5028e1d880a2863f0eec01d8589080e0c7a360d14907823fe21a7d569069d058e0b180fb031d198e07a818e882b1054589464789ce33a22a7c72d13e513fe4908550892f1a3ca94854e887312ec246874283ff13fc21c8681092d070e9878cd8831b081c30e82308317070c0c581ff1602568c0c687bf00b602d2185ca2710f9062e5ae8b01171221a40c582c9a53a02d20ffcb01174207fc5ae816d172a02d20ffc1ff038704a458092c910d2568c5b680b5076e070a0ffcb01031a0b9413981491742062c29a84912b46249c05a818f0ed2016c26d8999253a2e0c325886910d626c42ef80cd13ee2cec0ff9619060a44e40da824716f2191c10ec6e705ca087413983190e7e198c360421d84e60b249b282110c01070e5cf84a5061506365cf80d10169062e05a818b031a09945c9418d8a7a06345a58189033e57ac572419f9cea034461d418d97421294af58b9e831700a45c98a2d031a032eb1f84a50ed500a60c580290ed6032c0cf81c281973bec014876b09f2150c14281c3024e1b1417c872b053e213c0da821d2b961b8c06585008dc71b8c37282ef8b76127c3aa421d8d8a049c27c8543028e36d473c82ef0a4205f2014c029016a3bec10e874f1be2394c297948d18711d3e068874e843b049c10e477b86761dea014d48b024e4f6c17c802891271b5427288b88037579400d472b8e56006a448ce4b0035085e10b801a82ef05dc00d421d843a006a2ecc5d900351b86370801a85cf0b9c00d45198a32006a447d4d900350e8e1d1801a8d9b1b3400d45778aee006a36dc6db00352226723801a9103367400d485da61a006a360c6c100351a6e34d801a8ccb199400d485b93f2006a331c6630035213e6eb801a8837106c00d484da9d2006a424d593003520e6b10801a906f582c00d483592ae006a410d2f900352066a06801a8c6318c400d480d91c6006a404d3e500351ffeb1b801a8fe3259c00d47a9aafe006a3b7cef3003519c696f801a893f127c00d46358c6a006a319c633003508a6114801a835b06b400d4227844e006a111c22300350896112801a8427084c00d4215842a006a0d5c1ab003508d611a801a8c7718ec00d46398c72006a0dac1b5003508ae115801a84bb097400d42118422006a258c4b1003518f631e801a85670acc00d41598e4e056202fc71d00be2b52163ce03003502d6adc8e130f522e6461982c71bd61c9c053816d0f861f2c40a88d7273239bc2528e630ede39c49af83270ce2367c05a830c8edf1ea45cc82c71bd630cc05387cb11ae18b41638deb18661ea45cc80a70f96235c9cc8e6f0d8a129473187c30bbe006c1728cb5057e582c71c8115189a2b7cb1b8e4c858f1ea45cc8c33026e006c70982c72c12398c3f881290ffe39bc3b582d70edd1ffe10b87be8fe305cc15082d10fe10b1e3d48b991866384c5048a0b1ce21c743ff812905a233fc6248ad5047a0b1c73784a500be398a3ffcadf0ffe09cc738871d0ed21ea45cc801b1376582408a8e63118a138473789b30d42216c30e92f919691ffe00d827302f6392c65a47f191ce09a419e94188fdf209c3dd8ef48f53062456f476fa74e1a842a18dc11376248c7264761906a006a3a7c189148d1d0e2f5865b0e291cae09386c526191c5e13982988def39a46f8958318711bae8fc86f32481039699180e48c2705b430941058c2a10ea010c02102090ace01082b28bb300842ec46e1804236ba28cc0210a311b3601086cc8c5700843154577804215da1a8c02106a1079e01081e68db7008476346c180421baa34dc0210e9d19960108cf68cc70084694441b8042106a32dc021273917de01085f68c8b0084a27463180424d3a206c021081918be01086648c5300849a046018042228a2f9c0210e8517ae0108ed68bd300842f545bb80421caa2d4c02126d1160601086c08af30084622457380422432280c02125f9133601092ba897b008496144b380424b1224fc021254510ee0108580805700840154415985a004473243db876217ca18ac4f90e29078e1e0831481ef078c213408581ee02141ed846115950f6e0428ac68743) (ReplayFast.packedGroup 6 0x42636287e50bed039e47d88e101ce0d8c0848903094a23cc29684db253a5084a46886b11d223ac2ef8a971f89042647080d111f5039e46e88e511c223ec49688fe817f0b5c27282a8812f075c13340198032054c04b4019817e1ccc04b804d091244e40cc84c7099212ec0d580070216039c00c810907b2072c14a82890e2a075422182cb0de50756290848f00ca00ac55e815f056d04260d580970216039c00c8489227206642468665084a042429084c509760fa44cd85c32716131c264828905960a8a085c097000e02fc39985ab098e12ec2d881cb052a1c543b681d50216027a0e5c1cb012d042604b8007091244e428e84c50a1e12ec34c810883ab123424486d11b7d042e39b8fbc817f02fc04b8489052a042a0e5c489021502fe04b80bf02a7122489c8521051e4e2a05fc097017e1224144810ba27214849c540bf8912025c89c85210a3e02fc12684b1021610941138019064a054c0e581d51ee23d947aa8f6f06061a146f941d5821602fc12681530396001c0d584c709761c544df81270535072e11380190912025c89c8199091a199431a953f133617a42e182a282a7122404b91390216089c0cc848d0cca109428f84b1000e02fc0268521091e131426384c909760b2c0e585c300560fa455e80ed123e2ada085c1530912025c89c851f0962001c04b84c7097616c438a810a82a7122404b91390a3e12c400380bf0a3a131c28784bb0b6250dc38a876d013e0d0c55b40bf812e02fc24491390a42147c25881531e7e3cdc7a4822700320c9418181ab190d054e24491390a3e12c429084c5098e12ec34c82231f163d742d88019064a1c5432983031be9042e3b68f7e817f06ac003850f0c3a025c24491390a3a02fc084d43704cd02fe003851f0a1e1d5404b84c709763d442d88764812f130c13782950356075405f809702123d0c9898ca508223a72084c10b017e025c0d5800704de0a54261810911b63222084c10b076209bc1478295017e025c08483431f0a024c462410b876209bc14781ab017e025c0848007076232541a18f8501263aa2084cf6b01263a9205fc1d504de0a2414a828f0762066428f848d0902143c3998755093e089c2d68019032a02fc7b28f3b1ed63de47aa8ea506c6164c34b8303015e00ec197881b102e200497a88a910f24c442af827106fa1abc30386050412042408584930dae142c11b93cc817f147c1378289052a143c3aa8199091a127c0d5828f017e131c26482cb000e054c2f086f282a7001c26384bb0e2a1bca05fc51f04de0a542878755044e0664246849f0092131425d85c30fd9025e0ea80970032089c7a4826f051e3dcc7c58343052a3eec26384c905120d6416581ab000e12244ff8fb91d96075404b8019044e3d24137828f1ee63e2c1a1828906b2131c26482cb0356001c14a84bb0e2a4b4c76d824118b5025e26384c904de0a3c144835905960a840ea81b503560a5402484c30332081c0a980bf1eca3de47b98f550d2e0c0c37c826d133619247ba87e9012d054e7a68f3f1e6e3d2434b830304da3a7432480af0fd2083c2fd863e817f09bc1448207098e13241478359059606ac14a80490762066426284bb07ba3e2c3f68207098e132416585210a3a123c4cd85c3266202fc315815287bb131c15080070332122425d834307ba3d847ae86030e2a3b2a301c4c709920b2c4cd85c31ebe4cc4301880e87bb0d0c181855f110d0d661ac83dd00310d660ea81ab000e09bc144828f044e3e2c7a48f731eba0d0c42c83591e31216626284bb110a31841f346f9898a12ec1f383e10df223b21eec199098609bc024828f052a0a240d581d507ba081c26284bb110a1fb2407c80f1d99054e7c28ea91d063e3c769803b015e054c74288728fdb0f9c1f086f911e10f7600384c709760f7438a84430de7049c4df4443898e12ec38a851f0a42081c19284891eca3de47aa830318fe321c3548c8487bb081c118800713360a8c1ee84431d4a3cec7b58f791eaa3c2c7ba80af06c6164c34b860310fe1fb40a944438886238c37988591d29238e28f8521040e0c9479b8f05060631b242cc51f0a42081c19283430de63c2478a8f170606101c6e446f3868608dc62d44439e7e3aa47c788591f0d0a8e37982a31d523c3c74184431f1d1bce7528f0b1cfe3dd4221c0af12990a8e00382a30a3e14841038325060631e41a18f0518d90a8e79b8e7d1e123d7c1a1844283ab06d40d5800704de0a2414a828f07620664290851f098e132428782230452006419287550de6238c16581d51f163dcc7ae8f1906060a8c63648e3898a12ec2e18eaf264e099c07f83e283ab238c7c281d51d51238e26384c90596238c47c8737120a075475089011d2924167ad8f1512030c0c1518d9091f33eb40ea8ebe91c73a940ea8f6a8de709bc14a851f0a1e08a43aa85210512088c192801903560a3c26183b111f21bcc47148f9898a12ec1f083e701fa09bc478c1ab11db0194a8c46f3898e12ec38a88ed11e2075475f8ea11d4a3adc46283030de637d2478c4c709920b2c25d87151f5a3dac7ad8f151f561cdc15186f31b8923b626384bb0e2a3e147c98f651f123aa420886f31945238e137828f1ee60a247ae8f190546131c26482cb052a131425d83e70e2a194c0f58c7691bf0d0c63c48db918a10447d687371f09)) (q (ReplayFast.packedGroup 6 0x31691d859d21de3e2c7c6807101ee45aa037c58b0b5e19e41e1820a80d70dfc80d806b21de425c062924103c603fc91d83c300a601bc89f80390af903160f1806b21de425c037913f007203142c1859d246603f480d822d077a101c6e58db881fb01ac87790970156078c07e84cf247645ac1538071248d0a9e2b380c583c609740f1837d00d643bc7c68f8b03c603dc8b5909701560314923807104590316037913f212e01ac87793370762492c6dc931f0f2249243e7908280b30164124899280df3e2c7c6806f0ab60312037c4330cda425c1bf901b005e01ac877805300de446c0249241088e142c919847900fe0ec41c982a7084655c223cc0ab08f1142e01780ab078236e423cc79102220302223c06b21de0dfc80d909703c616ac91983c11b721e44418941b045910ce21980c5818a45aa219d24706fe406c84b81e300d643bc2199187056b0c1c30187ea818b0dfc80d909703c601ac87782230c6e461a038c05904922652037c1e301f2078c22381d708660ad49209187212e00dc03590ef01563e3480d80ff2476114c1e192471b723b043c8806f00e2044441880c528360ffc2959232888f45ac84b803700d643bc05581e30446461ca00889486ff03e40f1437d81f2406a15ac59f1f163e34213422d81fe48ea0f1c22d00d643bc8d881e3248e0df480d82b5212e02ac01780c1265e1e0215ac2b503c6147c0ee823486fb0ad40ed8234856b01ac87791b103c6491c12082b50a3e319a15ac2b5045b08b48b542b59f163e342ad8234845b01ac87780592362078c92395790fb61f7c08887950f5608b433e923b01f6406c91d806b21de46c40f192470482425c055802f1b7203741d88435263a11e2116c06b21de078c92385b7286a46c20f1cf8b1f1a078c8b5822d0ab608b40f1916b00d643bc92088252036014c84b81010462504c23a84730d2a48cc1e0884f1b6508b60f1916b13fe08b20f1c2b5212e03ec80d802f00d643bc11a81e3109e21cc1d881ab06fd0ad60f185bd06fa01ac08082350462111c0f9859f0c2a103415a423d84aa46c20f1d24103c6406c8d8806b21de08bc99187f3047a03ec91d868504a9078e8d8806b21de08bc3ef87950fb6044411e9097046a00bc0558db903c60ec4919931d0d2913fe14a924880d703d4035442980aa08fc3de406ba49648ec84b806b01da10b40798231046a46c4214867d0a16491c3f19240885348ec919840720360ef47c58f8d1c460f942ad800309fe45aa035c0ed2036425c01780f3046208d48d8837d009a17a41d88429248e1f648b5806b058a16ac026861f02461402214c5e901e608c40768615000e4ce4214876a8bd303cc11a82a70bd219b492345e981e608c411a869507fe0a9c84b80ed203648ec8d885e92ac245aa2f4c67d005e068a295c695227217a429541a3847e554412a800503461fda1c9c3b107820e4c9194675905a23ca339cbf51bba4e7c5a94653828a018c0b246499a7e35346bc8b371a6e29cc6b94641a04e10448184637a8021e643c1462b87623f4a30dc25d0409114e22983068c0f181c946928b0cee4762303ce6123ba19cc34091de8c0b3f04a65457b85ca16a413b829886ab46b41aa91b28adb15b42bd863f06f9180e3d087828bd31304a2e45c993be10ea2d8d2750d0249ca119c233204249441e09256846708cc80f83c324a508ce1de82328abf1af4365843a8a3f46c4920867b248d143e0b984b28a1719fc34291b0859b0b3470b44e5842a10ea264cc79161e32549c18bac898f256c2038a192415130e27389aa862b0bb418a44bb897619fc33c915689774534339914e89272e6c5c280d115f10d062f6876a806300c401a905080f700bc03d401b923e124c00d8189167d006e249891f1afe32f45f280d11b060d0400d8d45014e03a443484a5253a35e200dc11502e6016c0d5882105ee0b1c0ba801b2a2a57dc18881968683124c5f28d7f11de0d041a18769013d124e1278c3b049e02d40688e75094a39ac94e8de310d10c8638e86250641123e3a191dd23be19d48e9428d867a0a342b0448d845622ac11a4481800a3862221c5950b2e49c21eec07100de510c0e6437d83320674116435985ee20da19cc35911e6129419c43599562136c2968359151a508451e4359831e2ac4296837d06b22a721bec12702a60ce619c8ab486b32ac4a468a3c86732ac40688a3c85bb2ca424f42cd81a23042165c5430ea90abe155856085530ce40be42a382664e2a0e5c007031d042e372810b0a620a8ca4680cf03962aa41578a8a854728e4a3c95eb09b60b7452441cb824e4e341a080cf0546072c54842a3a6aa0756b0488f283971ccc3b481cb02520abc57241cb8ee214c438e86251102119c39d8869115a1a849a88a991a020be463a410b8216049c0a984a511e64a7443585df05da1dc40e58671012a0c14350949314762a7c5ca862102ce4e2c55041cb8216049c0a9871d094a23cc94e886926a21d74325814719ca13e417686e7035e05241a0828519fa1dc40e5827703aa0b3211bc52100c613320eac53100ca1334015817d0556143c28885c908760854507861b019a18744d88637064e28ea0e5c1270ef6054e27c86e7028e339467e8273071a19040ed804500ca1a6a085d5eb0ee214c438e8a49291a2aa47e2805b0d422b3c39d862515c9) (q (ReplayFast.packedGroup 6 0x3bec0fa84db03c6062406341e3825e07d40f181ed253a21a49a881531c7e4aac6af41e39df604bc0fa929d10d24d4407481ed03c6390c0a98da883eb582413241ed83da062409780d1147d07b609780d115ee04bc9cf82d718323a045ec41eb86f221ac99d85df10d24d4438e853109ce21f40e1873b022e04641b1858f0aee1f2458d86dd0db217f45d7837910d22e544d8816b18ba259406983b882a7049c0a941e98bbe15da0f1d3bb188e30720ebc189158504be0038df903ae37640978c1683c30c9c5c7824f0659075e60b8d9b03ae2dda0ecc5230595075e05387cb11ae4c6c05a86571ab504be6cd8b77157e04bc05a814d1c42004471d84a51c62531c29981d71b4a356c5a388550aee32620ebc14d298e017c16888b3144a38f20e9d23f213a101c91b412f80b602d40e98e3b000e016c0b9818916ee15040be89dd03ae0b3c1688da519321b9c2528273025e214ca268d5b114605c405c866d049e3b2406b866301fe437a0ebc05b1592356a0e9c0d1031200445bb8e2105ae15040e98dd902e605f46ad81150fde4d9a0e9c2d718a238f43ff8c98839f252455f41c5831228fa0d1c0070eda027a0b8ce291826068c0b88dd4834707145b9939f0cbe38b46d181a31c5e073600387d0834707145b9939f1c5a1294713837910d6177c29884e70cbe368c172827313ee06ac64b417182e2068a0e2c1891575068e3fe8e1e82e3304c0688e2d00b63754ac184a51c4d057e0a084e705a221ea0aec24f28d1050e0b996148273001c62c8c6b064e316a088cb971862029c6f4410994a231cc5d48c57025206244968b0a81fb0bdc08440f78b761d4206ac0070669032690492130822256a063cac5157e51e454740bfa74e05cc77040b99ad602d204dc3f72bcd025e36b80be810b0fcc53e408382e22af2040c2d11d0d01eea33938a80e33c9c194406f818e1f6a035d41d16cd016600383388003001c00040178216292a000c017000201ac02c806f14aa297452b8a5f110221bc44e89510d1501be035924b031e1da4395876a80b301ac0c780172496115412d8397010a0d0404d401780d60ffc00b80590a82425c001879d25e21e4c12b913f031e06641d8814d0106406c0af8045011a140202cc001248e492c920801700d615041a08a5f14ba4c7c94c88f3253a21bc44e868708aa1184a018a58802f005c8d8805907fe01ac84b80030f3a1e649788257227e025c111916b230e50042a990ee80b30004923801723620ffc92085bd116244fc84b80258072190a00bd24b00d609342a0876b046a074c6604001802e01bc0358f8b1f1a016480d8045000245ac0ed820d2b7a4cc427b8503039900060378059203601ac000822303d6461c1228a4e8003425c012923b236219f411f82550fee1fd43ee811101b200043c34059a12e009491d806f005e01648b58071236219f43ec81a307620ef41ff8695246501c6037822301fa461a02cc017004a01bc325806b00b246c40eb93310b9602e202cc01700d6093406a4017a12e009491d806f0c9601ac87780ab086e01648b580172036014c49e9187044646c433e824104aa28340ae4017833201140ed8016804b00948d8806b00f602048b580d500e1020601291b1019247e4003806b00f6295407b80812036425c017823f00aa10a416892fe81ef00948d8800700d601ec4a88a5480f7001c040901b004a46c4037864b01ee147c0ee916b08da01543ef8795212e01ac994807a81ef00948d8806f00d603dc0ee916b047e2a1207bc02523620324040901b00d6080c06a90ef048246c484b802f04aa4cbc3cd40d593f608c2064c081203600948d8806f0c9603240f881d90a3e45ac11f846d26461fcc11e40c980d62974035800714aa0b3c06a8a328103009411880c9010245aa064c06f008a00948d8864b00d63e2c7c681db00ca0834ade855909ee0ec41e992410a3e48cc2c4873910c61fec3c090ef058a050c4f64081a12e02043ed8111123a43bc05580f6810355e448e90ee80e343bc1208a4e804b01bc111806f230e01c40f481eb03da075c8fc901b248245ac0648055048a55b43ef87e10f2a218c0128139246616241e085db01021bac27f911a827301bc02685ab10660e4c040813322350096037807103d6406c0eb916b07fe425c9148025036e43ba07bc0f700dd03f64a680af212d03de060800300760ffcaaa923280e303f409c406f80e246c42a9806e80e3093411a406fa1de44fc84b8235038201bc03880f7203603f403589d322d655e43a787da81ef08d4038806b03f20712038c0712466490489f80f72036014c1e08e1881ef08d403580f703c2071607e8266827301ac13340f7a27e490484b803922d62a4cabc4071a48208d4035807101ee406c1e981f5027103f61ae924a81ef425c2c8913e80e344fc920858b212e00e411a91f900e2406c02980fd2236071403f83b101ee3b7c92441c5a27e425c01c81cf0f2103f601c815113e2071207bc0390156420c3ea87a1263a0bea062c3b11dbd01c689f806b008e0f4cadf832b22d501be0ce90ef212e02ac325806b247610dc037901b018a490456e831f2466011c038916b03c2005e00b8a58818b01bc80d90ef212e48ec05584cf00e245aa037d0ef247610dc84b80ab0c9601bc92080c5212e48ec0359233085a25dc20392b1158d) (ReplayFast.packedGroup 6 0x841c688f280430084243882d002d008601084a511e601640458a3b293a2a92045d3ad1ac6291202cca391516560c54a402181161b9c02c80170a860a141728b290fca072c0a384f9062a049c0d780211b6a0a7c40480950ce21d54050847b0319022e3628016805b18f411a401780b21dac085801703962a543b593bb11aa40d446888cf26761b7c38e815303aa23dc522819302e6039c09384a505f2044c47985352c2e4eac0b4816b271a2b2c04582ab14ba0b1c42e817505f62a0c134827b0d42065c36680d3090a1cec2d6802d0c45022e093808b14b9064e00b81b300b2042c3b5418d8ca61e7c23f825b1e8a3e1c1a18f6e82ff08d4aff822a82a7291400b8a9500b21dac169887712b24e5c552411f85a213845e3929d02be1d6c45c82b102d621a440580e9032605fa052c2e50fca19c473c80a506de4afc24c85e1022a1b8413b829a814b307c21681a708561cfc33286010a3a532a00bc0590ed6042c3b58017094a23cc0e5812702a601645228aa5064e02943508ee9292502960a38ce5050a0bb427c86e7062a3104417953f10ba047c3eb80a4802f01643b581d50396146400b8a4510ee049c4468d03119e4cec19385dd0c26063439e401783aa016406880168d4f1c7c35385848edb11e404f476b94961dac3d881d48ed72a243b58aab15ce54e446a9379094a23cc94e8ae28ed71dac54d8ae7094a23cc6b48ae28ed7054c0e5467598aa33aa1d2c3a5018d146635081cb160e23cc35487b114950e3652e8a532b0628ca171c45508ca07b20eac1d51552072c5248ae1115e042cac1867515d107560e5812715c222bc0b9811303aa051c171838d04e622240da810b15d22ca428c41d582e61dac5248ae11532508426d81d48ed72b84296852f11e60a8c5674095824e02540be413d91ea04f2324c0b920a631c2263d14b1d4e42aa064c4c70191001e00386488993001c26442cd800e0b323b4c00711bd0aa600382a8851b001c1464767800e26fa0b1c00702c5032e00380ca8cc7001c3314765800e1efa3a7c0071dcd1d0e0038d1a85fb001c17e4711800e1c42142c00705091cde00389628df3001c64746f3800e273a375c00713a11b96003893e8da3001c4e446cb800e301235ec0071c011ab60038dfe8d37001c7034699800e352a339c0071915190e0038c068c6f001c7024627800e2da230ac0071c15180e0038e0e8bfb001c70445e9800e386a2edc0071c2d172e0038e108b77001c70e45b7800e32422d7c0071759163e0038c8c8b03001c64a457d800e2d922acc00716dd154e0038b708a57001c5b5451f800e2c3a285c0071ba5140e0038c7889ff001c5a844cf800e373a260c0070ecd11e6003876888db001c3b5433b800e0cea223c0071aa910de0038d3a8867001c6a44429800e316a211c0071a990ee60038d4e872f001c6a84393800e34ba1bfc007165d0df60038c0e86bb001c6054341800e303219ec00717d10ce60038c08866b001c5f9432d800e2f5a195c00718210c7e0038af485ff001c17f42fb800e0cf2179c0071c290b560038e0c857f001c6e842a7800e271a13fc007064a0c8c13f833c84cf130414989de84cb13d44cb4261891200643d74255857e031a11ec1ab05c20a7a116c3e5018d025609387c10f3e133404a8143111108362c0875083f30fcc0f6d441018d01ae035878c83d706ac10241e9a32e0c0c8f641d7800e354a0dfc5d3037d073e118822b039b169431f41c5916e33aa0c7c625000104f60b683270e421dcc9c1938101d2204c09e9334825f11844a3935319d5031e0eb84a5025e07a40638c191c664a744348de31ab9031e0eb84a503f207a4127818f03f204bc0638d59024234c20c7c1f903d2093c0eb84a5025e063c06382e504e6073400d8d5918ba07ac350876e831f07a40fc95a1025e07140e781ed018e05349c1818e83db07e45d78c1d104214c43b883271b1d073e0f481f9039e093c063814d0e66063c5ec41cf83ae3064ac184a51c6507160039329018d05c6193809e818f07e40e281ed018e06240978a9f02da33e45ca8455039e096c562817107e6078a0f6c1e903f252940c541c5838a2bda0f4c00703ae07b40f4820d025e07343b48273094a08b45988d611ab207ac3508c5d1366272a0e6c1cd17b108360fc81e9041a07b411681e9166108b606381f8841b04bc27382d51a6107a60f681f903d20834063818a841b07a40f681f9018e04bc32b81d7094a2dd44cc8af683d304bc0eb84a503f207b427382f3041a04a4719852d253a21ac0f48c9a841b139c0eb84a5125a30545f5852d253a21ac2ef8577175d07b60eb84a503f207b4097820d031208b40858ddf2b0638da116c18911e600a409795831332195c69e41ed83da08365fa8c1903ae129460a8bd92a7223549bc929d025d07b61068ddb16a607b4097420d83f24d7c097818f800e075cac18cf9291a063c297820d08c205c42528e371072038a106ce411c662034711420b8af610ea0f6c92d1a79075e10581f903da075c5bd420b83f2082c0f68c1a8417082c00381f9029a04bc0f686732706560c72180cb1c69082e0fc820b031204bc0f68b7b183638fc4968d5e8417001c0fc80c7031d080e31386ad06ad07e60038aad000e300c0038d47025e06245b1892d1bf507d613080a683c718f44ce40c7825e))))) (q (q (q (ReplayFast.packedGroup 6 0x119c411882918563094074937907e61504215929d070204421f1c129074a031a1f0c0c712ea0e9a1efc1ab0c4204a41ee871486830e9422640178682005a18dc31b002d024604880168133026400b40898112005a1ecc473002d03fe07f801681f303e400b40f181e2005a07dc0fb002d023e047801684bb097400b4087810e005a070c0e1002d037e06f801681db03b400b40ef81de005a02cd38d00b1006628e8018846f146c11b43d789e216ba1eacfe504590f4e2da852a84ff1cbc13f43d18afe15ea16fc2df23690bb631e82ec8137136c27c40318a82026a017c02f00610ec62c58442871f0ec41c7439587620e521c8c3b107210f3e1d885f8818f0fa406343a987c2031a1d3c3e3018d0e261c480c6872f11c4063438787a2031a1c2c3d3018d0e061c080c687070e14063434188ee031a18dc475018d0c2e1ea80c68123024406340998132031a178c5e5018d0b561c380c685930e0c06342bf8bc2031a101c3cf018d06ce1ef80c6833f179c063419387b2031a0c5c3d7018d022604480c6811b0234063417189de031a0b4c3a9018d055e1d380c6825313d406340d3a7961c8a05ac8b919f64ed2014c0b501a600a40b484e7286621a49a881291a0630e2094c129005202d40b484e7286621a407480d3019e029c73496091be104a601480b502d2139ca19886b0bbe124429880d302ae033c37b9479025215dc65d41578052034c0ab80b482d306240c54157abd630e2014c0d30052067c05a40d3805211e405a80d302ae05c40b48bfc82e300a461d84a5185e4a744349351277604a443585df09b614c42bb8bb882d300a40b88c3a82af02d40c4818b02ae197c09441578312062c25280b50052055c0b48e6b2706379a0b4c0b50312062c27382e5253a21ac2ef852d005211e4252815710d203a40538df302d227dc3ad86b3118e3b4437381b30d421c4c33884f50b92064a0d9c0170a5a1cec30e8821190505a694e886901d2029c0d58c8282af0b9405a81890316139c00b84a5005211e402d827301c64d2443585df02ae27dc40182e504e605a414d86c7029226ec45a8177860a08720b4c2951365055e2528caf04ba216c0d9844481a702d401485e90a62129416a83410de61bac00b8189031604dc9a4948d10d221b415f80e926a21eec02d83970d7a0a5c1018b1b276a56bc359869b0c96198432e816902d61b6406680d32c32217c3bf88fd018d00a61648177016a00a40c5815700b6197c236876502510b260ab8029031604dc2a18177002e02d427386f11da211b432f812901961b141648de70a5a4d740b3817d022a055403a85cd19050b26323879708aa0f942584177816a055c0bb85430ea200a40c593a70e520c6c31e863901a2574c08a88ef059e1f9406582b30dee0bc42fb864482ef02d4065815701a2150c35086c50dee0c2c734415782ee0d04014818b019630bc05a81210252055c0e5c2170ec9055e014818b019630bc1a080b5253a21a49a88bfd02ae4c6a0bbcc39039605240658c2f0a86253c1648bfd02e609cc09f81770056005c3f88bb885934e6446a93790591072e0658c2f068200a40c58129024202d20abc86926a22ff4316864b10d24d445fe8157273230e20abc1cb016a139c43687bb10d24d443628727256a055c08a823d1771072e4a7814d05ae30e45dc86c50ade0b7441081ca8b9b0b940d5861b04ba066c0fe456f8ae215bc2f581c90b9a39e2309c613206d064e8508193228917b626295b287bb17b406341d187ba0742322cca1195e514406341898312005a0a5c14b0a010406080801683cb09ec0f2801701f208d20f2c1e5252e509a311c2890a310f963a28538877b40041dd83c31ffd0e361f280c7077a188c1c690048c470eec1e19002877b0f9406391cb200e0ef48e14613a5020f049364601a51640fc1e092748bbb11a422f8ca68117428c7e890ab07ca022a2e4c2fb04e60cea2ddc1bb1762034465145b7816a18dc32c83b88b6b2e741938b5a89ef13dc06342cd859a16ea2acc37d11161562229c5a90cb61722105d17921ae46948d384532345066e2e1819b045608d430785990415163e2e085bd08a114d617287168033131400c93728a3305cc1924233846608b227cc52d223113c65dd83271755121e1a186f90b1e147c0a89052890b1d1423c447f88f211b436189d688f73fb487f83c1221110fe8ef910f217245dc0378d9287cf228c28043b58c7a11e21c6d1c10782472a1b0c4f100da15e218ad07f201626b4001409d805e000c3ce87930aa2457404e9176861f0a1402685ab04c206644fa865b0b5201b4389828f0a010be65dd8aeb117216ba176c53d08ba0ed40be42d387ce031a07ac0f5002d0b1e2a1870484f71a5494b913881e703cc00b425b846a16840bf41d581aa1d9c90341b38d8e0a540bf41939e3e160c2ca8597072a49e20c6c645002d05be3a7926282a7163c2db86f9087e19ca0a3d0b9221e3c7c8ad41138b6a53aa085c6fd0981039e7fd83c122bd02861f28361018d025691a84072131022e1e080c6804311b49d340178396005c77d802080b34e2c0d5816e8043008402c81d5002e1cac0e5405980b21e8c9cc88d526f2016400b929d11e620b40e5405983962a949cc88cf102a1c9c0108017105a049c522887711e605b49d680590356224418787608043) (ReplayFast.packedGroup 6 0x125c3128c8716520bba14dc0cf0352042405a80a518f6003c3508e7906661294172867112ea173c0c1811f253a21b43dd883d175625844ae81af01ea00a414d82158636085214dd45106e20bac1e541af819e06a408482e5053609a405a80a518f6003c73c8333094a06bc3388975023e060c158945106e20a7a199c46700510a7e14f900c8563033c0d48109035e0b940078671014a02d42528bab07c20e9419a4215866631f20d7c0a518f6003c0c180cf023e257c0d481090dce02d494e886b0bbe14b41728149050a2eac0a6807501f603b426a8115035e0aac137873f00c608543508e790ce2028c280802b057e1394507421599b224641b780910a0200ac5078215087605d615f8174814b003c0c180cf023e06a408480b5253a21ac2ef852d09c20ac42a084a5050a0292158c0b5066e2eaa007c0b51756003c158833787b20cd663e8029066712ac62c42b1801e03fc07a82b1019e04a40c1811f0352042405a929d10d6177c1728bab026e25844ae8c7b28a20dc4310821b05d65014801876920290bae03b8151210e439c3c180ab03721e72007c2eb0562033c0948183023e06a408480b5253a21ac2ef82e5001e31eca2883710c42086c005829f82a24822007c2eb0562033c0948183023e06a40848503016a4a7443687bb10d6177c29684e105ca2eac4b0895d2c860a7c3508115001e1d0404d83c1006a0dbc21682edac4600a2175c0cf025202d415ec46900510ac606781290306047c0d48109016a4a7443585df0a5a13841728bab00ea03ec26a8115053e31ec23182b0853f590c2b486a10a7e0a7a158c0cf016a060c5d58137023e140c03a940501f203ec2528c7b008e0dc496d922e835306a419a81830cbe02d2135c511066d033e05a826b019e02d20cdc3a903ca031a067c0cf03060ac49cf8c0105ae139cae48893027624bc1a386a10b0e0cbc1b2881b1f06583c3be811517f2066c04d929d17ee0dc443493510e724642158c18317fe350c0dec92d0051033e01482b1016a033c0de42b183062ffc19980b484d7142c068833484ab0fcc1a04047808e0e42104d1a50cfa484209ac135114e54141c4804e830706240c141bdabd62ffa0c1c029016a060c5ab8af309562cb20c1caf3016a09ac5b084ff019e2d7c2528b5909b608245aa81830c9606f408d418389fe08245aa80b504d62d840678b5f094a2d6412a888110d6177c43480e903522d04172820916aa060c06682990c4206ac5864299874a0c6c2284255816a13fc0678b5f094a2d641048b55110221ac42181a916821894233852f0a0e1424209858520521a8412a8b0c84d708245aa80b508ce09ac1d2829916b251d44348af3063626c4352891a84d709ac14ccaf3026608245aa900f279e2d7a135caf3016a08245aa8a1b10d6210c43484670a5e2d648149451038604543508f8302ce4f9c30e84130a0a4d6a104c26b16c20824579426b84d602d4234950110d24d449558b2c84d70a6413540a5814a1a84b214299872e0fcc2a080b508560e5c1d288cd0c960e0414c8b5884d715045ab826b057a0ac45ac817109450af65ab865508be02d42b58af284d72d5c1358b590563195405a829993322bca135c36f16ae0e04374839b08be13a41e24209816a082431e80b50a860bb4a018b5914422d5a104c45507b2005c5ab86550ad507163388149053e06d40e6801d0ae506f61278b2c823f129463f403580524a7443480e900ea0d0c12681a9049e047c9f886b3260a03340b5810108aa00d208fc1c5023e2eaa01ac15100a6414c01a877f0eee1f7c3f588050f3a06f4104826b0f3641bc84090910f6a418211ec029086e0cd40c484ff125a02d20f5c25d03d506361ec818d0201071619a8be7035306240d481c5094a02d4003949d16b106a60d480b4838b02d41db865f16bd06a60038af2833721f404d86a106de20620afc4db035104ee2a186d514260d2c350882326a24ddc38d846d0ea102d60af8c81027637b45fd84cf0f72100c3508115047a02d46c6417582ae0ea209dc4cf0276363405a815f83122d6a0adc0fb034d04ee4de812105d6133c04c84a51bca09740d582350456178c6a0860f07a216a4318843b0cca0a642d18de100520af41b8824f236d048612e811f835633140cd87a882230e9422840b58052001c7464097835605d40bf4007812e1ccc00340978052025c27382d1027602d4088815f11de4e849b381150036150c0be8167178e34fa088c2d117f24a7443a882b26ce2f5205ac029012e0b4409d853d0cbe300405a8bf705da115400b84c30bfe04548078bfe816b139c09d950708ce21b42618115201e2ffc36b84d902e2312a003c097000e0f9460040078052025c168837910ea20ac9b382a1029a26345ea811f016a14f4003409789ce00a4168813b012e0ac4441815b049e1eec3c5886d117633ac34291f702422f8a04bc111005201d41688543012e4e540af8647022a0934127845508ce05f40808525111e078c0d58c5e812f150c27382d102420fa40e2834b08aa119c41387bb1e2204540be852503c6025c61143e98242139c126824f174e2f8c0d5802d07d2541c5ed412189ce0b4425288c3049e04845ef43e990d221b440388650c2242fc4f0411194e604441f2c01b02bd04460148a73003629cc168814d038a0d2c22a846908c2)) (q (ReplayFast.packedGroup 6 0xac087810d01a6532c40e82fa82d30a7c2a0842b0c32069c15d8029091e0a8c10f822703f20e8404c826105e203acab0866502d207f413383a6853f08ac026856902cb307c0b28289053d0aee06783b501390846108800e80630e842a0803107cd0ab634292148413082490d4255875a0384226418b802e150415d818b0ad210ac0d38c1f02f2147436d85bd045a010c1c4418b855a182400b818b061219b4334825501da078a0c5c18b02e60b020c5c18b002e4e2c16f804d0456040433680e1113d0ab61c182bb2ad2005c2a0842f0a72117428e83f70db617142de85c707ce022403182ad01e60c3e026823485f3013430c81c08583013400b82df111e0b0216fc01701e60b0612a866c8577005c1d0857501e6095215bc04b066d0a9618191e68547150431a839c84ef5824007426588f2403c23642618132040210dc5a30435063e193818e84b311e48a242378c123a22110c55f0595075617c8bb6838b071418d804d01fe08ac11a8017021607543a587450b4602f410d82850aba22aa10dc48929ae09ba0ffcb11194e0db45db41e9a6a24c6a0eac1c5002e013408581d501ea0e1c1c2833b029107562a18def1375071607f804d074608d411585a30c1e030c1c78015009614f44dd82208293451485090f924be16448124145809a08d44dd85a30c5504b618c833a821703fc11a85a302fd035619a83550d0a19f4921409d8a2a00a2046cfb51ea619f47e1406d81aa0c92026c06d013a44e42d5804d0186023404e913900da04b42d5804d0332187c0a28500811b066404684cd23c101b604e821b013a44e42d5804d018605c413d81ab050a09840cc836f0c3e369c09986ef0d420a2c4dd8501011205242dd81bb03aa0404036810b0389075629784550a9a00a40d1886b07ae210c99d93cf286232fa0e2c4c90676481c1c5922c8293088c260829e813b0a8c31e8479054610941148199009a06ac0c485ab0c3e089c0e281d5020200a431a809d001e0a1404f81ff02920a3c14182ff0a0202d449d82df057601a434282a503d107fe2d5804d0c3e0664132865b04b20afc18741498546066402681ab031216ac30f8227038a075404f8381084a18f4114809d001e08dc13b814905bd075615b808901060f9a0a4c1990052003c0ea82fd029211840c681ff049e132213bc1ab013a06241518229038a00a431e85ab009a187c1ff8199051214040288089034604e418a824f09920bf211bc5ab009a187c0cc836f23a624ec90c923f090e0a243b3925d001605f4160818b046d071615184250c7a18d411382290312027400781ab009a16ac1ca8133094a13041cb82830516075413b833b03890e5e014893b05be11a417e42a38b56013430f809d03560a14130839704620ea400b8029072a0a8c40684a50a4e13041e789070c0d0ea6118809d0c3225a21cbc09d044603fc29c845d27160a5414484b106760c9623c80b4854b013413083cc853f0cec05a429b9d360402109c65b09810596311938c813b084c04e4145809a16ac14f8145188604b41488164813b0274142804d0b56098430f938d02e60e5c2948289083a0c94111810084270274142804d0b5609840cc861f02e606240188663054a0f9c0d58285009a16ac130819900d20384153822304260a6c428840c872f0a1402685ab04c2066430f960900620e541c4c08907cd02761c480170a7208a411385ab033212f40ab83810e5e1cb429183ff06de11e41cb85f30b86064c225809d0d560ac204ed1df2082027485c43978e5a11e41c480170a7208a411380290332149c289804d0a2a0e5c9c68123031a19b21cbc199011203b455e83e68713149c02685ab05460e521b2c55d001d0d6e33e8028868f1f8c118411fa2fa46b48cd850f023d02d6916850d01690cde0998394866b0d5491c867b24790bae3ba846c856331c404d80b882b719ec014406f82b600a426082b123a645cc858928700de0362158c46908be309c31b8e5d08062e2a14fc4f709e60e5214dc66d019d08f62e183da842b40f433f903a83ff1a641938d7083c7055c06341b18602223a0d7c1ab045506a62de83da8307078c291884c82b709741e7412186021a42031c16900c6031a08fc303001d033e0ff8028816b0c7400740a5846a16641ed4059874a0c6c1d340358caa29aa007c00f019e0a1417b80350a861b1407e825d035608ac11a860f0c721d1421c848c806b033c252800f014a047c2a08035011e021c05a825d074208d41f3863b00b102d6043808f0a8206640d883e700b30e540ad4035801e047c067823d001e0bdc25280b5014a06a40c1825d03d604840d585cf134626946c58be700b208d4014852d022a187418984d5006a54b208fc0cf05ee129405a8183014a13ac0d480e30a9621ac2ef811f024206ac6c586211b11047e07c8075016a060c05284eb019e1294071854b10d6177c17b81ab035e188408f8bf8835f03e403a80cf094a02d4071818317ee047e1ad8096814b033c1ee809905ee07aa007c0a518f6033c05a81831756047c0078029035e1b146438ed10b0906be06780b5023e2eac007887d022a029463d8919005208540d7400f814a31ec0078183019e047c4af81a90212140c05a929d10da1eec29684e1175625844ae86a11cf2173c199829b022a05ec3a084d528a200d40cf82bf0052) (q (ReplayFast.packedGroup 6 0x6ce180848c834f0abc0074199851a003a0cbc561001d064e42d800e831b153c007418b86d6003a0c1c1cb001d05de2ec800e82eb0c042454173860222aa0b7c197001d05a6508800e82cb277c007415393ae003a0a3c3011d35050e333800e82730c5c007412386025482086cf41001d040e27e800e818b0a9c00740a59376003a050d301001d021618086188107581c007407b9dba003a039d3a7001d01be259800e80db0c04337406b8e62003a034c72d001d016e191800e809f05cc00740318622003a016c273001d007e180833a802f3f7c86c83c121b90056182804e8027004c07f8015006200b200ac01300b603d407d801f002a11e40a44015802603fc02d80fb003e005410087430409005619d801301fe016c11a822b00d2107c0e2854101f6007c01483d9002e0c6423c834f27ba00543a7810d1ea101a600983d90cd9016e02d8013038a03fc07d801f00520f6400b866d08f24f743a780692392402c1e091d880d306ac086405b802603fc1ec800f0cda11e43b6833b00de46fc193801a8063004c0e288190c7a0a5403d40238b5e1be49c1851e803f004c0e280170a82007c40c863d0d8a1afc03d9463079e03ec07f8293052a106c173401f80b606ac02d8023006208c42a08013038a10c430c807b022a06242cf819900520f6400b83cf024605dc00f4031802603d407d818900b6167c0cc854107b2005c1ff82270c6a020c018817d00920a3c03481ab02a608f4144831d03ce0bea034c1ab0b3e00a411e81a90676021487590132456459c0db90908063004c02d822701ea03ec011859f0332150400b85210a36149c0b981790ab606ac1ed85710b82212401880730296050c036405b802603fc009822b046a183c10f811507b23ad430e81c501f603d423c809f00d2028403581330b9e004c01483d9002e35ac52d874f18e24d1c6db824f064e003c17b805b17c501ae00981c507b208ac11a8eb50142027c2cc861d0742173c00b845503fa170ca93866504c601aa050d15b028e165c93b406b805235ac3a7864918e24d1c1a183752276423c78f90e880d3004c07d8479013e03d41ec822b046a3ad42cc801707fe029411e85ad087e02840358fed2016092403440a1a2ca4344120806880d701ac870823f00d101ae1ff8249036e41fc034c139021a10a2011c0ff0025005618b88aa8027004c0148541002a008c034940300d6097405085dd00ad02862a08069085e10b429c802304d60314258847880d71504034842f04d610b402580230b3a0cda034c023002a004c014824d07fe187431d80690b9e03cc27d825d044a0f6c2e19347076a02e485c910f233245dc23e800280d318f40118013005201ac034842107e602840c4825d010a01a400982250a460974135811503120fcc31e802300521464139801e80d318ec0118015002600a412685410856062407984fb04ba013411282b70c7a0ffc9c6800f0206117c2348b8b0c6e309c03485f48207021491c9185227a06fc84a4085801e021419384c90c6e0d7422083b8810b003c2c0806911b221a407483d7014e2c52035c0f90025008e0098023059210b42cc806381f208b2011c541004610bc04280630306085c23640638046117429c8541085e10b41c0801304d604540428eb101e60dbc1fa83f70a2e147400a81f91146018c0358223056242e4887915b0b664a42031c4c1042604a422982bf00c5021617c842c8047004c1ff863d004608a40428479067649542e88258810b004c2a08023085614941128c1f054d008e2a08013002a07e431e8381004605cc07980f902fa0dbc1ff8479022a0ac485c910f02064102035c173054d008e0098189001e0e0431e801503f200a4011811500d602142a9832b0bb617f42308646810b0dbc126825d009a1db40348cb3253a070c43a86a110561eb41a5406b8026062400783810c7a1874126872100d602144bd84af09b6139c57e8f290c4d021600a800f03f20c9c037c02908f20cec0b7406b802a07e40c4800f0c7a1db419383d306ba16dc0fa402387020dbc31e825d0eda003c0148023064e01a404d8d791cb212ac6184069801e0c9c65c4023801e008c37c809b06724e0c31340238bb6026c2e54015802619b400a80f3010900562a0866d07e610ac0268834802700542a0842b07e619b4009401f821207540a0805b18ca01ac653401d8b7a07cc1ed401580260054304804d0456087c00980150c7605e4025818b2c1e0e5200ac30f0859004e034801d0052004c2478015034e18ec19b8022802701a400e8029091e004c026822702c9004e1d0801d05ce228c034822b0046007408a809d030606241d083ff0026007c0288169010e04040c6956103fa0bdc037416980d208ac01183a10052123c31d809d079e0f6c1d788cd003e004c10e82fb0bba49720a9c65b0b7e17c200ec54102fa00742b48173009a0b9a075c209055a082a034c069112e11e2069c12902e9023693791c70d0a49aa034c04d005a11e2011c2bb005207e41d08541091e02342cc82a3053e089c10f811502f2034c1b78383070210840c9830b0202008c162888f056201a4302862881a70aec014848f0b320a8c14f821f02f202340fc83a10a820ffc21581a70a3a18640b480d302020334075960f02a6014418a810d80520bf402d8ba681a7022404882030366) (ReplayFast.packedGroup 6 0x1ac435a90cd0e3e1a4c39994151f4e05040ea40b7833a022445140618c1e0184234801702b6089c02880f1229e41648a389ff2256055c05b90c482af03b403041398ace04e43a5836081e303ec030c01702b6089c03080f1038a1b0407a89ff087a10d40ab83c11fb63f2c3a98ff082af44a482b8753218503c6030801702b6089c307822500a23fd40808ef7229e0f040778353228d018600b815b044e183c11280510b9e01840808ef7229e08b405ec0ef06a5018600b8227038a0c6c07a866d00c102de01d849d0f3501860ad91491ff2432482e803b0585005e113822500a2005c89781c5225a01847f983c1063602f407a81c5225a3fcc89b81a1226a41547758eed21821e0c3ce92f50e32444405b817b2a2d02de242913680c3089400b822700a203ec8974017802e0894028907700c203ec7e64061844a005c0289077038a41d41e08e1900a603d48224017844e183c11280510b9e018400b91ad071a40142d18ca906c21f4c399877904060cba00bc0b7044a0714055801701ea436200bc0ab000a173c1128061038a03c407a801681e3089470c80f51fbd0186113822500c206848da8227044a018412d87330c1e11a402880b7015202ac0ab81910fa61de40df832e816f162c75340618b163c7c02882250c1e11a40ab858b00c203ec86d40618072089c112819d01e202dc8e882d91d4e1f34006933300c106863a4825a80c3018401e9115008600ac087919b0d2e06c41384157a38203c486c4051860a055c02882250c1e089c0d0846920ea44b42c58f1f01da43620d0c051044e183c112830505f211542e7838d083e168c1b0810101de41f48999009028f077c00285d681df0e540a3956906c9014618281570602014418791c480a3097411180ef0602068482d80f91faa175c02880551d8241a20d0c1a1042a162c78f4215834203e411183011fee0f0c30b41a184460c040d080f3218d06862c583011d4e00142eb80f301f23f9a077c2f9060211542e790b508ba162c78f8ea72216001407785d70429055e2e7836f08aa0eec11680f902ae0c041828589077608ec83d41578776162418282f9044a08ec83e8305044e08942c483bb034211542e7815708e1068683f913700720682238c60f08df159c1b0415782ae066c094846c82af055c1d292d488d307941a9c5a306c109ce1a98ea681ef09cc0cf82bf01ed086e2d18c63075207b2014d347005103ae0758028811b0234014405780ae00a2009c0130435063e0c7802883ff07fc014400f8026003a085c0130215119e24780288187004c061443d802610f206ac0d50051025e0098096806b00d4014439180260e42023c013008d0e3e009838e88cb280c0144215842a00a20cdc013033509ee009827a83cb004c0f2425b8026096a231c6a700510ba6174802885c70b8c0144461802616ea0bfc01302fd073e00981ce8033004c00c412f825e00a2040c081005104f609e802888bf004c3cb415d82ba00a20f0c1e10051073600981cc88bb12ec014445b8b6200a2229c01309251126009856c86430c8401444458026549220ac0130829110e44080288883125c014443f80263ae221bc5850051046e08d80288693004c1a440e38026038a219c857005106ee00981ba8863004c5cd436d86da00a2217c759005110b678d802888572d1c0144429ac2200a2212cba70051105e20b80288843296c014441f802611ba20ec4a90051106e0099318881b251c01443ff802657021fed3bf00510fde00993c887eb128401440bd802602f21f9c01307f90fa6328802887cb004c72b43e1969a00a21ecc0132c650f5e9b3802887a7004ca8a4187830e00a21e8c0130ddd020e0098082879b004cafb43cb802657f21e2d1a900510ede3c48028876b54b401443b1971e00a21d7d40b00510ea60099540874f4e1c01443a38026535a1ced53900510e5e9558028872b004c224438b8a7600a21c4d36100510176009805c870f193401443858cae00a21c1c65500510e06340802886eb19dc014436b8c4a00a21b0c0130c7d0d560098b80869f004c727434b8026394219dc01317d90cde0098b12866b004c36543258026308a191c01318410c760098daa8633004c35643178d0600a218ac45b00510c462328028860b1a1401443018cfe00a217cc67900510bc6343802885cf1a2401442df8d1600a2164c5d500510b162e980288583004c64f42bb802615f2159c013170d0ac60098af8855f196401442ad8d1a00a2127c24f00510a9e34780288547004c699429f8026317a14dc01316650a360098d648507004c219427f8026309213ec01317b509cea4f86b7057e0aca09fc543027d049e09380a084cf004c6b342618026255212cc04f01890826104835c848303842bc41a7851e0a0c0d3423f87623c7a11ec0e11145087e1089222843b2ce414b8b8a8413004c10486ac842f12242a280df06c1084e08a815500ea0402105cb0501a22e8a104c01105e508168ba9171082241aa101c1b1020108062a185ee8047008c2c041fd83fa062419f82ff240d07f60c4876683f301340fc82d30356132c26284d283f3013413e80fb01a505163858762801f051400741f586020a6a003c301000d07ce29a800e83cf146400741cb88fe003a0e1c30107ad0086010800e837f0c04afc41b784fe003a05fc0bf001d)))) (q (q (ReplayFast.packedGroup 6 0x1664035860d009e0154013889880ff1ccc011800900da13040dd921d059202640f5406d80da019c0048733186a0624218842d05a236f465b807184ba06ac12d819280db019c00482d70022062457f406780120822032c42b03ad00b607f928480130194016844310d6210c4349351066614dc1b5841d172a26c4680891b06ae141c0b586dd0d260e1c209841906c600ec2c980c10f3a1e6443c87a500120372032c02d088601862158868805b57ac5f195b706fa093c0c48b0309ce00b2011c7330046018416783d700da208a016c3850235008e399806509820dac104833300ce01c40eb873300460b3c016842280e30824199853700fe56d42a4402d8a6e0ccc2a4886d10ca118c35484df249e1b5c03891f101a200b419e407f86d61ccc260806504120ccc033860328ea21a4036d351072d019e399804f050a008c24489e70a7a0f4408580832509019639980230a6e0194104833300da019c3018b070ab1019e399806500da082419980230a6e019c19c888b0312189a036c2090e4201b4354843680db14dc179833303121562033c537059e369c29e813302e20c441048549071621b2032c2cf03c2018623c80610e420c9c0c783b1118223249a8882b00ca0cfc916406588f20b3c17282e107ca49143ae815b06890186030806505ca35f40088be080cb01840328b3905ea3192032c0611a722f8413b805f1ae501861b58333031209dc0328061031211e416782fb0cea49740d39261049a198c0b1817f0b320522032c2e505c22184ae6886926a2340c634406195de2cac3518b3d05ee2c22025c04b0721010e0258043045901560bc817b08350146046815b24cd010618d81ec8047008c2cd804100a207dc1e793ff276617c40a78171091214f42df85c108d60a1409a84d70312052c17f40518522096a011c29104b60974020818903460a4412d824d00a206ec230802303860ccc32386cf0415014602084c10522096c14982ab04d603cc07f828703ce09dc1a6843f04ea06ec230833300ad010636386c90d760a1c14882e505ee1c0c383870900a2096c02082fb0169010621f80f301fe052419f817703c60e3c00e897d0081014614880f904b5010615e82c0807b16841b040338b3218241d485bd0a860d441069526804b08c411a804d025625f4012845b215249d42cf837524ee019c25c8eb521fe1a7421a831b01561e0c02981a90f3207743d2864f0409009611a804d1daa25f409582310742009485b838106ea0dac85990b90b3e16f408282011d6a0c6c1b881a92a4e07c413c82630686172a012c235009a1a7c4be812b0076104445280f501f6443434e878300a61e743ee8793004a180403f40259f7e167c012842722e9009606c855103524a4200ec6130459001607c80fb000900362e78003013a08ac304828f0522574c0e64005a3a642c4002823508ce4a14026838124da4a04049859f0039001600280ed2209001685880052b36454a002d0b123a60134113926d232a3bf411c87a10ff20942001c051002e056c030858b00063c7c00290b12172071485481910f9a4c8c11789ff20d500160018061002e0144002800d038a0092006c051044a089c00b806100060684002858b1e3e42bc3c287cd264608bc0064025844a089c0d08025042201842c5801700063c7c30783f32ad227fc01981910f9a4c8c1178e950272418a019d0a720ca097c3c2402580c2162c00b80031e3e056c028803d0066426484a909d038a424c0c887cd264608bc012403d80c2162c0018f1f044e089412d87470e9a06847618ec5036500ce030858b002e000c78f82270b9e00f416783432986069401987330fa61e9c1e6881105b60a84091403d807a01842c5801700063c7c0288785000a00cc3e6908f264608bc83590a1057205d201ec0610b16000c78f90bb0067000c00b80610b16014478f81a50f9a4c8c1178005004b01b4ab48085020e11e405d8e950e8a1d2c294400d93fe419a002c58b034a1f543ca8f1f02b642b40e290a5008203ec10c8fd68007000c07d8003038a005c030858b02b6173c07a800d000a11ec01283c11952411c3e98ea70ef202a403690ed00660cba012c003000a089407a81c50b9e11ec11381a1059201842c58fc91fc63fac12b87d3004a4c841b886b500671ccc23c4005802e056c0308003038a03d4006858b0636504c0198fc91fc23f7412b80391d4e1f4c05480050ef2044c127806d065100ce2c58ca900661f543ca827300fe0154821400d8b9e3fa487e9107209612040ef4003802e01842c5815b0c1e089402885cf0006040401e825700721f543ca800d04e608b474580bd2065003600b815b044a040430780510b9e0034a08806501de11ba032c98b1d15003600b806102b60894080803d04ae1f4c3d9858b1d4e003401c860f00a2173c20f85a304c20e3c1b0804b092203bc08e9120807b183c02885cf1d6642b405e808a80070184113860f044a01440ce846900ca021c04c808f01da0b242c5861d2092441487d82571d4e06843e987d501520034058910326421e84015803d000642f4422810f0d621a5c87140658c1e11a4030858b044e089430e805101da062482491051db243ec12b8ea703421f343e987d50152001400680b1015a440c99193210f4200f400190bd081e010c05b82c901460ecc1df884500ca) (q (ReplayFast.packedGroup 6 0x3a9c057918e80cf017c84a8411245d0196221805e80c7091412490d280af017c06b83b6809703fc031404780be56148e6403784ba06ac02f8315046a08ac30e800305e100160c4805f000a0dfc295844310d210ac18f403591360b7a002c05f000a11541888333062a0824368835d0c6e04a409b83a5006a0ee41c2842b1136230401b84790bb60dac29b871d0e762c6c35088d5206a061406681110682159c4f283f90cb610ec15f870e806f04a42a1819b00d2173c1ee80f70e220bf430e82e6806b017c002833306ba029c3e588d700d5001602f804706ba139ca84886926a200141ce832c800b017c023835d09ce54244349351006e001418d8643070612b43af4005800a0284023835d0dca00dc0258129006a190c02b80ed0112087c451403580be139ca84886d0f7621a4423852f0706116401a80cd073212d4109819b049a173c219405782520284027854307c6016415f819f01ee1bfc38083a305de072c10b81b7044a0402025c05f000a01a4027804706ba139ca84886d10ca150c236802106fa043435080c50daa000c37a4047800a150c01b804b04121b4402b8491201e4dec3618047009a071416a86e300ca18dc14b83b880cb0f8c10b82bf106a044202bc05f009600dc30a84830a66015c1b68159014e18dc1f687cb063607b446b828080af017c025861509c214cc01b8209025204dc00280a1022a0ee414b842b0c6e1edc42a8155093201d41b780588097017c9e78005006e14bc32f81bd291a028408a8313059e032c0c583930846075c45f81290d42054c0a188bd057e127a002c0570096015c23c800500ca00dc195806d0101015e02f803700ca04a423c80050bb60dac03f86370636016410d9284809711e40028065006e06f4223806d00fe1a6201bc03700ae012c252806580be0024166404b80be00dc27580570096019c03d807304121a84297950907ea21a4032837c80cf00dc02b804b003e49740e2937b00cd012e01b805708da012c9bd86c3026201340e282610186070416585650b3a0fac096846480af0ce430a82e90845012e13280a10672191c30a404780be01d400281e508da4dec19c86150a5e1354a468070806f017c2488371009603ec0768005008e43ec23c922f214602ac3998057006e207a025c04b0eda027c02b846d022a02847c1872702ce01e436293e680f3017c08c811506e214cc24884830c3a18e43a48079071e12541b383f1202a030403b81510f3a06e48fa82f70e6d012e02f8371029a012c33181c5087a03fc21a808308f243fc81680252152472402980ab0f060f4c3cc87a501ba0e1411c927707d6464a041c05f00ae04547c180830c3a4f9c35089190d8a0822041c05f0e66015c19888170f4a053408a8f8302ce02843938119009610f421a81c50cc60dc4299848300f20fc440f90471f9e105c02980dd108210ac06d407980be20ec35c404b80be0dc4248804b204e49b4851807908f211b43998057022a05441559209103e1c3438180af24ce0b2c00183bc80af017c1b88c4d20a621541ae842b0771012e026838f009615942ce85a30b4e0aac0e082cb07d611e402b40818c8601fe02f871d0a6e0dac09483ef064210bc2e788411182104c39d836f0d422814169406d80be04a418d805904360eba035c39d0771019e104805f029a14bc253855880bf019c02f806b0645017e035805f03120d5202fc06b00be029c39387cb11ae0e24146405f80be01ac027834b1f060454201834f051a02040c1831c80d701ac02f806d00fe06f4133407f80da01ac273805f037a4e7c76886f10eb62354ad7875d0db20e0c065833701c6117c94e935d014221a40b581151362026c43e8dbb10cd01b603f806d066e021443e86a101c6017c13f83250a8e008203fc06b00be09fc036833700fe0cec94e886926a2020c0c1408580be09fc0368337253a21a49a881150142020e1ce827c80ff001c0af8071822a0282036c05f019609fa035c05f00d60cdc0c480cb056501ae248806d08be01aa036c05f00da09fc09382b080db4a74434818900fd017e02f806d04ee0cdc13e832314ee0e5a02fc08300da1ccc02f8071053e06f4160405f80ce020c0368277066e017c18e81bd0545020e0c4835508a6129419b929d10d201fe215829a80db01fc033818901060c8c1bc8875105601b2041c2b100ff0624033807f01061bb409e82c080ff01fc041c45300ce4e0caed834e80ff05b403383270e4201fc9f8829d0f8606ac40a824d061a081c115407f80ce1bb409e835480db0ff413e406b83120ac2033c06703120aea033c319066a06f414140239efa008c2a1963f00ce423c036913b00d6483c0f2844507fe07148088671014a486435083330812051c2008189082a1bec2188159186901ae847840700d64862036d1fb044e02fc8c1830323c60a2c14495d280d7165c78f80f521d1019eb1f8f7b027e111413c40238012008c1a482790666071490c40238012008c89d8349211e0ccc90c81c501ea483c87480278b2e3c7a011c1b5035608a41d483e507890026399836b0982008c004806700da3e047bf91fb243e0c9c1e98027009e423c13b8e65079619c41ec920f222e101c1b8817b00aa486498b859901fe0c6c33583c4804f1ccc011800900ce01b4260836b243e47ec19381bb1efe3e040d5807f07ee) (ReplayFast.packedGroup 6 0x6ac5dd400d80be00740008311002600e4006803100520e3c024805100660684021405180be0c441138051239e41dc8e0917d06e60dc40578bb50182076c3cc80e522c10146002805f01aa0c441a1805106e203b45da81ef01d50126002805f062200041c6824f1e4a0142006c00523a648fc9408343001a4862018c0050026000401c83a9003a0e842a287450e92010c026803101be03841ca858d005601140d68425071900c602f801300020c4401c83a90e92010c113804d0c3a04049118031010e09541f6826b13ce04544228bb48087017c00e8311002608ac00190ab24fe452c2ca806f1e3e440201cc6390b4a00ca018c05f0c120c44009801d07420ea42a1803905d610ec1d58031089900e608083a1008600e41154043800634d492b4039808a0a24280401d803a0c240098347003b004c00e8029874200a409281311d76037c12040298a7a02041d08545055609ac0be80a504aa112c26684bf2a0a06ca00ec009000a00a40098081007200741d08545071e010c155826b04aa113c076801b28fa0b1a021c0050052093c000811500be2f84a288bde8053017c0098311003a00048e9907708da017c18891d30b9e1c2c3808029296e0adc537402980be0c441c791c106e210440148c2c8073004c00e83a107b601240d483ab01be03842258031914609aa00ec5990b3e08d2009c05f00120c44000824d0026192c00e85cf04ba06a42cc82ad11424de450d8c370062527a00ec25d0012017c0008bbb00260074325854501e62edc2268a1b098a21a40f48364803b002402f864b06220e5400e8bbb03b209ac07c805d052a0f540458a430c8202ac2638f1f27ad007602f824d0622187416f88a126f2286c5db401380be0c4400080f308a2113c1d683ed07f6004c30e825d04d6045442289310af22ed2009c0f3089e0fe422883ab00020974004805f0a4609ac08a8bbb12622edc1109451176900060008013003a166412e803901e6012201cc013003a00041848038803b0004009801d008611e4018c5bd06f600c2021c01d00260004079844f0a22148c388403981e60442018c2cb04ba4c7a00ec05f0026000400e831101e60a641a0826b061225f42ce830b00ba369c1d1401d80be0004858801d24da25f4114822522a646542cb80af1d4d007600e80130b3a0004079834104d604cc1d1401d8026167400080f304ba0122009c05f0002004c018831101f203cc81b801d220a42c494080ab009a077c8a940318012017c018822d06de0e94063817107c6004c00093cf01e60d041358115008611141a48e6d0666414a009c01300620f8c236403181f20002009c00108da11e407c80f30026007c0c182fa8027017c1889257213e08cc87a82c504f63c7c8a140018002004c018803380be00240028311046a08ac307800307ee006c8e54031800208d41158003002600e4018806f00be08d431c83110456000c08081e50092452c855823f220100c602f8001046a08ac0018013007200cc3a28543062218741d0806f020201d404780870a0201e432582f111362284074883f07924cd401840798a8a020496e845109a200ac08783ab0aad01be070878f113e0282019c05f062208d41d0928117a601cc01981b1089d00e602f8005062208d430e83a10d42068412d835f247e474c858928124ba0d0c01c803324324a1c3838915079e45cc0fd8181206d004e1d0801302020d0404480910a2201b61fd83e680d708d41d0847905d6127c069846c8027000400582350456183c1d080ed01be03840d8822d009e0fdc4518f82801708d4115860f0742151400984690436040406f80e100da15e41ff4001809a0024002805f00020e842a2826f055609ac12a800b00820d040768059045a04a42cf8243035a0b1c00d8145075204aa005c05f279e00041358255055609bc1d08545062206ac03780a1058e01140058101019a52543e380e9113a21a422182fd238241dc1e0806a80df017c004831100de0dc465f8f07196501be004800500364702024c58f07b50006002805f009205e4147806f062e0d6c0008343019201ec20391fd00f2483203dd08500f24232000c05f02f2000404a8079244a101c848406f80be01241888179074201ec83a91b7081601bc8e2407b80be0124188817907421014203907b20e601be03c82e302220fec11e404980be001402491d303a60d0c14792188093019c11385a502f605e402483a10a8a01ec03f84790e8a020429483fb047a114475d83ab021e007c0374081898a058203fc479044e0634913918b05120a9203dc54502f205ec033807b00f2489c0028343051e47fa03cc5a50752089c03c407b844e16947a2841b237201e600f828902d1019e023800500be019c1a1828f0191019e0338000808f011c83b406d8a860aac0d980a080d71044153403184220f9a004c0090e661db2016c0e12bbd00263998479000a00b4399800906c2182c19383d3079a05dc12c402d80be001403582a1064e0dac01290b701fe03cc07c897d221a40fc026878324c245640e0879d1e3e00c4400855504da47ba004c05f00d600241b5856700da4a44002805f001201b4193802d0b3e166c0f9402d80be00941b5928b05f200b2036c5990b42094a035c05f000a0c9c1b5873305f649841e983cd009e05bc85085830b32169492f91450006))) (q (ReplayFast.packedGroup 6 0x3c009806d00ea020404688fd022a1a8415582cb0c3a024c028850506ce01bcb0980c10f3a06e403b839f078d004e0088013195900560088bb7000a00444a58017184e1034469884b00fe005200bc0111296000407d8012802b0264009c00904ba2ca401787a90392127a008c00b0022019443585df10d24d4402180050c8e139c035812f27321c9c46592b50da6004c08a807b117e130c02f86a1059e30a40518bb28027002c002806510d24d441ce812f0086191c5ee8001038a002c0048f83000a019443493512636192c09785430086191c07f80fb0742004ca3e8501038e1ea2009cbb301fe0e8407d826b005a0054266401180160194434935100860014323800f073a2f7a007c0cb001100160048005030611b2002c0090306002400581030c3a01cc35080a1022a013c034800d001e001400884e70882000c06240119afa30d41c2842b00690016005800900ba13b4002400f8056003c0448d7d10fa583c6bb400f97c22f8c005805d1125003622a80430092000461380111cb9002e0058189001a2c0c0078afb00922bfc035854910de227457782af006e2baa007c00108aa002c0c4800d16062bbc21488d50e6a2bfa006c009001606243768aff0086003457d8001038a4dec57e947510d24d445778385073a0fa43ae804f0db21b743928f83022a010ca3a886b0bbe136c035800b0312242c4849053093601e42b19321009500360c4800b013a2bba005c189001a002c032886907c22cd4000831b0012150c0058043001a33e405281150026022459e800f00f64dec59b4013801a002c032886901fe00041f08b34801b002c03080648017062400484311672002c0068b8b0002071400f937b172200040e2802b063601d4588825d236d0036005816d1672012404184b5096e0252005c00b00020872005c009086207149bd8b91009e3e0c08a8b39043a10ac18d88550101002600580ff001603ec23c800900160714006806b0032009459282ec8017002c00e80010016006401480910115003600e800b801a1874005802b0032011400981c5009a0704103801707360abc06b824a8027003430e801308f2023a009c00d0c3a004a006c00b0056015c0068013002f00640228001008e0974020401381fe02b2006c00b0056015c00c800d0a8a00040e28013013603fc0c48663007a08ac0e785a50c1217b402a8f07006601d486c917b048e471a009c02b0032011403584e310de227416f83b50016015c006864b0056005c00081c50a8a0f4c00c80ff0312198c07d822b039e2c942f680630b4a08dc26080e700aa12fc04b81d0801b0064174803880170064022801300d6138c437889d0062003430e801b00150036000802b038a0624006825d0cc600c401e81ae80630034017c25d1149006600c805f015203fc07980f908f242c48828617206d00660048189015a187402f80a90032173c153889b114203a49bc8065002600e4018813716ce007200cc0ad007e071407a80fb007a08ac0e7860900321694057803b1d3e411483a8fcd20da01540598363005e014c0ca80b1209a1f9c97a87930eee16e408b807c807700fc07a80fb015a071401e81cf0c1202bc115803b21c2437c7ef90d30982268409481f9219500ee056803f038a03d407d803d039e1824055803b0f324c440588479230102c62fd8757060e083c8b189b9024246f201dc0ab0f06030401d9002815f45fc86e9079200e0ad48eb403d8c1e089c00b83f7007a437483c823f226100fe056805f0152474c260803f0c1e005c1fb91ca807f1bb47a38f4507a61124115804d0b4a470402a811f222a0a2c01f91d0808f08d40268046815b11e401240a98086012401c405f86360002011c02300bd0096012805e800b04ec00240a387be017a003c0070009006e0ae800480130014004801a813b39ec02f409b80120d2204ac87100bd024e20b805e81230024210408f92fa017a046c4dd00bd022e22b805e81134f3c02f403f801200fa042cf110009020e0c3805e8023004402f4081989a017a03fc3a700bd01eea28805e80f30ddc02f407586e2017a037c3f100bd01b6299805e80d714bc02f40678686001202ec2d700090166168800480a3104c02f404b80121aba024c31500bd0116188805e80870ccc02f4041801232aa01cc0091cbd00ce0048e66806300245ce402b849e0012014c0091ae100760048d7e8027002461b400d80122eea005c009185500060048001001a002c12e8bba801b0074005800d074a004c0cd817101e60d04135805d07fe0762009c00b01e6004a00ec00b01e6002c006804b0027002c12e800d06d20a62005c009001a000400e80290016004a014c01d074200340008543001600a404c8089012203b42808341022a0fec2bc802b021e01ac5e986a1176e21f45da4029803a08d411583a10202037c070878f1146028200ec3a1001a00742a1827b00520404116805901be03842cf8129114609ac2808041035a4cb2014c543001a011404480ed00da0d0200ec009001a00040268013802602645dd401380be0024002800d000230dc199822d00b2051400d91d2801b017c00480050622004c00e800d019e08c411a804d00520e340fa80670142006a014c0130002003411a80450062150c014403180be0c44009800d046a01341d0806704d6095428040298012) (q (ReplayFast.packedGroup 3 0x32007c00b000a0004167805902120036004825d0742150c14286c501fa06ac1ac802f045618e431987450dc610e496e88a3010e18bc0b98164800b0034000800505f60024000800f00d200840cc80a0801f11b400081fd04ba46fa002c189000a0714236800101ea027c033802305fe00242a1846d0002008c0d5800f05520cfc1498020801f428487c9145004e4952002c46d00020bec92e4001801606240048005002a029c3e3889d002200040ff825d005e06ac1d0861d05ba08ac2f180030172003417840018012002c0028015014e1f143dd883d0f86177c421881502da04dc000805f08aa13ac07f80fb0742) (ReplayFast.packedGroup 2 0x50002001c001800d176e4eb408440038012001c0078005000201a402780a103320bec0a98073032e016c0018269044a0044015800b1a7100468d0870d2375002e4738be0800f002c004806509ce21b43dd8011000e01c40424011800a0004084800d85ee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36851 : (runProg 6 (evenMask 217) (s36851,get4 s36851 0) p36851).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1958 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4273 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4277 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4341 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4485 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 39] [40] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6209 := (m.poolC false [9, 39] [40] 0 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6408 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h20 h22 h31 h63 h64 h70 h78 h79 h80 h87 h90 h94 h112 h120 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s36851 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3557,Z6812,(R u1 Z3 1)⟩,⟨Z1038,(R Z4680 u120 120),(R Z7744 u31 31),Z1038⟩,⟨Z1947,(R Z5266 u79 79),Z1947,Z1947⟩,⟨(R u49 Z2688 49),(R Z5764 u120 120),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z165 u20 20),Z3793,(R (R Z6983 u70 70) u94 94),(R Z165 u20 20)⟩,⟨Z1306,(R (R Z4820 u8 8) u87 87),(R Z7836 u64 64),Z1306⟩,⟨Z2102,(R (R Z5368 u20 20) u112 112),Z2102,Z2102⟩,⟨Z2853,Z5992,Z2853,Z2853⟩⟩,⟨⟨(R Z402 u70 70),(R (R Z4036 u8 8) u120 120),Z7158,(R Z402 u70 70)⟩,⟨Z1466,(R (R Z4933 u79 79) u120 120),Z1466,Z1466⟩,⟨(R u45 Z2301 45),(R Z5470 u22 22),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3089,(R Z6348 u64 64),Z3089,Z3089⟩⟩,⟨⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R Z4343 u22 22),(R Z7577 u64 64),(R (R (R Z747 u16 16) u31 31) u47 47)⟩,⟨Z1768,(R Z5031 u112 112),Z1768,Z1768⟩,⟨(R u113 Z2521 113),(R (R Z5581 u87 87) u120 120),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3326,(R Z6568 u64 64),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3613,(R Z6857 u31 31),(R u65 Z27 65)⟩,⟨(R Z1094 u87 87),(R (R Z4737 u8 8) u87 87),(R Z7767 u64 64),(R Z1094 u87 87)⟩,⟨Z1975,(R (R Z5287 u79 79) u112 112),Z1975,Z1975⟩,⟨Z2737,(R Z5791 u112 112),Z2737,Z2737⟩⟩,⟨⟨Z190,Z3831,(R (R (R Z7015 u31 31) u64 64) u70 70),Z190⟩,⟨Z1360,(R Z4851 u8 8),Z1360,Z1360⟩,⟨Z2202,(R (R Z5393 u20 20) u120 120),Z2202,Z2202⟩,⟨Z2946,(R Z6058 u70 70),Z2946,Z2946⟩⟩,⟨⟨(R u90 Z488 90),(R Z4102 u112 112),Z7280,(R u90 Z488 90)⟩,⟨(R Z1515 u94 94),(R Z4960 u22 22),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 Z2324 109),(R (R Z5495 u22 22) u120 120),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u45 Z3115 45),Z6410,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z883,(R Z4412 u87 87),(R Z7644 u31 31),Z883⟩,⟨(R u43 Z1801 43),(R Z5052 u120 120),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2553 113),Z5670,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3378,(R Z6620 u31 31),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3671,(R Z6882 u64 64),(R u1 Z45 1)⟩,⟨Z1158,(R (R Z4776 u8 8) u79 79),(R Z7787 u94 94),Z1158⟩,⟨(R Z2021 u47 47),(R (R Z5315 u20 20) u22 22),(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨(R Z2782 u120 120),(R Z5812 u120 120),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R (R (R Z268 u8 8) u14 14) u22 22),Z3873,Z7070,(R (R (R Z268 u8 8) u14 14) u22 22)⟩,⟨Z1399,(R (R Z4872 u8 8) u120 120),Z1399,Z1399⟩,⟨(R u107 Z2229 107),(R (R Z5419 u22 22) u87 87),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2983,(R Z6096 u70 70),Z2983,Z2983⟩⟩,⟨⟨(R u43 Z531 43),(R Z4216 u79 79),(R (R Z7460 u64 64) u94 94),(R u43 Z531 43)⟩,⟨Z1625,Z4991,Z1625,Z1625⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (R Z5537 u87 87) u112 112),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R Z3182 u64 64),(R Z6464 u31 31),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z959 u20 20),Z4544,Z7667,(R Z959 u20 20)⟩,⟨Z1853,(R (R Z5211 u22 22) u79 79),Z1853,Z1853⟩,⟨(R u113 Z2604 113),(R Z5702 u120 120),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3460,(R Z6706 u64 64),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3733,(R (R Z6950 u70 70) u94 94),(R u65 Z115 65)⟩,⟨(R (R Z1249 u87 87) u120 120),(R (R Z4796 u8 8) u20 20),(R (R Z7814 u31 31) u64 64),(R (R Z1249 u87 87) u120 120)⟩,⟨Z2057,(R (R Z5333 u20 20) u87 87),Z2057,Z2057⟩,⟨(R u63 Z2805 63),(R Z5847 u120 120),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z333,(R (R Z3983 u8 8) u79 79),(R Z7117 u64 64),Z333⟩,⟨(R u90 Z1441 90),(R (R Z4895 u8 8) u112 112),(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R u43 Z2246 43),(R Z5448 u22 22),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u43 Z3019 43),Z6182,(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨(R u80 Z604 80),(R Z4271 u20 20),Z7506,(R u80 Z604 80)⟩,⟨Z1678,Z5010,Z1678,Z1678⟩,⟨(R u49 Z2502 49),(R Z5557 u87 87),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3303,Z6526,Z3303,Z3303⟩⟩,⟨⟨Z1021,(R Z4608 u120 120),(R Z7687 u64 64),Z1021⟩,⟨Z1884,(R (R (R Z5230 u79 79) u87 87) u112 112),Z1884,Z1884⟩,⟨Z2662,(R Z5727 u112 112),Z2662,Z2662⟩,⟨Z3506,(R Z6739 u94 94),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3575,Z6826,(R u1 Z10 1)⟩,⟨(R Z1063 u22 22),(R (R Z4693 u112 112) u120 120),Z7748,(R Z1063 u22 22)⟩,⟨Z1958,(R Z5271 u79 79),Z1958,Z1958⟩,⟨(R u113 Z2708 113),Z5772,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z174,Z3799,(R Z6995 u70 70),Z174⟩,⟨(R u90 Z1341 90),(R (R Z4824 u8 8) u87 87),Z7843,(R u90 Z1341 90)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5374 u20 20),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2862 u64 64),Z6005,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4053 u79 79),(R Z7166 u64 64),(R u1 Z420 1)⟩,⟨Z1475,(R (R Z4938 u20 20) u87 87),Z1475,Z1475⟩,⟨(R u45 Z2311 45),(R (R Z5477 u22 22) u120 120),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3094,Z6358,Z3094,Z3094⟩⟩,⟨⟨(R u80 (R u78 Z814 78) 80),(R (R Z4355 u22 22) u120 120),(R (R Z7604 u64 64) u94 94),(R u80 (R u78 Z814 78) 80)⟩,⟨Z1772,Z5036,Z1772,Z1772⟩,⟨(R u49 Z2525 49),Z5655,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3337,(R Z6582 u94 94),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3618,Z6864,(R u65 Z32 65)⟩,⟨Z1134,(R Z4745 u8 8),(R (R Z7772 u31 31) u94 94),Z1134⟩,⟨Z1986,(R Z5295 u79 79),Z1986,Z1986⟩,⟨(R Z2756 u22 22),(R Z5797 u112 112),(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨Z194,Z3845,(R (R Z7021 u64 64) u70 70),Z194⟩,⟨(R Z1381 u31 31),(R Z4856 u8 8),(R Z1381 u31 31),(R Z1381 u31 31)⟩,⟨Z2206,(R (R Z5399 u20 20) u120 120),Z2206,Z2206⟩,⟨Z2958,(R (R Z6066 u70 70) u94 94),Z2958,Z2958⟩⟩,⟨⟨(R u78 Z498 78),(R Z4108 u120 120),Z7404,(R u78 Z498 78)⟩,⟨(R (R (R Z1540 u14 14) u22 22) u26 26),(R Z4964 u22 22),(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R (R Z1540 u14 14) u22 22) u26 26)⟩,⟨(R u109 Z2328 109),(R (R Z5501 u22 22) u112 112),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u109 Z3137 109),Z6422,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R (R Z908 u22 22) u26 26),Z4476,(R Z7651 u64 64),(R (R Z908 u22 22) u26 26)⟩,⟨(R u107 Z1819 107),(R (R Z5196 u20 20) u79 79),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2557 113),Z5678,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3385,Z6630,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3683,(R Z6895 u70 70),(R u65 Z69 65)⟩,⟨Z1167,(R (R Z4781 u8 8) u79 79),(R Z7792 u94 94),Z1167⟩,⟨Z2038,(R (R Z5319 u20 20) u22 22),Z2038,Z2038⟩,⟨(R Z2786 u120 120),(R Z5824 u120 120),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z3879,Z7079,(R (R Z272 u14 14) u22 22)⟩,⟨Z1409,(R Z4877 u8 8),Z1409,Z1409⟩,⟨(R u107 Z2234 107),(R (R Z5423 u22 22) u87 87),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u90 Z2988 90),Z6118,(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4232 u79 79),Z7471,(R u107 Z554 107)⟩,⟨(R (R (R Z1649 u16 16) u31 31) u64 64),(R Z4997 u112 112),(R (R (R Z1649 u16 16) u31 31) u64 64),(R (R (R Z1649 u16 16) u31 31) u64 64)⟩,⟨(R (R Z2457 u16 16) u47 47),(R Z5543 u87 87),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,⟨Z3195,Z6478,Z3195,Z3195⟩⟩,⟨⟨Z971,(R Z4570 u112 112),(R Z7672 u64 64),Z971⟩,⟨Z1862,(R (R Z5215 u22 22) u79 79),Z1862,Z1862⟩,⟨(R u113 Z2616 113),Z5709,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3465,(R Z6713 u70 70),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3758,(R Z6955 u70 70),(R u65 Z125 65)⟩,⟨Z1254,(R (R Z4802 u8 8) u22 22),Z7819,Z1254⟩,⟨Z2066,(R (R Z5337 u20 20) u87 87),Z2066,Z2066⟩,⟨(R (R (R Z2835 u87 87) u120 120) u127 127),(R Z5857 u120 120),(R (R (R Z2835 u87 87) u120 120) u127 127),(R (R (R Z2835 u87 87) u120 120) u127 127)⟩⟩,⟨⟨(R (R Z351 u79 79) u87 87),(R Z4003 u8 8),(R Z7136 u64 64),(R (R Z351 u79 79) u87 87)⟩,⟨Z1447,(R Z4901 u8 8),Z1447,Z1447⟩,⟨(R u43 Z2250 43),(R Z5452 u22 22),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u107 Z3041 107),Z6298,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u45 Z631 45),(R (R Z4300 u20 20) u120 120),(R Z7534 u94 94),(R u45 Z631 45)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5015,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2508 113),(R Z5566 u87 87),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R (R (R Z3314 u112 112) u120 120) u127 127),(R Z6540 u31 31),(R (R (R Z3314 u112 112) u120 120) u127 127),(R (R (R Z3314 u112 112) u120 120) u127 127)⟩⟩,⟨⟨Z1026,(R Z4632 u112 112),(R (R Z7711 u31 31) u64 64),Z1026⟩,⟨Z1888,(R Z5248 u79 79),Z1888,Z1888⟩,⟨Z2669,Z5741,Z2669,Z2669⟩,⟨Z3522,Z6745,Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3585,(R Z6847 u64 64),(R u1 Z18 1)⟩,⟨Z1076,(R Z4701 u112 112),Z7754,Z1076⟩,⟨Z1962,(R Z5275 u79 79),Z1962,Z1962⟩,⟨(R u113 Z2718 113),Z5777,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z180,Z3814,(R (R (R Z7001 u31 31) u70 70) u94 94),Z180⟩,⟨(R u90 Z1348 90),(R Z4841 u8 8),(R Z7850 u64 64),(R u90 Z1348 90)⟩,⟨Z2155,(R (R Z5378 u20 20) u120 120),Z2155,Z2155⟩,⟨Z2893,(R Z6036 u70 70),Z2893,Z2893⟩⟩,⟨⟨(R u65 Z449 65),Z4079,Z7190,(R u65 Z449 65)⟩,⟨Z1503,(R (R Z4947 u20 20) u112 112),Z1503,Z1503⟩,⟨(R u109 Z2315 109),(R (R Z5483 u22 22) u112 112),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3100,(R Z6368 u94 94),Z3100,Z3100⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4384 u87 87),Z7612,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1779,(R Z5042 u112 112),Z1779,Z1779⟩,⟨(R u49 Z2529 49),Z5661,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3352,(R Z6592 u94 94),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3633,Z6870,(R u1 Z37 1)⟩,⟨(R (R Z1145 u70 70) u94 94),(R Z4749 u8 8),(R Z7777 u94 94),(R (R Z1145 u70 70) u94 94)⟩,⟨(R Z1994 u70 70),(R Z5301 u79 79),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨Z2768,(R Z5802 u112 112),Z2768,Z2768⟩⟩,⟨⟨(R u1 Z201 1),Z3858,(R (R Z7026 u64 64) u70 70),(R u1 Z201 1)⟩,⟨(R Z1385 u31 31),(R (R Z4863 u8 8) u112 112),(R Z1385 u31 31),(R Z1385 u31 31)⟩,⟨(R u43 Z2218 43),(R Z5405 u20 20),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R Z2970 u26 26),(R Z6076 u70 70),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R u78 Z503 78),(R (R Z4190 u20 20) u79 79),Z7429,(R u78 Z503 78)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),(R Z4970 u87 87),(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨(R u45 Z2332 45),(R Z5523 u87 87),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u109 Z3151 109),Z6438,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u90 Z924 90),(R Z4497 u120 120),(R Z7656 u94 94),(R u90 Z924 90)⟩,⟨Z1837,(R (R Z5200 u20 20) u79 79),Z1837,Z1837⟩,⟨(R u49 Z2577 49),Z5687,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3415,Z6654,Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z88,Z3690,(R Z6910 u70 70),Z88⟩,⟨(R (R (R Z1222 u8 8) u20 20) u22 22),(R (R Z4787 u8 8) u20 20),(R Z7797 u31 31),(R (R (R Z1222 u8 8) u20 20) u22 22)⟩,⟨Z2047,(R (R (R Z5323 u20 20) u22 22) u120 120),Z2047,Z2047⟩,⟨Z2793,(R Z5830 u112 112),Z2793,Z2793⟩⟩,⟨⟨Z315,Z3883,(R Z7094 u64 64),Z315⟩,⟨Z1419,(R Z4881 u8 8),Z1419,Z1419⟩,⟨(R u107 Z2238 107),(R (R (R Z5427 u22 22) u87 87) u120 120),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2993,Z6132,Z2993,Z2993⟩⟩,⟨⟨Z579,(R (R Z4240 u79 79) u120 120),Z7477,Z579⟩,⟨(R u80 Z1659 80),Z5002,(R u80 Z1659 80),(R u80 Z1659 80)⟩,⟨(R u49 Z2490 49),(R (R Z5547 u87 87) u120 120),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3207 u94 94),(R Z6490 u64 64),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨(R Z985 u87 87),(R Z4575 u120 120),Z7676,(R Z985 u87 87)⟩,⟨Z1875,(R (R Z5219 u22 22) u79 79),Z1875,Z1875⟩,⟨Z2634,(R Z5713 u120 120),Z2634,Z2634⟩,⟨Z3491,(R Z6725 u70 70),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3762,(R Z6972 u70 70),(R u65 Z130 65)⟩,⟨(R Z1279 u26 26),(R (R Z4806 u8 8) u22 22),Z7825,(R Z1279 u26 26)⟩,⟨Z2076,(R Z5357 u20 20),Z2076,Z2076⟩,⟨(R (R Z2839 u87 87) u127 127),(R (R Z5864 u112 112) u120 120),(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨Z386,(R Z4024 u8 8),(R Z7142 u94 94),Z386⟩,⟨(R u90 Z1451 90),(R Z4925 u79 79),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u107 Z2271 107),(R (R Z5460 u22 22) u120 120),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3056,Z6312,Z3056,Z3056⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4321 u22 22),(R Z7551 u64 64),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1742,Z5019,Z1742,Z1742⟩,⟨(R u113 Z2512 113),(R Z5570 u87 87),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3318,Z6550,Z3318,Z3318⟩⟩,⟨⟨Z1030,(R Z4656 u112 112),(R Z7732 u64 64),Z1030⟩,⟨(R u45 Z1899 45),(R Z5256 u79 79),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R Z2676 u120 120),(R Z5747 u120 120),(R Z2676 u120 120),(R Z2676 u120 120)⟩,⟨Z3543,Z6779,Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3599,(R Z6851 u94 94),(R u65 Z22 65)⟩,⟨(R Z1089 u87 87),(R Z4716 u120 120),(R Z7758 u64 64),(R Z1089 u87 87)⟩,⟨Z1967,(R (R Z5281 u79 79) u120 120),Z1967,Z1967⟩,⟨(R u113 Z2726 113),(R Z5783 u120 120),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z186,Z3825,(R (R Z7006 u70 70) u94 94),Z186⟩,⟨(R (R u90 Z1355 90) u94 94),(R Z4846 u8 8),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨Z2177,(R (R Z5385 u20 20) u112 112),Z2177,Z2177⟩,⟨Z2916,(R Z6050 u70 70),Z2916,Z2916⟩⟩,⟨⟨Z474,Z4096,(R Z7259 u94 94),Z474⟩,⟨Z1507,(R Z4955 u22 22),Z1507,Z1507⟩,⟨(R u109 Z2320 109),(R (R Z5489 u22 22) u112 112),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3104,Z6386,Z3104,Z3104⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4398 u87 87),(R Z7631 u64 64),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1784,(R (R Z5047 u112 112) u120 120),Z1784,Z1784⟩,⟨(R u113 Z2549 113),Z5666,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3372,(R (R Z6598 u64 64) u94 94),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3641,Z6874,(R u1 Z41 1)⟩,⟨Z1151,(R (R Z4772 u8 8) u79 79),(R Z7782 u94 94),Z1151⟩,⟨Z2009,(R (R Z5307 u79 79) u120 120),Z2009,Z2009⟩,⟨Z2778,(R (R Z5807 u112 112) u120 120),Z2778,Z2778⟩⟩,⟨⟨(R u65 Z233 65),Z3863,(R (R Z7035 u64 64) u70 70),(R u65 Z233 65)⟩,⟨Z1391,(R Z4868 u8 8),Z1391,Z1391⟩,⟨(R (R u43 Z2225 43) u47 47),(R (R Z5410 u20 20) u112 112),(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨Z2975,(R Z6084 u70 70),Z2975,Z2975⟩⟩,⟨⟨(R u43 Z521 43),(R Z4206 u79 79),(R Z7445 u31 31),(R u43 Z521 43)⟩,⟨(R (R Z1621 u79 79) u127 127),(R (R Z4974 u87 87) u112 112),(R (R Z1621 u79 79) u127 127),(R (R Z1621 u79 79) u127 127)⟩,⟨(R u109 Z2360 109),(R (R Z5527 u87 87) u112 112),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3177,Z6452,Z3177,Z3177⟩⟩,⟨⟨Z936,Z4528,(R Z7661 u31 31),Z936⟩,⟨Z1847,(R (R (R Z5204 u20 20) u79 79) u120 120),Z1847,Z1847⟩,⟨(R u49 Z2590 49),Z5695,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3433,Z6690,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3712,(R Z6940 u70 70),(R u1 Z100 1)⟩,⟨(R (R (R Z1227 u8 8) u20 20) u22 22),(R (R Z4792 u8 8) u20 20),(R Z7804 u31 31),(R (R (R Z1227 u8 8) u20 20) u22 22)⟩,⟨Z2051,(R (R Z5329 u20 20) u87 87),Z2051,Z2051⟩,⟨Z2797,Z5841,Z2797,Z2797⟩⟩,⟨⟨(R Z321 u8 8),Z3962,Z7111,(R Z321 u8 8)⟩,⟨(R (R Z1434 u20 20) u26 26),(R (R Z4890 u8 8) u120 120),(R (R Z1434 u20 20) u26 26),(R (R Z1434 u20 20) u26 26)⟩,⟨Z2242,(R Z5444 u22 22),Z2242,Z2242⟩,⟨(R u63 (R u43 Z3011 43) 63),Z6145,(R u63 (R u43 Z3011 43) 63),(R u63 (R u43 Z3011 43) 63)⟩⟩,⟨⟨Z589,(R (R Z4254 u20 20) u22 22),(R Z7485 u64 64),Z589⟩,⟨Z1669,Z5006,Z1669,Z1669⟩,⟨(R u49 Z2495 49),(R Z5553 u87 87),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R (R u63 (R Z3232 u47 47) 63) u64 64),(R Z6504 u31 31),(R (R u63 (R Z3232 u47 47) 63) u64 64),(R (R u63 (R Z3232 u47 47) 63) u64 64)⟩⟩,⟨⟨Z1017,Z4592,(R Z7681 u64 64),Z1017⟩,⟨Z1879,(R (R Z5226 u79 79) u87 87),Z1879,Z1879⟩,⟨(R Z2651 u20 20),(R Z5720 u112 112),(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3498,(R (R Z6730 u64 64) u70 70),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z156,Z3769,(R Z6977 u70 70),Z156⟩,⟨(R u90 Z1286 90),(R (R Z4810 u8 8) u22 22),(R Z7832 u64 64),(R u90 Z1286 90)⟩,⟨(R (R Z2096 u112 112) u120 120),(R Z5363 u20 20),(R (R Z2096 u112 112) u120 120),(R (R Z2096 u112 112) u120 120)⟩,⟨Z2846,Z5972,Z2846,Z2846⟩⟩,⟨⟨(R u80 Z396 80),(R (R Z4030 u8 8) u112 112),(R (R Z7151 u31 31) u64 64),(R u80 Z396 80)⟩,⟨(R u90 Z1455 90),(R Z4929 u79 79),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u107 Z2278 107),(R Z5466 u22 22),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R Z3077 u64 64),Z6328,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u80 (R u78 Z698 78) 80),(R Z4331 u22 22),Z7568,(R u80 (R u78 Z698 78) 80)⟩,⟨Z1749,(R Z5025 u120 120),Z1749,Z1749⟩,⟨(R u113 Z2516 113),(R Z5575 u87 87),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3322,Z6562,Z3322,Z3322⟩⟩,⟨⟨Z1034,(R Z4673 u112 112),(R Z7737 u94 94),Z1034⟩,⟨(R u109 Z1930 109),(R Z5262 u79 79),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2680 u120 120),(R Z5756 u112 112),(R Z2680 u120 120),(R Z2680 u120 120)⟩,⟨Z3550,Z6790,Z3550,Z3550⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3559,Z6822,(R u1 Z4 1)⟩,⟨Z1040,Z4682,(R Z7745 u31 31),Z1040⟩,⟨Z1950,(R Z5268 u79 79),Z1950,Z1950⟩,⟨(R u49 Z2694 49),Z5766,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R (R Z166 u8 8) u20 20),Z3794,(R Z6987 u70 70),(R (R Z166 u8 8) u20 20)⟩,⟨(R u90 Z1335 90),(R (R (R Z4821 u8 8) u87 87) u112 112),Z7837,(R u90 Z1335 90)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5369 u20 20) u120 120),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2856,(R Z5994 u94 94),Z2856,Z2856⟩⟩,⟨⟨Z406,(R Z4039 u8 8),Z7161,Z406⟩,⟨Z1471,(R Z4934 u79 79),Z1471,Z1471⟩,⟨(R u45 Z2308 45),(R Z5471 u22 22),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3091,Z6350,Z3091,Z3091⟩⟩,⟨⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R Z4344 u22 22),(R Z7596 u64 64),(R (R (R Z748 u16 16) u31 31) u47 47)⟩,⟨Z1769,(R Z5032 u120 120),Z1769,Z1769⟩,⟨Z2522,(R Z5584 u87 87),Z2522,Z2522⟩,⟨Z3328,(R (R Z6572 u31 31) u94 94),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3614,(R Z6858 u31 31),(R u65 Z28 65)⟩,⟨Z1122,(R Z4739 u8 8),(R Z7768 u64 64),Z1122⟩,⟨Z1980,(R Z5289 u79 79),Z1980,Z1980⟩,⟨Z2742,(R Z5792 u120 120),Z2742,Z2742⟩⟩,⟨⟨Z191,Z3837,(R Z7016 u70 70),Z191⟩,⟨Z1362,(R Z4853 u8 8),Z1362,Z1362⟩,⟨Z2203,(R Z5394 u20 20),Z2203,Z2203⟩,⟨Z2947,(R Z6060 u70 70),Z2947,Z2947⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R Z4103 u112 112),Z7281,(R u90 (R u78 Z491 78) 90)⟩,⟨(R Z1516 u94 94),(R (R Z4961 u22 22) u112 112),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 Z2325 109),(R Z5496 u22 22),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u63 (R u45 Z3117 45) 63),(R Z6414 u94 94),(R u63 (R u45 Z3117 45) 63),(R u63 (R u45 Z3117 45) 63)⟩⟩,⟨⟨(R (R (R Z904 u20 20) u22 22) u26 26),Z4469,Z7646,(R (R (R Z904 u20 20) u22 22) u26 26)⟩,⟨Z1807,Z5054,Z1807,Z1807⟩,⟨(R u113 Z2554 113),Z5673,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3380,(R Z6624 u31 31),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3672,(R Z6887 u70 70),(R u65 Z63 65)⟩,⟨Z1160,(R (R Z4778 u8 8) u79 79),(R Z7788 u94 94),Z1160⟩,⟨(R Z2022 u47 47),(R (R Z5316 u20 20) u22 22),(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨(R Z2783 u120 120),Z5814,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z3874,Z7075,(R (R Z269 u8 8) u14 14)⟩,⟨Z1403,(R Z4873 u8 8),Z1403,Z1403⟩,⟨(R u107 Z2230 107),(R (R Z5420 u22 22) u87 87),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2984,(R (R Z6098 u64 64) u70 70),Z2984,Z2984⟩⟩,⟨⟨(R u107 Z542 107),(R Z4220 u79 79),(R Z7462 u31 31),(R u107 Z542 107)⟩,⟨Z1636,Z4992,Z1636,Z1636⟩,⟨(R u109 (R u78 Z2365 78) 109),(R Z5539 u87 87),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨(R Z3184 u64 64),Z6466,(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨(R Z960 u20 20),Z4556,Z7668,(R Z960 u20 20)⟩,⟨Z1856,(R (R Z5212 u22 22) u79 79),Z1856,Z1856⟩,⟨(R u113 Z2605 113),(R Z5703 u120 120),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3462,(R Z6708 u64 64),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3735,(R (R Z6951 u31 31) u70 70),(R u65 Z116 65)⟩,⟨(R (R Z1250 u87 87) u120 120),(R (R Z4797 u8 8) u20 20),(R (R Z7816 u31 31) u64 64),(R (R Z1250 u87 87) u120 120)⟩,⟨Z2060,(R (R Z5334 u20 20) u87 87),Z2060,Z2060⟩,⟨(R u63 Z2807 63),(R (R Z5853 u112 112) u120 120),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R (R Z347 u79 79) u87 87),(R (R Z3984 u8 8) u79 79),Z7122,(R (R Z347 u79 79) u87 87)⟩,⟨(R u90 Z1442 90),(R (R Z4896 u8 8) u112 112),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u43 Z2247 43),(R (R Z5449 u22 22) u112 112),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u107 Z3028 107),(R Z6198 u94 94),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u80 Z608 80),(R Z4273 u20 20),Z7509,(R u80 Z608 80)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5012,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2505 49),(R Z5560 u87 87),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R (R (R Z3311 u112 112) u120 120) u127 127),(R Z6532 u64 64),(R (R (R Z3311 u112 112) u120 120) u127 127),(R (R (R Z3311 u112 112) u120 120) u127 127)⟩⟩,⟨⟨Z1022,Z4612,(R Z7696 u64 64),Z1022⟩,⟨Z1885,(R (R Z5232 u79 79) u87 87),Z1885,Z1885⟩,⟨Z2663,(R Z5734 u120 120),Z2663,Z2663⟩,⟨Z3517,Z6741,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3578,(R Z6828 u64 64),(R u1 Z11 1)⟩,⟨(R Z1064 u22 22),(R (R Z4695 u112 112) u120 120),Z7750,(R Z1064 u22 22)⟩,⟨Z1959,(R (R Z5272 u79 79) u112 112),Z1959,Z1959⟩,⟨(R u113 Z2712 113),(R Z5774 u112 112),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z175,Z3800,(R Z6997 u70 70),Z175⟩,⟨(R u90 Z1342 90),(R Z4838 u8 8),(R Z7845 u64 64),(R u90 Z1342 90)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5375 u20 20),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2864 u64 64),Z6006,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4055 u79 79),Z7167,(R u1 Z423 1)⟩,⟨(R Z1489 u31 31),(R Z4940 u20 20),(R Z1489 u31 31),(R Z1489 u31 31)⟩,⟨(R (R u45 Z2312 45) u47 47),(R Z5478 u22 22),(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,⟨Z3095,Z6362,Z3095,Z3095⟩⟩,⟨⟨(R u80 (R u78 Z815 78) 80),(R Z4360 u22 22),(R Z7606 u31 31),(R u80 (R u78 Z815 78) 80)⟩,⟨Z1774,(R Z5037 u112 112),Z1774,Z1774⟩,⟨(R u49 Z2526 49),Z5657,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3339,(R Z6586 u94 94),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3619,Z6866,(R u65 Z34 65)⟩,⟨(R (R Z1142 u70 70) u94 94),(R (R Z4746 u8 8) u112 112),(R (R Z7773 u31 31) u94 94),(R (R Z1142 u70 70) u94 94)⟩,⟨(R Z1991 u70 70),(R Z5296 u79 79),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R Z2757 u22 22),(R Z5798 u120 120),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R u1 Z195 1),Z3847,(R Z7022 u70 70),(R u1 Z195 1)⟩,⟨(R Z1382 u31 31),(R Z4857 u8 8),(R Z1382 u31 31),(R Z1382 u31 31)⟩,⟨(R u43 Z2212 43),(R Z5401 u20 20),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2960,(R (R Z6068 u70 70) u94 94),Z2960,Z2960⟩⟩,⟨⟨(R u90 Z499 90),Z4112,Z7405,(R u90 Z499 90)⟩,⟨(R (R Z1541 u22 22) u26 26),(R Z4967 u87 87),(R (R Z1541 u22 22) u26 26),(R (R Z1541 u22 22) u26 26)⟩,⟨Z2329,(R (R Z5503 u22 22) u120 120),Z2329,Z2329⟩,⟨(R u109 Z3139 109),Z6426,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u90 Z920 90),Z4485,(R (R Z7652 u31 31) u94 94),(R u90 Z920 90)⟩,⟨(R u107 Z1827 107),(R (R Z5197 u20 20) u79 79),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2558 113),(R Z5682 u112 112),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3388,Z6634,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3684,(R Z6898 u70 70),(R u65 Z70 65)⟩,⟨(R Z1172 u31 31),(R (R Z4782 u8 8) u79 79),(R (R Z7793 u64 64) u94 94),(R Z1172 u31 31)⟩,⟨Z2043,(R (R Z5320 u20 20) u22 22),Z2043,Z2043⟩,⟨Z2787,Z5826,Z2787,Z2787⟩⟩,⟨⟨(R (R (R Z273 u8 8) u14 14) u22 22),Z3880,Z7083,(R (R (R Z273 u8 8) u14 14) u22 22)⟩,⟨Z1410,(R (R Z4878 u8 8) u112 112),Z1410,Z1410⟩,⟨(R u107 Z2235 107),(R (R Z5424 u22 22) u87 87),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2989,Z6124,Z2989,Z2989⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4234 u79 79) u112 112),Z7474,(R u107 Z558 107)⟩,⟨(R (R (R Z1650 u16 16) u31 31) u64 64),(R Z4998 u120 120),(R (R (R Z1650 u16 16) u31 31) u64 64),(R (R (R Z1650 u16 16) u31 31) u64 64)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R Z5544 u87 87),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,⟨Z3198,Z6484,Z3198,Z3198⟩⟩,⟨⟨Z982,(R Z4571 u112 112),Z7673,Z982⟩,⟨Z1863,(R (R Z5216 u22 22) u79 79),Z1863,Z1863⟩,⟨(R u113 Z2617 113),Z5710,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3467,(R Z6716 u70 70),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3759,(R (R Z6958 u64 64) u70 70),(R u65 Z126 65)⟩,⟨(R Z1275 u26 26),(R (R Z4803 u8 8) u22 22),Z7820,(R Z1275 u26 26)⟩,⟨(R Z2072 u8 8),(R (R Z5338 u20 20) u87 87),(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨(R (R Z2836 u87 87) u120 120),(R Z5858 u120 120),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨(R (R Z352 u79 79) u87 87),(R Z4007 u8 8),(R (R Z7137 u31 31) u94 94),(R (R Z352 u79 79) u87 87)⟩,⟨Z1448,(R (R Z4921 u20 20) u79 79),Z1448,Z1448⟩,⟨(R u43 Z2251 43),(R Z5454 u22 22),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u107 Z3045 107),Z6302,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u45 Z633 45),(R Z4304 u20 20),(R Z7535 u94 94),(R u45 Z633 45)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5016 u112 112),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2509 113),(R (R Z5567 u87 87) u112 112),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R (R (R Z3315 u112 112) u120 120) u127 127),Z6542,(R (R (R Z3315 u112 112) u120 120) u127 127),(R (R (R Z3315 u112 112) u120 120) u127 127)⟩⟩,⟨⟨Z1027,(R Z4636 u120 120),(R Z7722 u64 64),Z1027⟩,⟨Z1889,(R Z5249 u79 79),Z1889,Z1889⟩,⟨Z2670,(R (R Z5743 u112 112) u120 120),Z2670,Z2670⟩,⟨Z3524,Z6746,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3589,(R (R Z6848 u31 31) u94 94),(R u65 Z19 65)⟩,⟨Z1077,(R Z4703 u112 112),Z7755,Z1077⟩,⟨Z1964,(R Z5278 u79 79),Z1964,Z1964⟩,⟨(R u113 Z2719 113),(R (R Z5779 u112 112) u120 120),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z181,Z3816,(R (R Z7002 u70 70) u94 94),Z181⟩,⟨(R u90 Z1349 90),(R Z4843 u8 8),(R Z7851 u64 64),(R u90 Z1349 90)⟩,⟨Z2172,(R Z5379 u20 20),Z2172,Z2172⟩,⟨(R u49 Z2895 49),(R Z6044 u70 70),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z455,Z4080,Z7209,Z455⟩,⟨Z1504,(R Z4949 u20 20),Z1504,Z1504⟩,⟨(R u109 Z2316 109),(R (R Z5484 u22 22) u120 120),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3101,(R Z6372 u31 31),Z3101,Z3101⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4388 u87 87),(R Z7617 u64 64),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1780,(R Z5043 u120 120),Z1780,Z1780⟩,⟨(R u49 Z2530 49),Z5663,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3353,(R Z6594 u94 94),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3635,Z6871,(R u1 Z38 1)⟩,⟨(R (R Z1146 u70 70) u94 94),(R (R (R Z4768 u8 8) u20 20) u79 79),(R Z7778 u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨(R Z1995 u70 70),(R (R (R Z5303 u79 79) u112 112) u120 120),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2769,(R Z5803 u120 120),Z2769,Z2769⟩⟩,⟨⟨(R u1 Z206 1),Z3859,(R (R Z7030 u64 64) u70 70),(R u1 Z206 1)⟩,⟨(R Z1386 u31 31),(R (R Z4864 u8 8) u120 120),(R Z1386 u31 31),(R Z1386 u31 31)⟩,⟨(R u43 Z2222 43),(R Z5406 u20 20),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z2971 u26 26),(R Z6078 u70 70),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R (R Z4194 u22 22) u79 79),Z7431,(R u90 (R u78 Z504 78) 90)⟩,⟨Z1599,(R Z4971 u87 87),Z1599,Z1599⟩,⟨(R u45 Z2334 45),(R Z5524 u87 87),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3158,Z6442,Z3158,Z3158⟩⟩,⟨⟨(R u90 Z926 90),Z4514,(R Z7657 u94 94),(R u90 Z926 90)⟩,⟨Z1840,(R (R Z5201 u20 20) u79 79),Z1840,Z1840⟩,⟨(R u49 Z2578 49),(R Z5689 u120 120),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3417,Z6664,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3694,(R (R Z6916 u64 64) u70 70),(R u1 Z89 1)⟩,⟨(R (R Z1223 u20 20) u22 22),(R (R Z4788 u8 8) u20 20),(R Z7798 u31 31),(R (R Z1223 u20 20) u22 22)⟩,⟨Z2048,(R (R Z5324 u20 20) u22 22),Z2048,Z2048⟩,⟨Z2794,(R Z5832 u120 120),Z2794,Z2794⟩⟩,⟨⟨Z317,Z3884,Z7095,Z317⟩,⟨Z1420,(R (R Z4884 u8 8) u112 112),Z1420,Z1420⟩,⟨(R u107 Z2239 107),(R (R Z5428 u22 22) u87 87),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2999,(R Z6134 u94 94),Z2999,Z2999⟩⟩,⟨⟨Z585,(R Z4244 u79 79),(R Z7478 u64 64),Z585⟩,⟨Z1660,Z5003,Z1660,Z1660⟩,⟨(R u49 Z2491 49),(R Z5548 u87 87),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R Z3208 u94 94),(R Z6492 u64 64),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨Z986,Z4577,(R Z7677 u64 64),Z986⟩,⟨Z1876,(R (R Z5220 u22 22) u79 79),Z1876,Z1876⟩,⟨Z2640,Z5714,Z2640,Z2640⟩,⟨Z3493,(R Z6726 u70 70),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z139,Z3763,(R (R Z6974 u31 31) u70 70),Z139⟩,⟨(R u90 Z1281 90),(R (R Z4807 u8 8) u22 22),(R Z7826 u64 64),(R u90 Z1281 90)⟩,⟨Z2079,(R (R Z5358 u20 20) u112 112),Z2079,Z2079⟩,⟨Z2841,(R Z5866 u112 112),Z2841,Z2841⟩⟩,⟨⟨(R u80 Z387 80),(R Z4026 u8 8),(R (R Z7144 u64 64) u94 94),(R u80 Z387 80)⟩,⟨(R u90 Z1452 90),(R Z4926 u79 79),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u107 Z2272 107),(R Z5461 u22 22),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3067,(R Z6316 u94 94),Z3067,Z3067⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4323 u22 22),(R Z7556 u64 64),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1744,Z5022,Z1744,Z1744⟩,⟨(R u113 Z2513 113),(R (R Z5572 u87 87) u112 112),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3319,Z6554,Z3319,Z3319⟩⟩,⟨⟨Z1031,(R Z4660 u120 120),(R (R Z7733 u31 31) u94 94),Z1031⟩,⟨(R u109 Z1918 109),(R Z5258 u79 79),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2677 u120 120),(R Z5748 u120 120),(R Z2677 u120 120),(R Z2677 u120 120)⟩,⟨Z3545,Z6781,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3601,(R Z6852 u94 94),(R u65 Z23 65)⟩,⟨(R Z1090 u87 87),Z4724,Z7760,(R Z1090 u87 87)⟩,⟨Z1969,(R Z5282 u79 79),Z1969,Z1969⟩,⟨Z2731,(R Z5784 u120 120),Z2731,Z2731⟩⟩,⟨⟨Z187,Z3826,(R (R Z7007 u70 70) u94 94),Z187⟩,⟨(R (R u90 Z1356 90) u94 94),(R Z4847 u8 8),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨Z2178,(R (R Z5386 u20 20) u120 120),Z2178,Z2178⟩,⟨(R u113 Z2928 113),(R Z6052 u70 70),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z4098,(R Z7261 u94 94),(R (R Z480 u14 14) u26 26)⟩,⟨Z1509,(R Z4956 u22 22),Z1509,Z1509⟩,⟨(R u109 Z2321 109),(R (R Z5490 u22 22) u120 120),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3105,Z6402,Z3105,Z3105⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4400 u87 87),Z7637,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u43 Z1789 43),(R Z5048 u112 112),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2550 113),(R Z5667 u112 112),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3373,(R (R Z6600 u64 64) u94 94),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3642,Z6875,(R u1 Z42 1)⟩,⟨Z1152,(R (R Z4773 u8 8) u79 79),(R Z7783 u94 94),Z1152⟩,⟨(R Z2017 u47 47),(R (R Z5308 u79 79) u120 120),(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨Z2779,(R Z5808 u112 112),Z2779,Z2779⟩⟩,⟨⟨(R u65 Z237 65),Z3864,(R (R Z7036 u64 64) u70 70),(R u65 Z237 65)⟩,⟨Z1393,(R Z4869 u8 8),Z1393,Z1393⟩,⟨(R u107 Z2226 107),(R (R Z5412 u20 20) u120 120),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u90 Z2976 90),(R Z6088 u70 70),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4208 u79 79),(R Z7452 u64 64),(R u43 Z522 43)⟩,⟨(R (R (R Z1622 u79 79) u87 87) u127 127),(R (R Z4975 u87 87) u120 120),(R (R (R Z1622 u79 79) u87 87) u127 127),(R (R (R Z1622 u79 79) u87 87) u127 127)⟩,⟨(R u109 Z2361 109),(R Z5532 u87 87),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3179 u64 64),Z6454,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z954,(R Z4533 u112 112),(R Z7662 u31 31),Z954⟩,⟨Z1849,(R (R Z5206 u20 20) u79 79),Z1849,Z1849⟩,⟨(R u49 Z2591 49),(R (R Z5698 u112 112) u120 120),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3434,Z6694,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3713,(R Z6942 u70 70),(R u1 Z101 1)⟩,⟨Z1238,(R (R Z4793 u8 8) u20 20),(R Z7805 u31 31),Z1238⟩,⟨Z2052,(R (R Z5330 u20 20) u87 87),Z2052,Z2052⟩,⟨(R u63 Z2801 63),(R (R Z5843 u112 112) u120 120),(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R Z322 u8 8),(R Z3974 u8 8),Z7112,(R Z322 u8 8)⟩,⟨(R (R Z1435 u20 20) u26 26),(R Z4891 u8 8),(R (R Z1435 u20 20) u26 26),(R (R Z1435 u20 20) u26 26)⟩,⟨(R u43 Z2243 43),(R Z5445 u22 22),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u43 Z3015 43),Z6154,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4256 u20 20) u22 22),(R Z7487 u64 64),(R Z590 u16 16)⟩,⟨(R u80 Z1670 80),(R Z5007 u112 112),(R u80 Z1670 80),(R u80 Z1670 80)⟩,⟨(R u49 Z2496 49),(R (R Z5554 u87 87) u112 112),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R (R u63 (R (R Z3234 u31 31) u47 47) 63) u64 64),Z6506,(R (R u63 (R (R Z3234 u31 31) u47 47) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u47 47) 63) u64 64)⟩⟩,⟨⟨Z1018,Z4600,Z7682,Z1018⟩,⟨Z1881,(R (R Z5227 u79 79) u87 87),Z1881,Z1881⟩,⟨(R Z2652 u20 20),(R Z5721 u120 120),(R Z2652 u20 20),(R Z2652 u20 20)⟩,⟨Z3500,Z6733,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z3771,(R Z6978 u70 70),(R (R Z162 u8 8) u20 20)⟩,⟨(R u90 Z1287 90),(R (R Z4811 u8 8) u22 22),Z7833,(R u90 Z1287 90)⟩,⟨(R (R Z2099 u112 112) u120 120),(R Z5365 u20 20),(R (R Z2099 u112 112) u120 120),(R (R Z2099 u112 112) u120 120)⟩,⟨Z2847,Z5978,Z2847,Z2847⟩⟩,⟨⟨(R u80 Z397 80),(R (R Z4031 u8 8) u112 112),Z7152,(R u80 Z397 80)⟩,⟨Z1457,(R Z4930 u79 79),Z1457,Z1457⟩,⟨(R u45 Z2298 45),(R Z5467 u22 22),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3078 u64 64),Z6332,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(R Z4332 u22 22),Z7571,(R u80 (R u78 Z710 78) 80)⟩,⟨Z1754,Z5026,Z1754,Z1754⟩,⟨(R u113 Z2517 113),(R (R (R Z5577 u87 87) u112 112) u120 120),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3323,Z6564,Z3323,Z3323⟩⟩,⟨⟨Z1035,(R Z4675 u112 112),(R (R Z7740 u64 64) u94 94),Z1035⟩,⟨(R u109 Z1931 109),(R (R Z5263 u79 79) u112 112),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2681,(R Z5757 u120 120),Z2681,Z2681⟩,⟨Z3551,Z6794,Z3551,Z3551⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3560,Z6823,(R u1 Z8 1)⟩,⟨Z1041,Z4684,(R Z7746 u31 31),Z1041⟩,⟨Z1955,(R Z5269 u79 79),Z1955,Z1955⟩,⟨(R u49 Z2699 49),(R Z5769 u112 112),(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨(R (R Z167 u8 8) u20 20),Z3795,(R (R Z6993 u31 31) u70 70),(R (R Z167 u8 8) u20 20)⟩,⟨(R u90 Z1336 90),(R (R (R Z4822 u8 8) u87 87) u120 120),(R Z7839 u64 64),(R u90 Z1336 90)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z5370 u20 20),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2859,(R Z5996 u94 94),Z2859,Z2859⟩⟩,⟨⟨(R u1 Z411 1),(R Z4040 u8 8),(R Z7162 u64 64),(R u1 Z411 1)⟩,⟨Z1472,(R Z4935 u79 79),Z1472,Z1472⟩,⟨(R u45 Z2309 45),(R Z5475 u22 22),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3092,Z6354,Z3092,Z3092⟩⟩,⟨⟨(R (R (R Z749 u16 16) u31 31) u47 47),(R (R Z4350 u22 22) u112 112),(R Z7599 u94 94),(R (R (R Z749 u16 16) u31 31) u47 47)⟩,⟨Z1770,Z5033,Z1770,Z1770⟩,⟨(R u49 Z2523 49),Z5653,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3331,(R Z6574 u94 94),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3615,(R (R Z6862 u31 31) u64 64),(R u65 Z29 65)⟩,⟨Z1125,(R Z4740 u8 8),(R (R Z7769 u31 31) u94 94),Z1125⟩,⟨Z1981,(R Z5290 u79 79),Z1981,Z1981⟩,⟨Z2748,Z5794,Z2748,Z2748⟩⟩,⟨⟨Z192,Z3842,(R Z7019 u70 70),Z192⟩,⟨Z1368,(R (R Z4854 u8 8) u112 112),Z1368,Z1368⟩,⟨Z2204,(R Z5395 u20 20),Z2204,Z2204⟩,⟨Z2949,(R Z6062 u70 70),Z2949,Z2949⟩⟩,⟨⟨(R u78 Z492 78),(R Z4104 u112 112),(R Z7282 u64 64),(R u78 Z492 78)⟩,⟨(R Z1517 u94 94),(R (R Z4962 u22 22) u120 120),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2326 109),(R (R (R Z5499 u22 22) u112 112) u120 120),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u63 (R u45 Z3119 45) 63),(R Z6418 u31 31),(R u63 (R u45 Z3119 45) 63),(R u63 (R u45 Z3119 45) 63)⟩⟩,⟨⟨(R (R (R Z905 u20 20) u22 22) u26 26),Z4471,Z7647,(R (R (R Z905 u20 20) u22 22) u26 26)⟩,⟨(R u107 Z1815 107),(R (R (R Z5193 u20 20) u22 22) u79 79),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2555 113),(R Z5675 u112 112),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3382,(R (R Z6626 u31 31) u64 64),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3675,(R Z6889 u70 70),(R u65 Z64 65)⟩,⟨Z1161,(R (R (R Z4779 u8 8) u79 79) u112 112),(R (R Z7790 u64 64) u94 94),Z1161⟩,⟨Z2025,(R (R Z5317 u20 20) u22 22),Z2025,Z2025⟩,⟨(R Z2784 u120 120),(R Z5819 u120 120),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R (R Z270 u8 8) u22 22),Z3875,Z7076,(R (R Z270 u8 8) u22 22)⟩,⟨Z1407,(R Z4874 u8 8),Z1407,Z1407⟩,⟨(R u107 Z2232 107),(R (R Z5421 u22 22) u87 87),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u90 Z2985 90),(R (R Z6100 u64 64) u70 70),(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4224 u79 79),(R (R Z7467 u31 31) u64 64),(R u107 Z547 107)⟩,⟨(R (R Z1647 u31 31) u64 64),Z4994,(R (R Z1647 u31 31) u64 64),(R (R Z1647 u31 31) u64 64)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z5540 u87 87),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3186,Z6470,Z3186,Z3186⟩⟩,⟨⟨Z962,Z4564,Z7669,Z962⟩,⟨Z1858,(R (R Z5213 u22 22) u79 79),Z1858,Z1858⟩,⟨(R u113 Z2612 113),Z5705,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3463,(R Z6710 u64 64),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3737,(R Z6952 u70 70),(R u65 Z117 65)⟩,⟨(R (R Z1251 u87 87) u120 120),(R (R (R Z4799 u8 8) u22 22) u87 87),(R (R Z7817 u31 31) u64 64),(R (R Z1251 u87 87) u120 120)⟩,⟨Z2061,(R (R (R Z5335 u20 20) u87 87) u112 112),Z2061,Z2061⟩,⟨Z2810,(R Z5854 u112 112),Z2810,Z2810⟩⟩,⟨⟨(R Z349 u87 87),(R (R Z3995 u8 8) u87 87),Z7125,(R Z349 u87 87)⟩,⟨(R u90 Z1443 90),(R (R Z4898 u8 8) u120 120),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u43 Z2248 43),(R (R Z5450 u22 22) u120 120),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u107 Z3033 107),Z6209,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z615,(R Z4277 u20 20),(R Z7511 u64 64),Z615⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5013,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2506 113),(R (R Z5561 u87 87) u112 112),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R (R Z3312 u120 120) u127 127),(R Z6534 u94 94),(R (R Z3312 u120 120) u127 127),(R (R Z3312 u120 120) u127 127)⟩⟩,⟨⟨Z1024,Z4616,(R (R Z7704 u64 64) u94 94),Z1024⟩,⟨Z1886,(R (R Z5233 u79 79) u87 87),Z1886,Z1886⟩,⟨Z2664,(R Z5738 u112 112),Z2664,Z2664⟩,⟨Z3519,Z6742,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3581,Z6833,(R u1 Z12 1)⟩,⟨(R Z1065 u22 22),(R (R Z4696 u112 112) u120 120),Z7751,(R Z1065 u22 22)⟩,⟨Z1960,(R (R Z5273 u79 79) u120 120),Z1960,Z1960⟩,⟨(R u113 Z2713 113),(R Z5775 u120 120),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z176,Z3810,(R Z6998 u70 70),Z176⟩,⟨(R u90 Z1343 90),(R Z4839 u8 8),(R Z7847 u64 64),(R u90 Z1343 90)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5376 u20 20),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2865 u64 64),Z6008,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4056 u79 79),(R Z7169 u64 64),(R u65 Z434 65)⟩,⟨(R Z1490 u31 31),(R Z4941 u20 20),(R Z1490 u31 31),(R Z1490 u31 31)⟩,⟨(R u109 Z2313 109),(R Z5481 u22 22),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3096,Z6364,Z3096,Z3096⟩⟩,⟨⟨(R u80 (R u78 Z817 78) 80),(R Z4379 u87 87),(R Z7609 u31 31),(R u80 (R u78 Z817 78) 80)⟩,⟨Z1775,(R Z5038 u120 120),Z1775,Z1775⟩,⟨(R u49 Z2527 49),(R Z5658 u112 112),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3341,(R Z6588 u94 94),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z35,Z3620,(R Z6868 u64 64),Z35⟩,⟨(R Z1143 u94 94),(R (R Z4747 u8 8) u120 120),(R (R (R Z7775 u31 31) u64 64) u94 94),(R Z1143 u94 94)⟩,⟨(R Z1992 u70 70),(R (R Z5298 u79 79) u112 112),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R Z2759 u22 22),Z5799,(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨(R u1 Z199 1),Z3848,(R Z7024 u70 70),(R u1 Z199 1)⟩,⟨(R Z1383 u31 31),(R Z4859 u8 8),(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨(R u43 Z2213 43),(R (R Z5403 u20 20) u112 112),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2963,(R (R Z6070 u31 31) u70 70),Z2963,Z2963⟩⟩,⟨⟨(R u90 Z501 90),Z4113,Z7427,(R u90 Z501 90)⟩,⟨(R (R Z1542 u14 14) u26 26),(R Z4968 u87 87),(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,⟨(R u45 Z2330 45),(R (R Z5504 u22 22) u120 120),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u109 Z3141 109),Z6430,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨Z921,(R Z4493 u112 112),(R Z7654 u94 94),Z921⟩,⟨(R u107 Z1828 107),(R (R Z5198 u20 20) u79 79),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2575,(R Z5683 u120 120),Z2575,Z2575⟩,⟨Z3412,Z6646,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3686,(R Z6905 u70 70),(R u65 Z71 65)⟩,⟨Z1201,(R (R (R Z4784 u8 8) u20 20) u22 22),(R (R Z7795 u64 64) u94 94),Z1201⟩,⟨Z2044,(R (R Z5321 u20 20) u22 22),Z2044,Z2044⟩,⟨(R u63 Z2789 63),(R (R Z5828 u112 112) u120 120),(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨Z300,Z3881,Z7089,Z300⟩,⟨Z1411,(R (R Z4879 u8 8) u120 120),Z1411,Z1411⟩,⟨(R u107 Z2236 107),(R (R Z5425 u22 22) u87 87),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u90 Z2990 90),Z6126,(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨Z565,(R (R Z4236 u79 79) u112 112),Z7475,Z565⟩,⟨(R u80 Z1657 80),Z4999,(R u80 Z1657 80),(R u80 Z1657 80)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),(R Z5545 u87 87),(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,⟨Z3201,Z6486,Z3201,Z3201⟩⟩,⟨⟨(R Z983 u87 87),(R Z4572 u112 112),Z7674,(R Z983 u87 87)⟩,⟨Z1866,(R (R (R Z5217 u22 22) u79 79) u112 112),Z1866,Z1866⟩,⟨Z2626,Z5711,Z2626,Z2626⟩,⟨Z3488,(R Z6719 u70 70),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3760,(R Z6959 u70 70),(R u65 Z127 65)⟩,⟨(R Z1276 u26 26),(R (R Z4804 u8 8) u22 22),(R Z7822 u64 64),(R Z1276 u26 26)⟩,⟨(R Z2074 u8 8),(R Z5352 u20 20),(R Z2074 u8 8),(R Z2074 u8 8)⟩,⟨(R (R (R Z2837 u87 87) u120 120) u127 127),Z5860,(R (R (R Z2837 u87 87) u120 120) u127 127),(R (R (R Z2837 u87 87) u120 120) u127 127)⟩⟩,⟨⟨(R u80 Z384 80),(R Z4008 u8 8),(R Z7138 u94 94),(R u80 Z384 80)⟩,⟨Z1449,(R (R Z4922 u22 22) u79 79),Z1449,Z1449⟩,⟨(R u43 Z2252 43),(R Z5458 u22 22),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3052,Z6304,Z3052,Z3052⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4313 u22 22) u87 87),(R (R Z7538 u64 64) u94 94),(R u45 Z634 45)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5017 u120 120),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2510 113),(R (R Z5568 u87 87) u120 120),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R (R Z3316 u112 112) u120 120),Z6544,(R (R Z3316 u112 112) u120 120),(R (R Z3316 u112 112) u120 120)⟩⟩,⟨⟨Z1028,Z4640,(R Z7726 u64 64),Z1028⟩,⟨Z1890,(R Z5250 u79 79),Z1890,Z1890⟩,⟨Z2674,(R Z5744 u112 112),Z2674,Z2674⟩,⟨Z3525,(R Z6747 u64 64),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3591,(R Z6849 u94 94),(R u65 Z20 65)⟩,⟨Z1078,(R Z4704 u112 112),Z7756,Z1078⟩,⟨Z1965,(R Z5279 u79 79),Z1965,Z1965⟩,⟨(R u113 Z2720 113),(R Z5780 u112 112),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z182,Z3817,(R (R Z7003 u70 70) u94 94),Z182⟩,⟨(R u90 Z1353 90),(R (R Z4844 u8 8) u112 112),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2175,(R Z5380 u20 20),Z2175,Z2175⟩,⟨(R u49 Z2898 49),(R Z6046 u70 70),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨Z459,Z4084,Z7232,Z459⟩,⟨Z1505,(R Z4950 u20 20),Z1505,Z1505⟩,⟨(R u109 Z2317 109),(R Z5485 u22 22),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3102,Z6374,Z3102,Z3102⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4392 u87 87),(R Z7622 u64 64),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1781,Z5044,Z1781,Z1781⟩,⟨(R u49 Z2531 49),Z5664,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3357,(R Z6596 u94 94),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3637,Z6872,(R u1 Z39 1)⟩,⟨(R (R Z1147 u70 70) u94 94),(R (R (R Z4769 u8 8) u22 22) u79 79),(R Z7779 u94 94),(R (R Z1147 u70 70) u94 94)⟩,⟨Z1996,(R (R Z5304 u79 79) u112 112),Z1996,Z1996⟩,⟨Z2770,Z5804,Z2770,Z2770⟩⟩,⟨⟨(R u1 Z213 1),Z3860,(R Z7031 u70 70),(R u1 Z213 1)⟩,⟨Z1387,(R Z4865 u8 8),Z1387,Z1387⟩,⟨(R u43 Z2223 43),(R (R (R Z5408 u20 20) u112 112) u120 120),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z2972 u26 26),(R Z6080 u70 70),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R u90 Z505 90),(R (R Z4196 u22 22) u79 79),Z7432,(R u90 Z505 90)⟩,⟨(R (R Z1619 u79 79) u87 87),(R Z4972 u87 87),(R (R Z1619 u79 79) u87 87),(R (R Z1619 u79 79) u87 87)⟩,⟨(R u45 Z2335 45),(R Z5525 u87 87),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3165,(R Z6446 u64 64),Z3165,Z3165⟩⟩,⟨⟨(R u90 Z927 90),Z4516,(R (R Z7659 u64 64) u94 94),(R u90 Z927 90)⟩,⟨Z1841,(R (R Z5202 u20 20) u79 79),Z1841,Z1841⟩,⟨(R u49 Z2579 49),(R Z5693 u112 112),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3418,(R Z6672 u64 64),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3707,(R Z6934 u70 70),(R u1 Z91 1)⟩,⟨(R (R (R Z1224 u8 8) u20 20) u22 22),(R (R Z4789 u8 8) u20 20),(R (R Z7802 u31 31) u64 64),(R (R (R Z1224 u8 8) u20 20) u22 22)⟩,⟨Z2049,(R (R Z5325 u20 20) u22 22),Z2049,Z2049⟩,⟨(R u63 Z2795 63),(R Z5839 u120 120),(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨Z318,Z3885,Z7104,Z318⟩,⟨Z1423,(R (R Z4885 u8 8) u120 120),Z1423,Z1423⟩,⟨(R u107 Z2240 107),(R (R Z5429 u22 22) u87 87),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u63 (R u43 Z3005 43) 63),(R Z6136 u94 94),(R u63 (R u43 Z3005 43) 63),(R u63 (R u43 Z3005 43) 63)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4246 u79 79),(R Z7482 u64 64),(R Z587 u16 16)⟩,⟨(R u80 Z1661 80),Z5004,(R u80 Z1661 80),(R u80 Z1661 80)⟩,⟨(R u49 Z2492 49),(R Z5549 u87 87),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R Z3209 u94 94),Z6494,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R Z988 u87 87),Z4579,Z7678,(R Z988 u87 87)⟩,⟨Z1877,(R (R Z5224 u79 79) u87 87),Z1877,Z1877⟩,⟨Z2645,Z5718,Z2645,Z2645⟩,⟨Z3495,(R Z6727 u70 70),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z141,Z3764,(R Z6975 u70 70),Z141⟩,⟨(R u90 Z1283 90),(R (R (R Z4808 u8 8) u22 22) u112 112),(R Z7829 u64 64),(R u90 Z1283 90)⟩,⟨Z2082,(R (R Z5359 u20 20) u120 120),Z2082,Z2082⟩,⟨Z2843,(R Z5869 u120 120),Z2843,Z2843⟩⟩,⟨⟨(R u80 Z388 80),(R Z4028 u8 8),(R Z7146 u31 31),(R u80 Z388 80)⟩,⟨(R u90 Z1453 90),(R Z4927 u79 79),(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R u107 Z2276 107),(R Z5464 u22 22),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R Z3073 u64 64),(R Z6320 u31 31),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u109 Z663 109),(R Z4329 u22 22),(R Z7563 u64 64),(R u109 Z663 109)⟩,⟨Z1745,Z5023,Z1745,Z1745⟩,⟨(R u113 Z2514 113),(R (R Z5573 u87 87) u120 120),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3320,Z6558,Z3320,Z3320⟩⟩,⟨⟨Z1032,Z4664,(R Z7734 u94 94),Z1032⟩,⟨(R u109 Z1924 109),(R Z5259 u79 79),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2678,Z5750,Z2678,Z2678⟩,⟨Z3546,Z6787,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3602,(R (R Z6855 u64 64) u94 94),(R u65 Z24 65)⟩,⟨(R Z1091 u87 87),(R (R Z4734 u8 8) u79 79),(R Z7762 u64 64),(R Z1091 u87 87)⟩,⟨Z1970,(R Z5283 u79 79),Z1970,Z1970⟩,⟨Z2734,Z5786,Z2734,Z2734⟩⟩,⟨⟨Z188,Z3829,(R (R (R Z7008 u64 64) u70 70) u94 94),Z188⟩,⟨(R (R u90 Z1358 90) u94 94),(R Z4849 u8 8),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨Z2195,(R Z5387 u20 20),Z2195,Z2195⟩,⟨(R u113 Z2937 113),(R Z6054 u70 70),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z4100,(R (R Z7264 u64 64) u94 94),(R (R Z484 u14 14) u26 26)⟩,⟨(R Z1513 u94 94),(R Z4957 u22 22),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 Z2322 109),(R Z5491 u22 22),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u63 (R u45 Z3108 45) 63),Z6406,(R u63 (R u45 Z3108 45) 63),(R u63 (R u45 Z3108 45) 63)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4404 u87 87) u112 112),Z7640,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u43 Z1792 43),(R Z5049 u112 112),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2551 113),(R Z5668 u120 120),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3375,(R Z6608 u31 31),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3654,Z6878,(R u1 Z43 1)⟩,⟨Z1154,(R (R Z4774 u8 8) u79 79),(R Z7784 u94 94),Z1154⟩,⟨(R Z2018 u47 47),(R Z5310 u79 79),(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨Z2780,(R Z5809 u112 112),Z2780,Z2780⟩⟩,⟨⟨(R u65 Z239 65),Z3866,Z7047,(R u65 Z239 65)⟩,⟨Z1397,(R Z4870 u8 8),Z1397,Z1397⟩,⟨(R u107 Z2227 107),(R (R Z5413 u20 20) u120 120),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2978,(R Z6092 u70 70),Z2978,Z2978⟩⟩,⟨⟨(R u43 Z525 43),(R Z4212 u79 79),(R Z7455 u94 94),(R u43 Z525 43)⟩,⟨(R (R (R Z1623 u79 79) u87 87) u127 127),(R Z4976 u87 87),(R (R (R Z1623 u79 79) u87 87) u127 127),(R (R (R Z1623 u79 79) u87 87) u127 127)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z5533 u87 87),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R Z3180 u64 64),Z6456,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z957 u20 20),(R Z4534 u112 112),(R Z7664 u31 31),(R Z957 u20 20)⟩,⟨Z1850,(R (R (R Z5208 u22 22) u79 79) u87 87),Z1850,Z1850⟩,⟨(R u113 Z2602 113),(R Z5699 u112 112),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3437,(R Z6698 u64 64),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3716,(R Z6943 u70 70),(R u1 Z102 1)⟩,⟨Z1239,(R (R (R Z4794 u8 8) u20 20) u112 112),(R (R Z7807 u31 31) u64 64),Z1239⟩,⟨Z2054,(R (R Z5331 u20 20) u87 87),Z2054,Z2054⟩,⟨(R u63 Z2802 63),(R Z5844 u112 112),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R Z323 u8 8),(R Z3975 u8 8),Z7113,(R Z323 u8 8)⟩,⟨(R (R Z1437 u20 20) u26 26),(R Z4892 u8 8),(R (R Z1437 u20 20) u26 26),(R (R Z1437 u20 20) u26 26)⟩,⟨(R u43 Z2244 43),(R Z5446 u22 22),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u63 (R u43 Z3016 43) 63),Z6160,(R u63 (R u43 Z3016 43) 63),(R u63 (R u43 Z3016 43) 63)⟩⟩,⟨⟨Z593,(R Z4269 u20 20),(R Z7500 u64 64),Z593⟩,⟨(R u80 Z1671 80),(R Z5008 u120 120),(R u80 Z1671 80),(R u80 Z1671 80)⟩,⟨(R u49 Z2497 49),(R (R Z5555 u87 87) u120 120),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R (R u63 (R (R Z3235 u31 31) u47 47) 63) u64 64),Z6518,(R (R u63 (R (R Z3235 u31 31) u47 47) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u47 47) 63) u64 64)⟩⟩,⟨⟨Z1019,(R Z4602 u112 112),(R Z7684 u64 64),Z1019⟩,⟨Z1882,(R (R Z5228 u79 79) u87 87),Z1882,Z1882⟩,⟨(R Z2653 u20 20),Z5722,(R Z2653 u20 20),(R Z2653 u20 20)⟩,⟨Z3501,Z6734,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3773,(R Z6979 u70 70),(R Z163 u8 8)⟩,⟨(R u90 Z1290 90),(R (R Z4814 u8 8) u87 87),Z7834,(R u90 Z1290 90)⟩,⟨(R (R Z2100 u112 112) u120 120),(R Z5366 u20 20),(R (R Z2100 u112 112) u120 120),(R (R Z2100 u112 112) u120 120)⟩,⟨Z2850,Z5986,Z2850,Z2850⟩⟩,⟨⟨Z398,(R (R Z4032 u8 8) u112 112),Z7155,Z398⟩,⟨Z1459,(R Z4931 u79 79),Z1459,Z1459⟩,⟨(R u45 Z2299 45),(R (R Z5468 u22 22) u112 112),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3079,Z6340,Z3079,Z3079⟩⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u94 94),(R Z4338 u22 22),Z7572,(R (R u78 (R Z722 u70 70) 78) u94 94)⟩,⟨Z1755,Z5027,Z1755,Z1755⟩,⟨(R u113 Z2518 113),(R (R Z5578 u87 87) u112 112),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3324,(R Z6565 u64 64),Z3324,Z3324⟩⟩,⟨⟨Z1036,(R Z4676 u112 112),(R Z7741 u31 31),Z1036⟩,⟨Z1939,(R (R Z5264 u79 79) u120 120),Z1939,Z1939⟩,⟨(R u49 Z2682 49),Z5762,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3553,Z6800,Z3553,Z3553⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3572,Z6824,(R u1 Z9 1)⟩,⟨Z1042,Z4688,(R (R Z7747 u31 31) u64 64),Z1042⟩,⟨Z1956,(R Z5270 u79 79),Z1956,Z1956⟩,⟨(R u49 Z2700 49),(R Z5770 u120 120),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z173,Z3797,(R Z6994 u70 70),Z173⟩,⟨(R u90 Z1337 90),(R (R Z4823 u8 8) u87 87),(R Z7841 u64 64),(R u90 Z1337 90)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z5371 u20 20),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R Z2861 u64 64),(R Z6000 u31 31),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4044 u8 8),Z7164,(R u1 Z414 1)⟩,⟨Z1474,(R (R Z4937 u20 20) u22 22),Z1474,Z1474⟩,⟨(R u45 Z2310 45),(R (R Z5476 u22 22) u112 112),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3093,Z6356,Z3093,Z3093⟩⟩,⟨⟨(R (R Z750 u31 31) u47 47),(R (R Z4352 u22 22) u112 112),(R Z7601 u94 94),(R (R Z750 u31 31) u47 47)⟩,⟨Z1771,Z5034,Z1771,Z1771⟩,⟨(R u49 Z2524 49),Z5654,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3333,(R Z6578 u94 94),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3616,Z6863,(R u65 Z30 65)⟩,⟨Z1128,(R Z4743 u8 8),(R (R Z7770 u31 31) u94 94),Z1128⟩,⟨Z1983,(R (R Z5293 u79 79) u112 112),Z1983,Z1983⟩,⟨Z2751,Z5796,Z2751,Z2751⟩⟩,⟨⟨Z193,Z3843,(R Z7020 u70 70),Z193⟩,⟨Z1369,(R (R Z4855 u8 8) u120 120),Z1369,Z1369⟩,⟨Z2205,(R (R Z5398 u20 20) u112 112),Z2205,Z2205⟩,⟨Z2952,(R Z6064 u70 70),Z2952,Z2952⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(R Z4106 u120 120),(R Z7286 u64 64),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1523,(R Z4963 u22 22),Z1523,Z1523⟩,⟨(R u109 Z2327 109),(R (R Z5500 u22 22) u112 112),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u63 (R u45 Z3121 45) 63),(R Z6420 u31 31),(R u63 (R u45 Z3121 45) 63),(R u63 (R u45 Z3121 45) 63)⟩⟩,⟨⟨(R (R Z906 u20 20) u22 22),Z4474,Z7649,(R (R Z906 u20 20) u22 22)⟩,⟨(R u107 Z1818 107),(R (R (R Z5194 u20 20) u79 79) u87 87),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2556 113),(R Z5676 u120 120),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3384,(R (R Z6628 u31 31) u64 64),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3680,(R Z6894 u70 70),(R u65 Z65 65)⟩,⟨Z1164,(R (R (R Z4780 u8 8) u79 79) u120 120),(R Z7791 u94 94),Z1164⟩,⟨Z2032,(R (R Z5318 u20 20) u22 22),Z2032,Z2032⟩,⟨Z2785,(R Z5823 u112 112),Z2785,Z2785⟩⟩,⟨⟨(R (R (R Z271 u8 8) u14 14) u22 22),Z3878,Z7078,(R (R (R Z271 u8 8) u14 14) u22 22)⟩,⟨Z1408,(R Z4876 u8 8),Z1408,Z1408⟩,⟨(R u107 Z2233 107),(R (R Z5422 u22 22) u87 87),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u90 Z2987 90),Z6112,(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4228 u79 79),Z7468,(R u107 Z548 107)⟩,⟨(R (R (R Z1648 u16 16) u31 31) u64 64),Z4996,(R (R (R Z1648 u16 16) u31 31) u64 64),(R (R (R Z1648 u16 16) u31 31) u64 64)⟩,⟨(R (R Z2456 u47 47) u64 64),(R Z5542 u87 87),(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,⟨Z3189,Z6472,Z3189,Z3189⟩⟩,⟨⟨Z970,(R Z4569 u112 112),Z7670,Z970⟩,⟨Z1859,(R (R Z5214 u22 22) u79 79),Z1859,Z1859⟩,⟨(R u113 Z2614 113),Z5708,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3464,(R Z6712 u64 64),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3756,(R Z6953 u70 70),(R u65 Z118 65)⟩,⟨(R (R Z1252 u87 87) u120 120),(R (R Z4801 u8 8) u22 22),Z7818,(R (R Z1252 u87 87) u120 120)⟩,⟨Z2063,(R (R (R Z5336 u20 20) u87 87) u120 120),Z2063,Z2063⟩,⟨(R (R Z2834 u120 120) u127 127),(R Z5855 u112 112),(R (R Z2834 u120 120) u127 127),(R (R Z2834 u120 120) u127 127)⟩⟩,⟨⟨(R (R Z350 u79 79) u87 87),(R (R Z3996 u8 8) u87 87),Z7130,(R (R Z350 u79 79) u87 87)⟩,⟨Z1446,(R (R Z4899 u8 8) u120 120),Z1446,Z1446⟩,⟨(R u43 Z2249 43),(R Z5451 u22 22),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u107 Z3035 107),Z6296,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z618,(R (R Z4293 u20 20) u112 112),(R (R Z7531 u31 31) u94 94),Z618⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5014,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2507 113),(R Z5564 u87 87),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R (R Z3313 u112 112) u127 127),(R Z6538 u31 31),(R (R Z3313 u112 112) u127 127),(R (R Z3313 u112 112) u127 127)⟩⟩,⟨⟨Z1025,Z4624,(R Z7706 u31 31),Z1025⟩,⟨Z1887,(R Z5247 u79 79),Z1887,Z1887⟩,⟨Z2668,(R Z5739 u120 120),Z2668,Z2668⟩,⟨Z3521,Z6744,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3582,Z6842,(R u1 Z14 1)⟩,⟨(R Z1067 u22 22),(R Z4700 u112 112),(R Z7753 u64 64),(R Z1067 u22 22)⟩,⟨Z1961,(R Z5274 u79 79),Z1961,Z1961⟩,⟨(R u113 Z2714 113),Z5776,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z179,Z3813,(R (R Z7000 u64 64) u70 70),Z179⟩,⟨(R u90 Z1347 90),(R Z4840 u8 8),(R Z7848 u64 64),(R u90 Z1347 90)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5377 u20 20) u112 112),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2866 u64 64),(R Z6032 u70 70),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u65 Z440 65),Z4077,(R Z7171 u64 64),(R u65 Z440 65)⟩,⟨(R Z1492 u31 31),(R Z4942 u20 20),(R Z1492 u31 31),(R Z1492 u31 31)⟩,⟨(R u109 Z2314 109),(R Z5482 u22 22),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3099,(R Z6366 u94 94),Z3099,Z3099⟩⟩,⟨⟨(R (R u80 (R Z828 u79 79) 80) u112 112),(R Z4380 u87 87),(R (R Z7611 u31 31) u64 64),(R (R u80 (R Z828 u79 79) 80) u112 112)⟩,⟨Z1778,Z5040,Z1778,Z1778⟩,⟨(R u49 Z2528 49),(R Z5659 u120 120),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3351,(R Z6590 u94 94),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3632,Z6869,(R u1 Z36 1)⟩,⟨(R Z1144 u70 70),(R Z4748 u8 8),(R Z7776 u94 94),(R Z1144 u70 70)⟩,⟨(R Z1993 u70 70),(R (R Z5299 u79 79) u120 120),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R Z2760 u22 22),Z5800,(R Z2760 u22 22),(R Z2760 u22 22)⟩⟩,⟨⟨(R u1 Z200 1),Z3854,(R Z7025 u70 70),(R u1 Z200 1)⟩,⟨Z1384,(R Z4862 u8 8),Z1384,Z1384⟩,⟨(R u43 Z2214 43),(R (R Z5404 u20 20) u120 120),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z2968 u26 26),(R (R Z6072 u31 31) u70 70),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z4116,Z7428,(R u90 (R u78 Z502 78) 90)⟩,⟨(R (R (R Z1544 u14 14) u22 22) u26 26),(R Z4969 u87 87),(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R (R Z1544 u14 14) u22 22) u26 26)⟩,⟨(R u45 Z2331 45),(R Z5522 u87 87),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u109 Z3150 109),Z6434,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u90 Z923 90),(R Z4496 u112 112),(R Z7655 u94 94),(R u90 Z923 90)⟩,⟨(R u107 Z1830 107),(R (R Z5199 u20 20) u79 79),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2576 49),Z5685,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3413,(R Z6650 u64 64),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3688,(R (R Z6908 u70 70) u94 94),(R Z87 u70 70)⟩,⟨Z1210,(R (R (R Z4785 u8 8) u20 20) u87 87),(R (R Z7796 u64 64) u94 94),Z1210⟩,⟨Z2046,(R (R (R Z5322 u20 20) u22 22) u112 112),Z2046,Z2046⟩,⟨Z2790,(R Z5829 u112 112),Z2790,Z2790⟩⟩,⟨⟨Z314,Z3882,Z7092,Z314⟩,⟨Z1413,(R Z4880 u8 8),Z1413,Z1413⟩,⟨(R u107 Z2237 107),(R (R (R Z5426 u22 22) u87 87) u112 112),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u90 Z2991 90),Z6128,(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨Z567,(R (R Z4238 u79 79) u120 120),Z7476,Z567⟩,⟨Z1658,Z5000,Z1658,Z1658⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R Z5546 u87 87) u112 112),(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,⟨(R Z3206 u94 94),Z6488,(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨(R Z984 u87 87),(R Z4573 u120 120),Z7675,(R Z984 u87 87)⟩,⟨Z1873,(R (R (R Z5218 u22 22) u79 79) u120 120),Z1873,Z1873⟩,⟨Z2628,(R Z5712 u112 112),Z2628,Z2628⟩,⟨Z3489,(R Z6724 u70 70),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3761,(R (R Z6962 u70 70) u94 94),(R u65 Z128 65)⟩,⟨(R Z1278 u26 26),(R (R Z4805 u8 8) u22 22),Z7824,(R Z1278 u26 26)⟩,⟨(R Z2075 u8 8),(R Z5353 u20 20),(R Z2075 u8 8),(R Z2075 u8 8)⟩,⟨(R (R (R Z2838 u87 87) u120 120) u127 127),(R (R Z5863 u112 112) u120 120),(R (R (R Z2838 u87 87) u120 120) u127 127),(R (R (R Z2838 u87 87) u120 120) u127 127)⟩⟩,⟨⟨Z385,(R Z4012 u8 8),(R Z7141 u94 94),Z385⟩,⟨(R u90 Z1450 90),(R (R Z4923 u79 79) u87 87),(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u107 Z2270 107),(R (R Z5459 u22 22) u112 112),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3054,Z6308,Z3054,Z3054⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z4315 u22 22) u87 87),(R Z7543 u31 31),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1731,Z5018,Z1731,Z1731⟩,⟨(R u113 Z2511 113),(R Z5569 u87 87),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3317,Z6546,Z3317,Z3317⟩⟩,⟨⟨Z1029,Z4652,(R Z7729 u64 64),Z1029⟩,⟨(R u45 Z1892 45),(R (R Z5254 u79 79) u120 120),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2675 u120 120),(R Z5745 u112 112),(R Z2675 u120 120),(R Z2675 u120 120)⟩,⟨Z3540,Z6758,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3598,(R Z6850 u94 94),(R u65 Z21 65)⟩,⟨Z1088,(R Z4712 u120 120),Z7757,Z1088⟩,⟨Z1966,(R (R Z5280 u79 79) u112 112),Z1966,Z1966⟩,⟨(R u113 Z2725 113),(R Z5781 u112 112),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z185,Z3823,(R (R Z7005 u70 70) u94 94),Z185⟩,⟨(R (R u90 Z1354 90) u94 94),(R (R Z4845 u8 8) u120 120),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨Z2176,(R Z5383 u20 20),Z2176,Z2176⟩,⟨(R u49 Z2902 49),(R Z6048 u70 70),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z463,Z4088,(R Z7256 u64 64),Z463⟩,⟨Z1506,(R Z4954 u22 22),Z1506,Z1506⟩,⟨(R u109 Z2319 109),(R Z5488 u22 22),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3103,Z6378,Z3103,Z3103⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4396 u87 87),(R Z7626 u64 64),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1782,Z5045,Z1782,Z1782⟩,⟨(R u49 Z2532 49),Z5665,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3359,(R (R Z6597 u64 64) u94 94),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3639,(R Z6873 u64 64),(R u1 Z40 1)⟩,⟨Z1149,(R (R (R Z4770 u8 8) u79 79) u87 87),(R (R Z7781 u64 64) u94 94),Z1149⟩,⟨Z2006,(R (R Z5305 u79 79) u112 112),Z2006,Z2006⟩,⟨Z2777,Z5805,Z2777,Z2777⟩⟩,⟨⟨(R u65 Z232 65),Z3861,(R (R Z7033 u64 64) u70 70),(R u65 Z232 65)⟩,⟨Z1388,(R Z4866 u8 8),Z1388,Z1388⟩,⟨(R u43 Z2224 43),(R (R Z5409 u20 20) u112 112),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2973,(R Z6082 u70 70),Z2973,Z2973⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4200 u79 79) u87 87),(R Z7433 u64 64),(R u43 Z519 43)⟩,⟨(R (R Z1620 u87 87) u127 127),(R Z4973 u87 87),(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R u45 Z2337 45),(R Z5526 u87 87),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3176,Z6450,Z3176,Z3176⟩⟩,⟨⟨Z932,Z4520,(R Z7660 u31 31),Z932⟩,⟨Z1843,(R (R (R Z5203 u20 20) u79 79) u112 112),Z1843,Z1843⟩,⟨(R u49 Z2588 49),(R Z5694 u120 120),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3432,Z6674,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3708,(R Z6939 u70 70),(R u1 Z92 1)⟩,⟨(R (R Z1225 u8 8) u22 22),(R (R Z4791 u8 8) u20 20),(R Z7803 u31 31),(R (R Z1225 u8 8) u22 22)⟩,⟨Z2050,(R (R Z5328 u20 20) u87 87),Z2050,Z2050⟩,⟨(R u63 Z2796 63),Z5840,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z320,Z3886,Z7108,Z320⟩,⟨Z1432,(R (R Z4889 u8 8) u112 112),Z1432,Z1432⟩,⟨(R u107 Z2241 107),(R Z5443 u22 22),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u43 Z3009 43),(R Z6140 u31 31),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4248 u79 79),Z7483,(R Z588 u16 16)⟩,⟨(R u80 Z1668 80),Z5005,(R u80 Z1668 80),(R u80 Z1668 80)⟩,⟨(R u49 Z2494 49),(R Z5551 u87 87),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R Z3210 u94 94),(R Z6500 u94 94),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨Z1016,Z4580,Z7679,Z1016⟩,⟨Z1878,(R (R Z5225 u79 79) u87 87),Z1878,Z1878⟩,⟨(R Z2650 u20 20),Z5719,(R Z2650 u20 20),(R Z2650 u20 20)⟩,⟨Z3496,(R Z6728 u70 70),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z150,Z3765,(R Z6976 u70 70),Z150⟩,⟨(R u90 Z1284 90),(R (R (R Z4809 u8 8) u22 22) u120 120),(R Z7831 u64 64),(R u90 Z1284 90)⟩,⟨Z2088,(R Z5360 u20 20),Z2088,Z2088⟩,⟨Z2844,(R Z5956 u70 70),Z2844,Z2844⟩⟩,⟨⟨Z389,(R (R Z4029 u8 8) u112 112),(R Z7149 u31 31),Z389⟩,⟨(R u90 Z1454 90),(R Z4928 u79 79),(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R u107 Z2277 107),(R Z5465 u22 22),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R Z3075 u64 64),Z6326,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u109 Z664 109),(R Z4330 u22 22),(R Z7565 u64 64),(R u109 Z664 109)⟩,⟨Z1748,(R Z5024 u112 112),Z1748,Z1748⟩,⟨(R u113 Z2515 113),(R Z5574 u87 87),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3321,Z6560,Z3321,Z3321⟩⟩,⟨⟨Z1033,Z4668,(R Z7735 u94 94),Z1033⟩,⟨(R u109 Z1925 109),(R Z5260 u79 79),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R Z2679 u120 120),Z5753,(R Z2679 u120 120),(R Z2679 u120 120)⟩,⟨Z3547,Z6789,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3603,(R Z6856 u31 31),(R u65 Z25 65)⟩,⟨Z1093,(R (R Z4735 u8 8) u20 20),(R Z7765 u64 64),Z1093⟩,⟨Z1972,(R Z5286 u79 79),Z1972,Z1972⟩,⟨Z2736,Z5789,Z2736,Z2736⟩⟩,⟨⟨Z189,Z3830,(R (R Z7010 u31 31) u70 70),Z189⟩,⟨(R (R u90 Z1359 90) u94 94),(R Z4850 u8 8),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨Z2201,(R (R Z5392 u20 20) u112 112),Z2201,Z2201⟩,⟨Z2942,(R Z6056 u70 70),Z2942,Z2942⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R Z4101 u112 112),Z7278,(R (R Z485 u14 14) u26 26)⟩,⟨(R Z1514 u94 94),(R Z4958 u22 22),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u109 Z2323 109),(R (R Z5494 u22 22) u112 112),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u45 Z3111 45),Z6408,(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4408 u87 87) u120 120),(R Z7642 u64 64),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u43 Z1793 43),(R Z5051 u120 120),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2552 113),Z5669,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3376,(R Z6612 u31 31),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3658,(R Z6880 u64 64),(R u1 Z44 1)⟩,⟨Z1155,(R (R Z4775 u8 8) u79 79),(R (R Z7786 u64 64) u94 94),Z1155⟩,⟨(R Z2020 u47 47),(R (R (R Z5313 u20 20) u22 22) u87 87),(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨(R Z2781 u120 120),(R Z5811 u120 120),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R Z244 u70 70),Z3868,(R Z7052 u64 64),(R Z244 u70 70)⟩,⟨Z1398,(R (R Z4871 u8 8) u112 112),Z1398,Z1398⟩,⟨(R u107 Z2228 107),(R Z5415 u20 20),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u90 Z2979 90),(R Z6094 u70 70),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R u43 Z530 43),(R Z4214 u79 79),(R Z7457 u94 94),(R u43 Z530 43)⟩,⟨(R (R (R Z1624 u79 79) u87 87) u127 127),(R Z4977 u87 87),(R (R (R Z1624 u79 79) u87 87) u127 127),(R (R (R Z1624 u79 79) u87 87) u127 127)⟩,⟨(R u109 Z2363 109),(R Z5536 u87 87),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3181 u64 64),(R Z6458 u94 94),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z958 u20 20),(R Z4536 u112 112),(R (R Z7666 u31 31) u64 64),(R Z958 u20 20)⟩,⟨Z1851,(R (R Z5210 u22 22) u79 79),Z1851,Z1851⟩,⟨(R u113 Z2603 113),(R Z5700 u112 112),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3439,(R Z6700 u64 64),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3719,(R Z6948 u70 70),(R u1 Z104 1)⟩,⟨Z1241,(R (R (R Z4795 u8 8) u20 20) u120 120),(R (R Z7811 u31 31) u64 64),Z1241⟩,⟨Z2055,(R (R Z5332 u20 20) u87 87),Z2055,Z2055⟩,⟨(R u63 Z2804 63),(R Z5845 u112 112),(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨Z330,(R Z3976 u8 8),Z7115,Z330⟩,⟨(R u90 Z1440 90),(R (R (R Z4894 u8 8) u112 112) u120 120),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u43 Z2245 43),(R Z5447 u22 22),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u63 (R u43 Z3018 43) 63),(R Z6168 u64 64),(R u63 (R u43 Z3018 43) 63),(R u63 (R u43 Z3018 43) 63)⟩⟩,⟨⟨(R u80 Z602 80),(R Z4270 u20 20),Z7505,(R u80 Z602 80)⟩,⟨(R Z1673 u94 94),Z5009,(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u49 Z2499 49),(R Z5556 u87 87),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R (R u63 (R (R Z3236 u31 31) u47 47) 63) u64 64),Z6522,(R (R u63 (R (R Z3236 u31 31) u47 47) 63) u64 64),(R (R u63 (R (R Z3236 u31 31) u47 47) 63) u64 64)⟩⟩,⟨⟨Z1020,(R Z4604 u112 112),(R Z7686 u64 64),Z1020⟩,⟨Z1883,(R (R Z5229 u79 79) u87 87),Z1883,Z1883⟩,⟨(R Z2654 u20 20),Z5723,(R Z2654 u20 20),(R Z2654 u20 20)⟩,⟨Z3505,Z6736,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3774,(R (R Z6981 u64 64) u70 70),(R (R Z164 u8 8) u20 20)⟩,⟨Z1293,(R (R Z4815 u8 8) u87 87),Z7835,Z1293⟩,⟨(R (R Z2101 u112 112) u120 120),(R Z5367 u20 20),(R (R Z2101 u112 112) u120 120),(R (R Z2101 u112 112) u120 120)⟩,⟨Z2852,Z5990,Z2852,Z2852⟩⟩,⟨⟨(R u80 Z399 80),(R (R Z4035 u8 8) u120 120),(R Z7157 u64 64),(R u80 Z399 80)⟩,⟨Z1464,(R (R Z4932 u79 79) u112 112),Z1464,Z1464⟩,⟨(R u45 Z2300 45),(R (R Z5469 u22 22) u120 120),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3083,Z6344,Z3083,Z3083⟩⟩,⟨⟨(R (R Z746 u16 16) u47 47),(R Z4341 u22 22),Z7573,(R (R Z746 u16 16) u47 47)⟩,⟨Z1756,Z5030,Z1756,Z1756⟩,⟨(R u113 Z2519 113),(R (R Z5579 u87 87) u112 112),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3325,(R Z6566 u64 64),Z3325,Z3325⟩⟩,⟨⟨Z1037,(R Z4678 u120 120),(R Z7742 u31 31),Z1037⟩,⟨Z1943,(R Z5265 u79 79),Z1943,Z1943⟩,⟨(R u49 Z2687 49),(R Z5763 u112 112),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3555,Z6811,Z3555,Z3555⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36851 ok36851)
