import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s22858 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 98959536488476) (lf 57349) (lf 57349)) (node (lf 7449436175) (lf 130856044986478) (lf 7449436175) (lf 7449436175)) (node (lf 134704470204565) (lf 1099008064067895404) (lf 134704470204565) (lf 134704470204565)) (lf 3547567)) (node (node (lf 1006739467) (lf 6715425577628246376478) (lf 1006739467) (lf 1006739467)) (node (lf 12282380454) (lf 7674584201973245181964) (lf 12282380454) (lf 12282380454)) (lf 7047258181) (lf 878288798956634136)) (node (node (lf 29139004465157) (lf 8322023464) (lf 29139004465157) (lf 29139004465157)) (node (lf 1613893) (lf 1044926383753330726) (lf 1613893) (lf 1613893)) (lf 7449976937) (lf 837769590141796387)) (node (node (lf 104464343359630) (lf 918836585008037946) (lf 104464343359630) (lf 104464343359630)) (node (lf 1679437) (lf 9003083054849314373668) (lf 1679437) (lf 1679437)) (lf 3178765) (lf 6641539518842936737816))) (node (node (node (lf 1335443) (lf 954862082686615580) (lf 1335443) (lf 1335443)) (node (lf 102816485367955) (lf 1071972721200316458) (lf 102816485367955) (lf 102816485367955)) (lf 1720518) (lf 3359055)) (node (node (lf 13758472331) (lf 819742001921966110) (lf 13758472331) (lf 13758472331)) (node (lf 34638576115755) (lf 846767998940528654) (lf 34638576115755) (lf 34638576115755)) (lf 15369543845) (lf 100066497314844)) (node (node (lf 954862087250813060) (lf 837768493180338228) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 7822338331541218279556) (lf 104466222415934) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 68727329415221) (lf 918841538850160698)) (node (node (lf 12148056197) (lf 113256140750912) (lf 12148056197) (lf 12148056197)) (node (lf 8707854109071898132676) (lf 1062952877293404198) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 3391773) (lf 7527082313574408159256))) (node (node (node (lf 11074084997) (lf 102261024309276) (lf 11074084997) (lf 11074084997)) (node (lf 64324987412517) (lf 87970057486344) (lf 64324987412517) (lf 64324987412517)) (lf 1728715) (lf 3440993)) (node (node (lf 927828394254614662) (lf 900806793335734302) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 9224227824150619963546) (lf 6567779561946705330196) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 15638257865) (lf 10939760668)) (node (node (lf 87971199090824) (lf 7379535399074901999670) (lf 87971199090824) (lf 87971199090824)) (node (lf 8486430125394151096454) (lf 7010510435711887654948) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 8389615731) (lf 116561319460928)) (node (node (lf 57727112241189) (lf 950340894362599432) (lf 57727112241189) (lf 57727112241189)) (node (lf 936862535504150670) (lf 1098976173398360114) (lf 936862535504150670) (lf 936862535504150670)) (lf 3326245) (lf 7822257240352062128152))) (node (node (node (lf 13356032135) (lf 112158508154908) (lf 13356032135) (lf 13356032135)) (node (lf 846776247694688404) (lf 7674593206973476683784) (lf 846776247694688404) (lf 846776247694688404)) (lf 843877) (lf 3539313)) (node (node (lf 1712289) (lf 837769590141796392) (lf 1712289) (lf 1712289)) (node (lf 105015911309471) (lf 1044938477575929876) (lf 105015911309471) (lf 105015911309471)) (lf 1941613) (lf 86867861594142)) (node (node (lf 12550660251) (lf 918834387863830582) (lf 12550660251) (lf 12550660251)) (node (lf 1044949476249747652) (lf 9002812838871671652388) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 16779165886) (lf 116561319788628)) (node (node (lf 1053944578863022218) (lf 950349691261059092) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 14027448525) (lf 882809993186279486) (lf 14027448525) (lf 14027448525)) (lf 3408183) (lf 7822347312344609701912)))) (node (node (node (node (lf 155659) (lf 109955994943516) (lf 155659) (lf 155659)) (node (lf 1360147563424301070) (lf 116011094556710) (lf 1360147563424301070) (lf 1360147563424301070)) (lf 1098995421161226388) (lf 3293509)) (node (node (lf 13624270987) (lf 7527082316872943042590) (lf 13624270987) (lf 13624270987)) (node (lf 31339772813353) (lf 747674507715854348) (lf 31339772813353) (lf 31339772813353)) (lf 7852564549) (lf 89620398735384)) (node (node (lf 83418980840616371454885892) (lf 8322285608) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 97926681115943859833552900) (lf 103365502828586) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 1657385143260479568) (lf 918834390481076278)) (node (node (lf 303139) (lf 954865383906115642) (lf 303139) (lf 303139)) (node (lf 59928820162573) (lf 846774597621006374) (lf 59928820162573) (lf 59928820162573)) (lf 3162383) (lf 7379409281792660979736))) (node (node (node (lf 872488965) (lf 100059853537308) (lf 872488965) (lf 872488965)) (node (lf 133603213631667) (lf 114354779979832) (lf 133603213631667) (lf 133603213631667)) (lf 6510288969) (lf 3490127)) (node (node (lf 1171471) (lf 7822257243650597011486) (lf 1171471) (lf 1171471)) (node (lf 94905178124557991190806554) (lf 936826793187803150) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 16040927463) (lf 10939269148)) (node (node (lf 2080563207) (lf 927840484519837748) (lf 2080563207) (lf 2080563207)) (node (lf 1630279) (lf 129754989854828) (lf 1630279) (lf 1630279)) (lf 13724936101522781667380) (lf 102261024383034)) (node (node (lf 1368103) (lf 8322285632) (lf 1368103) (lf 1368103)) (node (lf 8707854107422429315212) (lf 8781587019075087368230) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3522845) (lf 6863008534118911098904))) (node (node (node (lf 11074183301) (lf 113254932676636) (lf 11074183301) (lf 11074183301)) (node (lf 64325255864341) (lf 1098966279136378888) (lf 64325255864341) (lf 64325255864341)) (lf 1663131) (lf 3539297)) (node (node (lf 1171593) (lf 918821191845249054) (lf 1171593) (lf 1171593)) (node (lf 12685099188) (lf 9002749779680795328532) (lf 12685099188) (lf 12685099188)) (lf 7315742763) (lf 819744752982736926)) (node (node (lf 87971199090824) (lf 837769592691966006) (lf 87971199090824) (lf 87971199090824)) (node (lf 57729259970569) (lf 9002758795676143108132) (lf 57729259970569) (lf 57729259970569)) (lf 8255266875) (lf 10939760704)) (node (node (lf 31338833158153) (lf 116011094310920) (lf 31338833158153) (lf 31338833158153)) (node (lf 1712209) (lf 1098981675117740082) (lf 1712209) (lf 1712209)) (lf 3424553) (lf 918817891968090136))) (node (node (node (lf 40134926082057) (lf 116554675683356) (lf 40134926082057) (lf 40134926082057)) (node (lf 9002857884217955877012) (lf 103363220275208) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1892581) (lf 3252619)) (node (node (lf 12013707411) (lf 100062001020968) (lf 12013707411) (lf 12013707411)) (node (lf 105015844192414) (lf 747687708834709540) (lf 105015844192414) (lf 105015844192414)) (lf 7315693645) (lf 102265520603176)) (node (node (lf 156132597514260) (lf 100063880413238) (lf 156132597514260) (lf 156132597514260)) (node (lf 1044949476249731208) (lf 1044925280483213348) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 3260675) (lf 83565568294936)) (node (node (lf 12684976293) (lf 1062965520469164052) (lf 12684976293) (lf 12684976293)) (node (lf 696403) (lf 1071961177536184382) (lf 696403) (lf 696403)) (lf 3277113) (lf 83571205996568)))) (node (node (node (node (lf 1204357) (lf 6442778652) (lf 1204357) (lf 1204357)) (node (lf 32439284441139) (lf 950357389318963242) (lf 32439284441139) (lf 32439284441139)) (lf 729111) (lf 3457353)) (node (node (lf 42333143932939) (lf 810734802667208734) (lf 42333143932939) (lf 42333143932939)) (node (lf 31339772715033) (lf 936852085981970444) (lf 31339772715033) (lf 31339772715033)) (lf 16443580645) (lf 83569326448664)) (node (node (lf 99516071190661) (lf 7600878312461798129716) (lf 99516071190661) (lf 99516071190661)) (node (lf 125908377215173) (lf 12617777208) (lf 125908377215173) (lf 125908377215173)) (lf 202317388120144) (lf 954863182198366262)) (node (node (lf 1351843) (lf 954873077803057216) (lf 1351843) (lf 1351843)) (node (lf 114912724082885) (lf 936839987327336486) (lf 114912724082885) (lf 114912724082885)) (lf 3293461) (lf 711652310450946072))) (node (node (node (lf 1409392645) (lf 954863182198259740) (lf 1409392645) (lf 1409392645)) (node (lf 8929043885775664726162) (lf 129756533588076) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 1007691) (lf 3490133)) (node (node (lf 5301723143) (lf 918821190502973470) (lf 5301723143) (lf 5301723143)) (node (lf 105015911276715) (lf 1062952875682791438) (lf 105015911276715) (lf 105015911276715)) (lf 16040911015) (lf 113260637044764)) (node (node (lf 31337759285257) (lf 7822338320538517733428) (lf 31337759285257) (lf 31337759285257)) (node (lf 5302181895) (lf 1062953976402378814) (lf 5302181895) (lf 5302181895)) (lf 16443547861) (lf 109955995164736)) (node (node (lf 88859811120682653817520134) (lf 954873078608461896) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 100949364644900102929465414) (lf 1098971775351849002) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 3473695) (lf 7600878297068635340824))) (node (node (node (lf 1105927) (lf 918844280247222300) (lf 1105927) (lf 1105927)) (node (lf 134702859460787) (lf 846766899026231304) (lf 134702859460787) (lf 134702859460787)) (lf 14832795852) (lf 3342691)) (node (node (lf 1712271) (lf 927828392979054622) (lf 1712271) (lf 1712271)) (node (lf 35738356244511) (lf 801722101290909716) (lf 35738356244511) (lf 35738356244511)) (lf 15906726091) (lf 86865713848350)) (node (node (lf 1946378251) (lf 927841584031465526) (lf 1946378251) (lf 1946378251)) (node (lf 99135754527523827993837576) (lf 801730897383931940) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 16846315707) (lf 109957605818435)) (node (node (lf 10920940896786378440740) (lf 950340894631034892) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 53331750412361) (lf 104466221613112) (lf 53331750412361) (lf 53331750412361)) (lf 3359023) (lf 83571205734424))) (node (node (node (lf 10268778631) (lf 819741997224230942) (lf 10268778631) (lf 10268778631)) (node (lf 31339772796967) (lf 882808890184990728) (lf 31339772796967) (lf 31339772796967)) (lf 1925351) (lf 3375485)) (node (node (lf 46730922074131) (lf 954865381221548072) (lf 46730922074131) (lf 46730922074131)) (node (lf 21475369022) (lf 103365100175396) (lf 21475369022) (lf 21475369022)) (lf 130307833233612) (lf 13086752808)) (node (node (lf 10551960965571011592206) (lf 954865381221597242) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 5302214667) (lf 936852087592583204) (lf 5302214667) (lf 5302214667)) (lf 3350935) (lf 83567178907672)) (node (node (lf 1548429) (lf 116009886548010) (lf 1548429) (lf 1548429)) (node (lf 1728659) (lf 1062957276816310340) (lf 1728659) (lf 1728659)) (lf 3522875) (lf 837756396002066460)))) (node (node (node (node (lf 1204359) (lf 98960341893148) (lf 1204359) (lf 1204359)) (node (lf 92487031319406406334308386) (lf 950367284923760682) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (lf 581655) (lf 3293515)) (node (node (lf 1207006483456303114) (lf 7527091324072197799966) (lf 1207006483456303114) (lf 1207006483456303114)) (node (lf 35737953443865) (lf 87970460139534) (lf 35737953443865) (lf 35737953443865)) (lf 15906676933) (lf 89620801110044)) (node (node (lf 810731505810817156) (lf 837768491032854580) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 117111747289221) (lf 127554087092280) (lf 117111747289221) (lf 117111747289221)) (lf 16443662515) (lf 100062001127478)) (node (node (lf 1351717) (lf 954875276826345536) (lf 1351717) (lf 1351717)) (node (lf 114912724033677) (lf 1098969576328593446) (lf 114912724033677) (lf 114912724033677)) (lf 3473689) (lf 83567179005976))) (node (node (node (lf 4630683653) (lf 900822184887795740) (lf 4630683653) (lf 4630683653)) (node (lf 31339638579237) (lf 1062965523690389572) (lf 31339638579237) (lf 31339638579237)) (lf 1810643) (lf 3490139)) (node (node (lf 13892706443) (lf 86869740617758) (lf 13892706443) (lf 13892706443)) (node (lf 138001260109995) (lf 87970862792724) (lf 138001260109995) (lf 138001260109995)) (lf 7047274537) (lf 6442737692)) (node (node (lf 84628054252196339615170568) (lf 954862083492184116) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 13490512007) (lf 1099008062188847212) (lf 13490512007) (lf 13490512007)) (lf 7986798647) (lf 113254932701248)) (node (node (lf 1035927981061849222) (lf 112158508318796) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 131405666967751) (lf 1062952877561839658) (lf 131405666967751) (lf 131405666967751)) (lf 3195173) (lf 837753097870065688))) (node (node (node (lf 11208302727) (lf 109959484866588) (lf 11208302727) (lf 11208302727)) (node (lf 103915996881045) (lf 8781388844198808289288) (lf 103915996881045) (lf 103915996881045)) (lf 1585320401457315920) (lf 3441009)) (node (node (lf 1712269) (lf 819754091852234792) (lf 1712269) (lf 1712269)) (node (lf 4228341815) (lf 936830091722686484) (lf 4228341815) (lf 4228341815)) (lf 16040943787) (lf 954852741804097566)) (node (node (lf 3959676955) (lf 7822320307239519846454) (lf 3959676955) (lf 3959676955)) (node (lf 110514274869385) (lf 7674647265562168016932) (lf 110514274869385) (lf 110514274869385)) (lf 208915598835820) (lf 112156629106755)) (node (node (lf 7181131819) (lf 950367282910494732) (lf 7181131819) (lf 7181131819)) (node (lf 5436448841) (lf 134153036005432) (lf 5436448841) (lf 5436448841)) (lf 3162419) (lf 7600977376260437671960))) (node (node (node (lf 13490004101) (lf 918821190502776862) (lf 13490004101) (lf 13490004101)) (node (lf 93696104730989123407855638) (lf 8560145008904202862600) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1925283) (lf 3473789)) (node (node (lf 29139004497941) (lf 112155286831144) (lf 29139004497941) (lf 29139004497941)) (node (lf 614467) (lf 1062939682751217700) (lf 614467) (lf 614467)) (lf 909391) (lf 107214463828020)) (node (node (lf 86441664369572064459407374) (lf 900822186498523194) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 13758980235) (lf 8560145024297365651492) (lf 13758980235) (lf 13758980235)) (lf 3211529) (lf 954846689523630104)) (node (node (lf 2886000655) (lf 116011631378500) (lf 2886000655) (lf 2886000655)) (node (lf 12544308436063486623812) (lf 1062977068025610344) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3440961) (lf 927828389891653660))))) (node (node (node (node (node (lf 90117) (lf 100059182333980) (lf 90117) (lf 90117)) (node (lf 4228177935) (lf 950352990869733412) (lf 4228177935) (lf 4228177935)) (lf 1098999269653364932) (lf 3178821)) (node (node (lf 2885787659) (lf 6862999530218191224862) (lf 2885787659) (lf 2885787659)) (node (lf 12752183462) (lf 8560027917512914272268) (lf 12752183462) (lf 12752183462)) (lf 7047258149) (lf 837753097467224088)) (node (node (lf 46731190509573) (lf 113256140750888) (lf 46731190509573) (lf 46731190509573)) (node (lf 46734412161093) (lf 1062940782262845478) (lf 46734412161093) (lf 46734412161093)) (lf 7449976913) (lf 837769590745808950)) (node (node (lf 104464276209806) (lf 918836586887086138) (lf 104464276209806) (lf 104464276209806)) (node (lf 59928551710733) (lf 765703199876530214) (lf 59928551710733) (lf 59928551710733)) (lf 3195149) (lf 6715326495137909162008))) (node (node (node (lf 1597587) (lf 98962489376796) (lf 1597587) (lf 1597587)) (node (lf 133603213615283) (lf 1098994318964588586) (lf 133603213615283) (lf 133603213615283)) (lf 6510288981) (lf 3408207)) (node (node (lf 13758472331) (lf 837756396404949022) (lf 13758472331) (lf 13758472331)) (node (lf 11585104751532957909018) (lf 846770197963816974) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 1892455) (lf 107214597963804)) (node (node (lf 2080579607) (lf 837768495059386420) (lf 2080579607) (lf 2080579607)) (node (lf 8412634141899923931268) (lf 107764757299268) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 68727329300565) (lf 954865386523361338)) (node (node (lf 15369412773) (lf 113258019799104) (lf 15369412773) (lf 15369412773)) (node (lf 8117504253868195217548) (lf 1071960076548161574) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 3440925) (lf 7822230218754297856024))) (node (node (node (lf 13221568645) (lf 102262903357468) (lf 13221568645) (lf 13221568645)) (node (lf 64324987412501) (lf 103364831543304) (lf 64324987412501) (lf 64324987412501)) (lf 2056403) (lf 3473761)) (node (node (lf 10805698701) (lf 900806795214782494) (lf 10805698701) (lf 10805698701)) (node (lf 9224218816401005428890) (lf 738671706507608084) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 15638241481) (lf 89620801191966)) (node (node (lf 10738671764) (lf 7527109351664846848054) (lf 10738671764) (lf 10738671764)) (node (lf 1646665) (lf 7674593222366639472676) (lf 1646665) (lf 1646665)) (lf 8389615723) (lf 10939531328)) (node (node (lf 31338833174537) (lf 116009215262728) (lf 31338833174537) (lf 31338833174537)) (node (lf 1071971074416656526) (lf 855787295239290930) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 3162407) (lf 837753100017549336))) (node (node (node (lf 891803995215036551) (lf 954876376337989660) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 1098981675319574692) (lf 8560036922513145774088) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 827459) (lf 3178869)) (node (node (lf 936836692953890952) (lf 100059853537320) (lf 936836692953890952) (lf 936836692953890952)) (node (lf 12819325111) (lf 1062952876085444628) (lf 12819325111) (lf 12819325111)) (lf 8389501035) (lf 107212987695134)) (node (node (lf 12550627475) (lf 7822347328837284118582) (lf 12550627475) (lf 12550627475)) (node (lf 936859236700815496) (lf 103365099323428) (lf 936859236700815496) (lf 936859236700815496)) (lf 3162371) (lf 8322285603)) (node (node (lf 1400997) (lf 950352989795991572) (lf 1400997) (lf 1400997)) (node (lf 14027448521) (lf 936853188714823742) (lf 14027448521) (lf 14027448521)) (lf 3424567) (lf 927825092565123096)))) (node (node (node (node (lf 77978150488493595035746308) (lf 112155286634524) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1360147564766511118) (lf 855775195041349670) (lf 1360147564766511118) (lf 1360147564766511118)) (lf 729171) (lf 3342661)) (node (node (lf 13624500363) (lf 7600869293167915466782) (lf 13624500363) (lf 13624500363)) (node (lf 31339772813337) (lf 801717703244398604) (lf 31339772813337) (lf 31339772813337)) (lf 7852564517) (lf 83567380529176)) (node (node (lf 99516071190675) (lf 6863008549512073887796) (lf 99516071190675) (lf 99516071190675)) (node (lf 117111747322053) (lf 1098971778305130538) (lf 117111747322053) (lf 117111747322053)) (lf 202317522370664) (lf 918841538581725238)) (node (node (lf 319523) (lf 102262903668794) (lf 319523) (lf 319523)) (node (lf 59928551661581) (lf 9002812839971183280166) (lf 59928551661581) (lf 59928551661581)) (lf 3178773) (lf 7526983234382605828120))) (node (node (node (lf 1409359877) (lf 900819985864507420) (lf 1409359877) (lf 1409359877)) (node (lf 133603213598867) (lf 116011228954686) (lf 133603213598867) (lf 133603213598867)) (lf 6510288921) (lf 3539279)) (node (node (lf 2080497675) (lf 837756398552432670) (lf 2080497675) (lf 2080497675)) (node (lf 105016045559987) (lf 855787292823371790) (lf 105016045559987) (lf 105016045559987)) (lf 15638257863) (lf 4496818204)) (node (node (lf 3691241495) (lf 954862082686713908) (lf 3691241495) (lf 3691241495)) (node (lf 5302198343) (lf 130854501482606) (lf 5302198343) (lf 5302198343)) (lf 13724904574675183108148) (lf 107214866972730)) (node (node (lf 3691323431) (lf 7600977402648716738632) (lf 3691323431) (lf 3691323431)) (node (lf 8707854109071898083468) (lf 801734195918815274) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 3359007) (lf 819738699360550936))) (node (node (node (lf 13221666949) (lf 116553870213148) (lf 13221666949) (lf 13221666949)) (node (lf 64324987297813) (lf 6125057697579801018376) (lf 64324987297813) (lf 64324987297813)) (lf 2056347) (lf 3162467)) (node (node (lf 14026924169) (lf 918821193724297246) (lf 14026924169) (lf 14026924169)) (node (lf 1564735) (lf 747678905762365460) (lf 1564735) (lf 1564735)) (lf 7449960523) (lf 878301993499017246)) (node (node (lf 1269787) (lf 837769594571014198) (lf 1269787) (lf 1269787)) (node (lf 57729796874249) (lf 6567806592340562624548) (lf 57729796874249) (lf 57729796874249)) (lf 2056435) (lf 8322048064)) (node (node (lf 57728185999397) (lf 1044951121154342920) (lf 57728185999397) (lf 57728185999397)) (node (lf 44535523156041) (lf 9002947954557074407474) (lf 44535523156041) (lf 44535523156041)) (lf 3506473) (lf 927825091357048856))) (node (node (node (lf 9740061028098481635332) (lf 116556554731548) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1098981675319459988) (lf 1044909887320424456) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 1925349) (lf 3449251)) (node (node (lf 945853788618653843) (lf 100063880069160) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 175926223028280) (lf 765702107344224292) (lf 175926223028280) (lf 175926223028280)) (lf 8389501005) (lf 4295295011)) (node (node (lf 156132597514252) (lf 900822184887844922) (lf 156132597514252) (lf 156132597514252)) (node (lf 1663051) (lf 1071946878650089508) (lf 1663051) (lf 1663051)) (lf 3293443) (lf 810731499300290584)) (node (node (lf 1548453) (lf 1071972719723921428) (lf 1548453) (lf 1548453)) (node (lf 1745107) (lf 1098982775300456510) (lf 1745107) (lf 1745107)) (lf 3359035) (lf 86864103194652)))) (node (node (node (node (lf 1335429) (lf 8321826844) (lf 1335429) (lf 1335429)) (node (lf 30240126951443) (lf 116009885696042) (lf 30240126951443) (lf 30240126951443)) (lf 680007) (lf 3490121)) (node (node (lf 42333143932933) (lf 6863008537417445982238) (lf 42333143932933) (lf 42333143932933)) (node (lf 35737953542185) (lf 1062952875548573708) (lf 35737953542185) (lf 35737953542185)) (lf 15638241477) (lf 89620398997528)) (node (node (lf 117108257235077) (lf 7822239241346715402292) (lf 117108257235077) (lf 117108257235077)) (node (lf 117111478853765) (lf 104464342564920) (lf 117111478853765) (lf 117111478853765)) (lf 8255348851) (lf 954870335600754742)) (node (node (lf 1368227) (lf 109957605818432) (lf 1368227) (lf 1368227)) (node (lf 130305886871749) (lf 1044926379994841126) (lf 130305886871749) (lf 130305886871749)) (lf 3375385) (lf 711652312329994264))) (node (node (node (lf 2483134469) (lf 100062001020956) (lf 2483134469) (lf 2483134469)) (node (lf 8929061900174174208146) (lf 130856045215854) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 614427) (lf 3359063)) (node (node (lf 5301854223) (lf 927828389891932190) (lf 5301854223) (lf 5301854223)) (node (lf 105015911211163) (lf 1098981672701820942) (lf 105015911211163) (lf 105015911211163)) (lf 15503777959) (lf 116553869975580)) (node (node (lf 10330428896601853558792) (lf 918833286473154612) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 6912794631) (lf 1098986071956291652) (lf 6912794631) (lf 6912794631)) (lf 16443547829) (lf 112161125400640)) (node (node (lf 100066766635142) (lf 109959485063240) (lf 100066766635142) (lf 100066766635142)) (node (lf 100948774286038799349235726) (lf 855787294702420010) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 3490079) (lf 7822239225953552613400))) (node (node (node (lf 1006706695) (lf 927851479636181020) (lf 1006706695) (lf 1006706695)) (node (lf 99517816152213) (lf 7010501413119470108680) (lf 99517816152213) (lf 99517816152213)) (lf 794719) (lf 3342697)) (node (node (lf 10805682313) (lf 954849988864278558) (lf 10805682313) (lf 10805682313)) (node (lf 4362592311) (lf 846774596413046804) (lf 4362592311) (lf 4362592311)) (lf 15906726059) (lf 89620801388574)) (node (node (lf 3959660571) (lf 954863182198341686) (lf 3959660571) (lf 3959660571)) (node (lf 99135754527527676485877768) (lf 846774597486788644) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 16846250171) (lf 954875282128011340)) (node (node (lf 10920940896786378440712) (lf 116009215295500) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 5436465225) (lf 114361826410552) (lf 5436465225) (lf 5436465225)) (lf 3408175) (lf 7527172385566955733016))) (node (node (node (lf 13490004103) (lf 837756396002148382) (lf 13490004103) (lf 13490004103)) (node (lf 34638441930791) (lf 936852085713534984) (lf 34638441930791) (lf 34638441930791)) (lf 1990887) (lf 3391869)) (node (node (lf 29139004465171) (lf 102261024309288) (lf 29139004465171) (lf 29139004465171)) (node (lf 175926223028280) (lf 855774099891798052) (lf 175926223028280) (lf 175926223028280)) (lf 1957999) (lf 116559171977256)) (node (node (lf 10551960982613777399830) (lf 102261024358458) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 99740291179273090748661770) (lf 1044938478649671716) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 3514795) (lf 900803493189877784)) (node (node (lf 1941693) (lf 12617777235) (lf 1941693) (lf 1941693)) (node (lf 1744981) (lf 1044949475376562256) (lf 1744981) (lf 1744981)) (lf 3350935) (lf 86865713807388)))) (node (node (node (node (lf 1335431) (lf 900818886352863260) (lf 1335431) (lf 1335431)) (node (lf 92487031301390908245950482) (lf 950373881993625642) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 974871) (lf 3342667)) (node (node (lf 9887797112474035109892) (lf 7600878300367170224158) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 11511056563710617616424) (lf 1098966279539032078) (lf 11511056563710617616424) (lf 11511056563710617616424)) (lf 15906676901) (lf 107212987154460)) (node (node (lf 954846693886673028) (lf 7527109350565335220276) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 125907840311429) (lf 129753110380600) (lf 125907840311429) (lf 125907840311429)) (lf 1126034063570387122) (lf 102265520652346)) (node (node (lf 10773348921001831055364) (lf 112156629106752) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 130306960629957) (lf 855787294433984550) (lf 130306960629957) (lf 130306960629957)) (lf 3490073) (lf 83569326489624))) (node (node (node (lf 4630814725) (lf 918836583665713180) (lf 4630814725) (lf 4630814725)) (node (lf 31339638579221) (lf 1062965524495695952) (lf 31339638579221) (lf 31339638579221)) (lf 1810635) (lf 3318163)) (node (node (lf 10671480967) (lf 7527172388865490616350) (lf 10671480967) (lf 10671480967)) (node (lf 7010609527555859234970) (lf 103364831641620) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 7047258185) (lf 10939531292)) (node (node (lf 10330573028832560988168) (lf 954862085371232308) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 15503843527) (lf 6567788577942053109796) (lf 15503843527) (lf 15503843527)) (lf 2007273) (lf 116553870213155)) (node (node (lf 1035927981061849222) (lf 954876377143345230) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 131405532717199) (lf 8781587021274110623786) (lf 131405532717199) (lf 131405532717199)) (lf 3227941) (lf 7379535382582227583000))) (node (node (node (lf 13355786375) (lf 927853678659469340) (lf 13355786375) (lf 13355786375)) (node (lf 134702859460773) (lf 747672308692598792) (lf 134702859460773) (lf 134702859460773)) (lf 1585320401457315920) (lf 3457393)) (node (node (lf 1319049) (lf 837768490630152232) (lf 1319049) (lf 1319049)) (node (lf 34638576148511) (lf 1098959680723943444) (lf 34638576148511) (lf 34638576148511)) (lf 16846250155) (lf 954870333990141982)) (node (node (lf 3959644171) (lf 900819987475267638) (lf 3959644171) (lf 3959644171)) (node (lf 128107132035269) (lf 8560090981101837107236) (lf 128107132035269) (lf 128107132035269)) (lf 2056431) (lf 116554675683363)) (node (node (lf 10994736881380117200906) (lf 950373879980359692) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 6510223437) (lf 1098982770468175928) (lf 6510223437) (lf 6510223437)) (lf 3227955) (lf 7822338305145354944536))) (node (node (node (lf 110511187370117) (lf 954849988058611742) (lf 110511187370117) (lf 110511187370117)) (node (lf 93696104703966975552176150) (lf 8560226073697495678984) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 8929278100447367282850) (lf 3506557)) (node (node (lf 46731190542357) (lf 113254932676648) (lf 46731190542357) (lf 46731190542357)) (node (lf 1614019) (lf 1098968479770247204) (lf 1614019) (lf 1614019)) (lf 16040943823) (lf 98962489376803)) (node (node (lf 105014166282383) (lf 900822188377571386) (lf 105014166282383) (lf 105014166282383)) (node (lf 15772278987) (lf 8560226089090658467876) (lf 15772278987) (lf 15772278987)) (lf 3227913) (lf 83569326391320)) (node (node (lf 7449436199) (lf 116012436684880) (lf 7449436199) (lf 7449436199)) (node (lf 12544182333624451366932) (lf 1071984267280367720) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3473729) (lf 954849988058529820))))) (node (node (node (node (node (lf 155653) (lf 102258474024988) (lf 155653) (lf 155653)) (node (lf 7449403407) (lf 1071972720797663268) (lf 7449403407) (lf 7449403407)) (lf 990909030104334484) (lf 3195205)) (node (node (lf 5033271307) (lf 810734798640676894) (lf 5033271307) (lf 5033271307)) (node (lf 104465887019174) (lf 8781388846397831544844) (lf 104465887019174) (lf 104465887019174)) (lf 7852630117) (lf 837753098071392280)) (node (node (lf 46732801187861) (lf 116554675683368) (lf 46732801187861) (lf 46732801187861)) (node (lf 97926681079912863791333380) (lf 1098969579281874982) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7449944145) (lf 100066497396790)) (node (node (lf 10805829785) (lf 927843784262795322) (lf 10805829785) (lf 10805829785)) (node (lf 59928820162629) (lf 846770199574429734) (lf 59928820162629) (lf 59928820162629)) (lf 3244301) (lf 6862900447727854010392))) (node (node (node (lf 7158066364012550996100) (lf 98964368424988) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 133602810945683) (lf 116011094655026) (lf 133602810945683) (lf 133602810945683)) (lf 5973385289) (lf 3440975)) (node (node (lf 13758472325) (lf 7379535385880762466334) (lf 13758472325) (lf 13758472325)) (node (lf 11585104751532957843482) (lf 846774596010393614) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 7047274535) (lf 102265520603164)) (node (node (lf 3691192343) (lf 900818886352961588) (lf 3691192343) (lf 3691192343)) (node (lf 8412670170696942895236) (lf 114361827065936) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 68727329300533) (lf 954870335869190202)) (node (node (lf 15369281669) (lf 116554675683392) (lf 15369281669) (lf 15369281669)) (node (lf 8707800064226900869260) (lf 8560145025396877279270) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 3473693) (lf 810731502253277208))) (node (node (node (lf 10000375941) (lf 109955995140124) (lf 10000375941) (lf 10000375941)) (node (lf 31339638464533) (lf 1044923083607834632) (lf 31339638464533) (lf 31339638464533)) (lf 1728667) (lf 3490145)) (node (node (lf 1171597) (lf 7600977379558972555294) (lf 1171597) (lf 1171597)) (node (lf 9224227823600260169882) (lf 846766899831537684) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 128108541542600) (lf 810737553727979550)) (node (node (lf 10268868744) (lf 7600896327959819272246) (lf 10268868744) (lf 10268868744)) (node (lf 57729796874309) (lf 8560036937906308562980) (lf 57729796874309) (lf 57729796874309)) (lf 8389615675) (lf 13087014976)) (node (node (lf 57728185999399) (lf 950349690455752712) (lf 57728185999399) (lf 57728185999399)) (node (lf 1071971074416623758) (lf 1062952878098710578) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 3211559) (lf 837753101896597528))) (node (node (node (lf 1122313) (lf 113256140750876) (lf 1122313) (lf 1122313)) (node (lf 1098981675319574676) (lf 8781397851398063046664) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 942183) (lf 3195253)) (node (node (lf 3422724115) (lf 918834384642424872) (lf 3422724115) (lf 3422724115)) (node (lf 12819325087) (lf 1098981673104474132) (lf 12819325087) (lf 12819325087)) (lf 7315742797) (lf 89620801880094)) (node (node (lf 12550627467) (lf 954863183003811894) (lf 12550627467) (lf 12550627467)) (node (lf 1044945627757707400) (lf 855774093315080228) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 3227907) (lf 8322285635)) (node (node (lf 1548459) (lf 116011094409236) (lf 1548459) (lf 1548459)) (node (lf 14027432137) (lf 1044939579771912254) (lf 14027432137) (lf 14027432137)) (lf 3178809) (lf 954846690329395224)))) (node (node (node (node (lf 1106053) (lf 113254932480028) (lf 1106053) (lf 1106053)) (node (lf 1360147564766478350) (lf 1062965521677123622) (lf 1360147564766478350) (lf 1360147564766478350)) (lf 729159) (lf 3408201)) (node (node (lf 7453250302387237781643) (lf 7822230222052832739358) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 35737953558569) (lf 9002812825677532119052) (lf 35737953558569) (lf 35737953558569)) (lf 6778560549) (lf 107212584779800)) (node (node (lf 117108257235091) (lf 819754092523339828) (lf 117108257235091) (lf 117108257235091)) (node (lf 125907840344261) (lf 97867272749106) (lf 125907840344261) (lf 125907840344261)) (lf 202317522370640) (lf 954863182198259747)) (node (node (lf 352291) (lf 918844280247222336) (lf 352291) (lf 352291)) (node (lf 12249124497688531386436) (lf 103365233541158) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 3227925) (lf 7600770210677578252312))) (node (node (node (lf 2483101701) (lf 918834384642424860) (lf 2483101701) (lf 2483101701)) (node (lf 6863008549520194945170) (lf 116011631607876) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 5973286937) (lf 3391829)) (node (node (lf 2080497671) (lf 837756400431480862) (lf 2080497671) (lf 2080497671)) (node (lf 105016045559979) (lf 936852086116188174) (lf 105016045559979) (lf 105016045559979)) (lf 15638257831) (lf 13086752796)) (node (node (lf 3691175943) (lf 98962489475124) (lf 3691175943) (lf 3691175943)) (node (lf 6912811079) (lf 134153036365940) (lf 6912811079) (lf 6912811079)) (lf 16443662549) (lf 109955995140131)) (node (node (lf 3691307015) (lf 7822338331533634011208) (lf 3691307015) (lf 3691307015)) (node (lf 1695823) (lf 846774597889441834) (lf 1695823) (lf 1695823)) (lf 3408159) (lf 7379517368183718068248))) (node (node (node (lf 13221798021) (lf 6442975260) (lf 13221798021) (lf 13221798021)) (node (lf 103915996995749) (lf 6567779555349635563528) (lf 103915996995749) (lf 103915996995749)) (lf 1126020867216195738) (lf 3228003)) (node (node (lf 1319055) (lf 7822347315643144585246) (lf 1319055) (lf 1319055)) (node (lf 35738356244535) (lf 846767999343181844) (lf 35738356244535) (lf 35738356244535)) (lf 7181262891) (lf 837756396002107422)) (node (node (lf 2080612379) (lf 900819985864589366) (lf 2080612379) (lf 2080612379)) (node (lf 99135754527527676485877828) (lf 765702100364902436) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 2056427) (lf 109957605818403)) (node (node (lf 57727112224777) (lf 1071972718918615048) (lf 57727112224777) (lf 57727112224777)) (node (lf 53331750412365) (lf 9003074055346641010738) (lf 53331750412365) (lf 53331750412365)) (lf 3522857) (lf 954846689523925016))) (node (node (node (lf 9740205152082650513412) (lf 8322285596) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1499191) (lf 1071931485487300616) (lf 1499191) (lf 1499191)) (lf 1990885) (lf 3187075)) (node (node (lf 1220629) (lf 102258876825640) (lf 1220629) (lf 1220629)) (node (lf 175926223028280) (lf 801730904363253796) (lf 175926223028280) (lf 175926223028280)) (lf 15906726093) (lf 10939269160)) (node (node (lf 156132597465100) (lf 918836583665762362) (lf 156132597465100) (lf 156132597465100)) (node (lf 5302231115) (lf 1098968476816965668) (lf 5302231115) (lf 5302231115)) (lf 3318163) (lf 819738698689249304)) (node (node (lf 1351821) (lf 116009483894820) (lf 1351821) (lf 1351821)) (node (lf 1728707) (lf 936856487249707076) (lf 1728707) (lf 1728707)) (lf 3391803) (lf 810734797835190300)))) (node (node (node (node (lf 1597573) (lf 819754091852234780) (lf 1597573) (lf 1597573)) (node (lf 63225878470707) (lf 116011094589482) (lf 63225878470707) (lf 63225878470707)) (lf 679959) (lf 3539273)) (node (node (lf 1206980094170578948) (lf 819741997895434270) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 35737953542169) (lf 7674701295563557027852) (lf 35737953542169) (lf 35737953542169)) (lf 15638241445) (lf 83569326710808)) (node (node (lf 117110136316053) (lf 819754094670823476) (lf 117110136316053) (lf 117110136316053)) (node (lf 125907571875973) (lf 107762877497400) (lf 125907571875973) (lf 125907571875973)) (lf 7852679219) (lf 100062001020963)) (node (node (lf 1400995) (lf 109959484866624) (lf 1400995) (lf 1400995)) (node (lf 121510062301381) (lf 1062940778772758566) (lf 121510062301381) (lf 121510062301381)) (lf 3408153) (lf 810731499300388888))) (node (node (node (lf 4630618117) (lf 100063880069148) (lf 4630618117) (lf 4630618117)) (node (lf 8929061901273685835922) (lf 134154580099188) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 1007643) (lf 3490135)) (node (node (lf 9961593097067773902854) (lf 954849988058808350) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 138001528610987) (lf 738678309751390228) (lf 138001528610987) (lf 138001528610987)) (lf 1071984270166769830) (lf 116559171977244)) (node (node (lf 10330573011789929414664) (lf 918833288352202804) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 13893181639) (lf 1071971071261786192) (lf 13893181639) (lf 13893181639)) (lf 16443416757) (lf 113254932676643)) (node (node (lf 126456052375714) (lf 954875277631717452) (lf 126456052375714) (lf 126456052375714)) (node (lf 100949364644900102929465358) (lf 936852087995236394) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 3522847) (lf 819738701508034584))) (node (node (node (lf 2617319431) (lf 954873077803057180) (lf 2617319431) (lf 2617319431)) (node (lf 134702322573477) (lf 7674584199774221926408) (lf 134702322573477) (lf 134702322573477)) (lf 778319) (lf 3285391)) (node (node (lf 1155209) (lf 954849990743326750) (lf 1155209) (lf 1155209)) (node (lf 35738356211743) (lf 9002812830075578630164) (lf 35738356211743) (lf 35738356211743)) (lf 16846282987) (lf 107212987432990)) (node (node (lf 2080595987) (lf 100062001102902) (lf 2080595987) (lf 2080595987)) (node (lf 99135754527527676485861384) (lf 7010564478907416199204) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 208915598884980) (lf 954875284275494988)) (node (node (lf 1400875) (lf 950352989259120652) (lf 1400875) (lf 1400875)) (node (lf 6510223439) (lf 127555966140472) (lf 6510223439) (lf 6510223439)) (lf 3457327) (lf 7822320290746845429784))) (node (node (node (lf 110511187370119) (lf 86865713889310) (lf 110511187370119) (lf 110511187370119)) (node (lf 93694038668630720082395158) (lf 1044938476770623496) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 1892515) (lf 3416479)) (node (node (lf 46731190509587) (lf 102262903357480) (lf 46731190509587) (lf 46731190509587)) (node (lf 21475369016) (lf 936838893184614436) (lf 21475369016) (lf 21475369016)) (lf 7449927759) (lf 10939531304)) (node (node (lf 10551960982613777399822) (lf 102262903406650) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 13893214411) (lf 1062952877159186468) (lf 13893214411) (lf 13893214411)) (lf 3547567) (lf 918817891967795224)) (node (node (lf 1062952877562298508) (lf 14161510560) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 64327403610133) (lf 1062963873886077008) (lf 64327403610133) (lf 64327403610133)) (lf 3375425) (lf 900806791724777500)))) (node (node (node (node (lf 1204363) (lf 918833285130780700) (lf 1204363) (lf 1204363)) (node (lf 102816619602099) (lf 1044951123436044330) (lf 102816619602099) (lf 102816619602099)) (lf 103367511432038938879508502) (lf 3375437)) (node (node (lf 1207006483456303108) (lf 7822239229252087496734) (lf 1207006483456303108) (lf 1207006483456303108)) (node (lf 11511025036863824265240) (lf 6567779558648170446862) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 16443547845) (lf 10939072540)) (node (node (lf 954862087250813074) (lf 7600896326860307644468) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 125908377182341) (lf 130852622024760) (lf 125908377182341) (lf 125908377182341)) (lf 2007157) (lf 107214866481210)) (node (node (lf 88255274414891845003001860) (lf 112158508154944) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 121509793800333) (lf 936852087726800934) (lf 121509793800333) (lf 121509793800333)) (lf 3522841) (lf 6715425574329711493144))) (node (node (node (lf 9463472261) (lf 927843783054671900) (lf 9463472261) (lf 9463472261)) (node (lf 64325255864371) (lf 7674485120582419595272) (lf 64325255864371) (lf 64325255864371)) (lf 2056413) (lf 3375457)) (node (node (lf 13892706439) (lf 7600959365160463040542) (lf 13892706439) (lf 13892706439)) (node (lf 9224227824150620029098) (lf 1044923084413141012) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 7047028777) (lf 6442999836)) (node (node (lf 10330573028832560971784) (lf 98964368785460) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 13893165191) (lf 747687701855387684) (lf 13893165191) (lf 13893165191)) (lf 1999080) (lf 116559171977280)) (node (node (lf 31338833174565) (lf 113258019946574) (lf 31338833174565) (lf 31338833174565)) (node (lf 131405532684431) (lf 103366038847538) (lf 131405532684431) (lf 131405532684431)) (lf 3260709) (lf 7527109335172172431384))) (node (node (node (lf 11208351879) (lf 954875276826345500) (lf 11208351879) (lf 11208351879)) (node (lf 134702859460757) (lf 846767998537875464) (lf 134702859460757) (lf 134702859460757)) (lf 193520556818520) (lf 3482023)) (node (node (lf 14027071625) (lf 98960341893160) (lf 14027071625) (lf 14027071625)) (node (lf 4228341791) (lf 855787293226024980) (lf 4228341791) (lf 4228341791)) (lf 15772246187) (lf 86867861331998)) (node (node (lf 10671579283) (lf 7822338321638029361206) (lf 10671579283) (lf 10671579283)) (node (lf 114912455598217) (lf 8707664933691781955620) (lf 114912455598217) (lf 114912455598217)) (lf 2056383) (lf 116554675683395)) (node (node (lf 12550758539) (lf 1062965519932293132) (lf 12550758539) (lf 12550758539)) (node (lf 6510223433) (lf 1044949469739221048) (lf 6510223433) (lf 6510223433)) (lf 3309875) (lf 918817893310365720))) (node (node (node (lf 13490135177) (lf 86867861372958) (lf 13490135177) (lf 13490135177)) (node (lf 93696104730989123407757334) (lf 87970325921804) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 7315726437) (lf 3539325)) (node (node (lf 46730922074117) (lf 116553870213160) (lf 46730922074117) (lf 46730922074117)) (node (lf 1630403) (lf 91270202982438) (lf 1630403) (lf 1630403)) (lf 16040911055) (lf 98966986031156)) (node (node (lf 87971601793166) (lf 7600977394952135344186) (lf 87971601793166) (lf 87971601793166)) (node (lf 13893197963) (lf 9002947946860493013028) (lf 13893197963) (lf 13893197963)) (lf 3260681) (lf 83571205439512)) (node (node (lf 4228210703) (lf 127557510103144) (lf 4228210703) (lf 4228210703)) (node (lf 12544308436063486623764) (lf 1099005865044639848) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3506497) (lf 86867861291036))))) (node (node (node (node (node (lf 90119) (lf 4295295004) (lf 90119) (lf 90119)) (node (lf 7449600015) (lf 950352991003951142) (lf 7449600015) (lf 7449600015)) (lf 1098999269653364884) (lf 3227973)) (node (node (lf 11476787339) (lf 7379508364282998194206) (lf 11476787339) (lf 11476787339)) (node (lf 35737953558581) (lf 9002749775282748817420) (lf 35737953558581) (lf 35737953558581)) (lf 7315693605) (lf 83567178965016)) (node (node (lf 83418980840614172431630340) (lf 116556554731560) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 97926681115941660810297348) (lf 93469226237994) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 7315726417) (lf 107214598045750)) (node (node (lf 10805821592) (lf 954865382027067450) (lf 10805821592) (lf 10805821592)) (node (lf 44535388872717) (lf 801731996895559718) (lf 44535388872717) (lf 44535388872717)) (lf 3293453) (lf 711652308303462424))) (node (node (node (lf 1089541) (lf 837769590141796380) (lf 1089541) (lf 1089541)) (node (lf 102816619585683) (lf 14161510456) (lf 102816619585683) (lf 102816619585683)) (lf 5973385241) (lf 3457359)) (node (node (lf 1679501) (lf 7527109338470707314718) (lf 1679501) (lf 1679501)) (node (lf 11585104749883086422042) (lf 9002812826777043746830) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 7449927719) (lf 4295254044)) (node (node (lf 2080563219) (lf 918833285130879028) (lf 2080563219) (lf 2080563219)) (node (lf 8412670172895966150788) (lf 127555966599272) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 68727329169461) (lf 102261024309283)) (node (node (lf 1026919682161262724) (lf 116556554731584) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8707854109071898132620) (lf 8560226090190170095654) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 3490077) (lf 810731504132325400))) (node (node (node (lf 13221601413) (lf 112155286831132) (lf 13221601413) (lf 13221601413)) (node (lf 64325255864357) (lf 1062937482117349384) (lf 64325255864357) (lf 64325255864357)) (lf 2056395) (lf 3514795)) (node (node (lf 10805698697) (lf 7822338308443889827870) (lf 10805698697) (lf 10805698697)) (node (lf 12685107381) (lf 7674584206371291693076) (lf 12685107381) (lf 12685107381)) (lf 7315742795) (lf 878300893987373086)) (node (node (lf 10738671752) (lf 7822257256844736544822) (lf 10738671752) (lf 10738671752)) (node (lf 44535120437257) (lf 8781397866791225835556) (lf 44535120437257) (lf 44535120437257)) (lf 8255332411) (lf 8322023459)) (node (node (lf 57727112241161) (lf 950352988990685192) (lf 57727112241161) (lf 57727112241161)) (node (lf 1071970524325265550) (lf 1071960077353467954) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 3375401) (lf 900803493190172696))) (node (node (node (lf 22541666164743) (lf 113258019799068) (lf 22541666164743) (lf 22541666164743)) (node (lf 1098977826827436180) (lf 9002812823478508863496) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 106994141370981130044981282) (lf 3309941)) (node (node (lf 10403094675) (lf 954863182198259752) (lf 10403094675) (lf 10403094675)) (node (lf 12819292319) (lf 9002947938064399990804) (lf 12819292319) (lf 12819292319)) (lf 8389501029) (lf 107212987924510)) (node (node (lf 1279038238836817932) (lf 954863184882860086) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1044949476249747592) (lf 936838887815708708) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 3252619) (lf 711652306021744664)) (node (node (lf 1941675) (lf 950373880517230612) (lf 1941675) (lf 1941675)) (node (lf 114912791199944) (lf 1062953978281427006) (lf 114912791199944) (lf 114912791199944)) (lf 3227961) (lf 954846692208443416)))) (node (node (node (node (lf 1138821) (lf 116553870016540) (lf 1138821) (lf 1138821)) (node (lf 1466419) (lf 1071947978162036774) (lf 1466419) (lf 1466419)) (lf 974937) (lf 3424585)) (node (node (lf 1155085) (lf 810734800788160542) (lf 1155085) (lf 1155085)) (node (lf 35737953558553) (lf 1098955282677432332) (lf 35737953558553) (lf 35737953558553)) (lf 15906709733) (lf 918841536568459288)) (node (node (lf 117110136283283) (lf 7527091336166825705524) (lf 117110136283283) (lf 117110136283283)) (node (lf 112713432342661) (lf 103366039699506) (lf 112713432342661) (lf 112713432342661)) (lf 202317522337872) (lf 954863187500105782)) (node (node (lf 417827) (lf 927851479636181056) (lf 417827) (lf 417827)) (node (lf 12249124497688531386380) (lf 855775192826708006) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 3277077) (lf 7822131139562495524888))) (node (node (node (lf 4630585349) (lf 927841584031383580) (lf 4630585349) (lf 4630585349)) (node (lf 8929061901273753084066) (lf 116012436914256) (lf 8929061901273753084066) (lf 8929061901273753084066)) (lf 1007699) (lf 3424597)) (node (node (lf 43432789794823) (lf 900806791725056030) (lf 43432789794823) (lf 43432789794823)) (node (lf 103916399648939) (lf 1044938477173276686) (lf 103916399648939) (lf 103916399648939)) (lf 16040911047) (lf 112161125400604)) (node (node (lf 1253401) (lf 98964368523316) (lf 1253401) (lf 1253401)) (node (lf 6912860231) (lf 936853186835775550) (lf 6912860231) (lf 6912860231)) (lf 16443662517) (lf 109962102112320)) (node (node (lf 6912663591) (lf 918844281589432392) (lf 6912663591) (lf 6912663591)) (node (lf 61028331806735) (lf 9002812842170206535722) (lf 61028331806735) (lf 61028331806735)) (lf 3440927) (lf 7527091320773662916632))) (node (node (node (lf 7231862348606289805445) (lf 8322023452) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 103915996995733) (lf 738665109437841416) (lf 103915996995733) (lf 103915996995733)) (lf 14832804045) (lf 3309923)) (node (node (lf 14027071631) (lf 927828391100006430) (lf 14027071631) (lf 14027071631)) (node (lf 4362592315) (lf 8707610881700160389140) (lf 4362592315) (lf 4362592315)) (lf 16040960235) (lf 837756396606275614)) (node (node (lf 1946378259) (lf 918834384642506806) (lf 1946378259) (lf 1946378259)) (node (lf 99135164195684672269221896) (lf 9002776810074652622884) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 2056379) (lf 109962102308936)) (node (node (lf 57728185999369) (lf 1098994316682887176) (lf 57728185999369) (lf 57728185999369)) (node (lf 5436465229) (lf 9003083062545895768114) (lf 5436465229) (lf 5436465229)) (lf 3162411) (lf 83569326686232))) (node (node (node (lf 79791760605869319544422404) (lf 810734797835272222) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 34638441930803) (lf 855787292420718600) (lf 34638441930803) (lf 34638441930803)) (lf 1876131) (lf 3219847)) (node (node (lf 15944596496403) (lf 918836583665713192) (lf 15944596496403) (lf 15944596496403)) (node (lf 175926223028280) (lf 90170691354660) (lf 175926223028280) (lf 175926223028280)) (lf 15906676941) (lf 4496818216)) (node (node (lf 1302559) (lf 927843783054721082) (lf 1302559) (lf 1302559)) (node (lf 7181295691) (lf 855787294299766820) (lf 7181295691) (lf 7181295691)) (lf 3326211) (lf 837753097467166744)) (node (node (lf 1941669) (lf 116009618112550) (lf 1941669) (lf 1941669)) (node (lf 1990867) (lf 1044942878306795588) (lf 1990867) (lf 1990867)) (lf 3506491) (lf 819741997224149020)))) (node (node (node (node (lf 1138823) (lf 837768490630152220) (lf 1138823) (lf 1138823)) (node (lf 92484965266054652776169490) (lf 950363986388828202) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 974919) (lf 3244363)) (node (node (lf 1207006482449645572) (lf 7379517371482252951582) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 31339638497305) (lf 8560145011103226118156) (lf 31339638497305) (lf 31339638497305)) (lf 16443613413) (lf 107212585041944)) (node (node (lf 117110136283269) (lf 819754096549871668) (lf 117110136283269) (lf 117110136283269)) (node (lf 125908377247941) (lf 114359947362360) (lf 125908377247941) (lf 125908377247941)) (lf 16846332147) (lf 100066497658934)) (node (node (lf 1466531) (lf 927853678659469376) (lf 1466531) (lf 1466531)) (node (lf 130306155323589) (lf 1071947978161717286) (lf 130306155323589) (lf 130306155323589)) (lf 3424537) (lf 819738698689347608))) (node (node (node (lf 2483200005) (lf 102258876825628) (lf 2483200005) (lf 2483200005)) (node (lf 1482805) (lf 950373883738456132) (lf 1482805) (lf 1482805)) (lf 12765696389844098957338) (lf 3359067)) (node (node (lf 10671480971) (lf 86867861569566) (lf 10671480971) (lf 10671480971)) (node (lf 102816351084699) (lf 801728704534691860) (lf 102816351084699) (lf 102816351084699)) (lf 1908841) (lf 116553870237724)) (node (node (lf 10330573028832560988180) (lf 7822347327737772490804) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 15503794375) (lf 1098992669026058320) (lf 15503794375) (lf 15503794375)) (lf 1103514964915290292) (lf 113260637044800)) (node (node (lf 126455045701766) (lf 954875279510765644) (lf 126455045701766) (lf 126455045701766)) (node (lf 100949364644900102929432590) (lf 1044938479052324906) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 3178789) (lf 819738703387082776))) (node (node (node (lf 2617368583) (lf 109957605818396) (lf 2617368583) (lf 2617368583)) (node (lf 134702322573461) (lf 8560027915313891016712) (lf 134702322573461) (lf 134702322573461)) (lf 778271) (lf 3375473)) (node (node (lf 1319053) (lf 86869740879902) (lf 1319053) (lf 1319053)) (node (lf 4362592287) (lf 103364025581588) (lf 4362592287) (lf 4362592287)) (lf 16040943819) (lf 900809546275553310)) (node (node (lf 2080595979) (lf 100063880151094) (lf 2080595979) (lf 2080595979)) (node (lf 128106595147973) (lf 7231925407792333471780) (lf 128106595147973) (lf 128106595147973)) (lf 208915598884972) (lf 112156629106723)) (node (node (lf 3959775243) (lf 116011094343692) (lf 3959775243) (lf 3959775243)) (node (lf 53331750395977) (lf 129754989428792) (lf 53331750395977) (lf 53331750395977)) (lf 3522863) (lf 900803494800850968))) (node (node (node (lf 10268778629) (lf 900806791724859422) (lf 10268778629) (lf 10268778629)) (node (lf 93696104730989123407855654) (lf 1062952875280138248) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 1990891) (lf 3441021)) (node (node (lf 15944596496389) (lf 109955995140136) (lf 15944596496389) (lf 15944596496389)) (node (lf 565315) (lf 1044925284241702948) (lf 565315) (lf 565315)) (lf 909415) (lf 98966985769012)) (node (node (lf 10551960982613777367054) (lf 7600959380553625829434) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 15772262603) (lf 1098981674178215972) (lf 15772262603) (lf 15772262603)) (lf 3178761) (lf 927825091356753944)) (node (node (lf 4228210727) (lf 116011228725310) (lf 4228210727) (lf 4228210727)) (node (lf 64327135043605) (lf 1071971073140834384) (lf 64327135043605) (lf 64327135043605)) (lf 3408193) (lf 918821190502694940)))) (node (node (node (node (lf 1335435) (lf 927840484519739420) (lf 1335435) (lf 1335435)) (node (lf 133602945179827) (lf 1062965521945559082) (lf 133602945179827) (lf 133602945179827)) (lf 1728711) (lf 3391821)) (node (node (lf 1155211) (lf 819742000042917918) (lf 1155211) (lf 1155211)) (node (lf 1531963) (lf 7674584203072756809742) (lf 1531963) (lf 1531963)) (lf 16443547813) (lf 98966985670684)) (node (node (lf 954862087049461892) (lf 7822257255745224917044) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 8412670172896167502018) (lf 134151156957240) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 68727329415253) (lf 918836589504331834)) (node (node (lf 10773348927598900822020) (lf 954876376337989696) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 130305886822541) (lf 1044938478783889446) (lf 130305886822541) (lf 130305886822541)) (lf 3375389) (lf 810731500105793560))) (node (node (node (lf 10000343173) (lf 954865381221548060) (lf 10000343173) (lf 10000343173)) (node (lf 29140480991253) (lf 738678308946083848) (lf 29140480991253) (lf 29140480991253)) (lf 1810587) (lf 3408225)) (node (node (lf 13892837519) (lf 7822320294045380313118) (lf 13892837519) (lf 13892837519)) (node (lf 9224227824150620029082) (lf 1098966279941685268) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 13282128667113555558440) (lf 13087014940)) (node (node (lf 88520954912905) (lf 837769590544482358) (lf 88520954912905) (lf 88520954912905)) (node (lf 15503777927) (lf 846768000416923684) (lf 15503777927) (lf 15503777927)) (lf 2056315) (lf 116553870237760)) (node (node (lf 22542605918217) (lf 116556554829908) (lf 22542605918217) (lf 22542605918217)) (node (lf 1071971074416656582) (lf 855781789896474674) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 3309861) (lf 7600896311467144855576))) (node (node (node (lf 13355835527) (lf 112156629106716) (lf 13355835527) (lf 13355835527)) (node (lf 134702322458773) (lf 7010510420318724866056) (lf 134702322458773) (lf 134702322458773)) (lf 193520556818512) (lf 3506545)) (node (node (lf 1712265) (lf 98962489376808) (lf 1712265) (lf 1712265)) (node (lf 4228309023) (lf 936852086518841364) (lf 4228309023) (lf 4228309023)) (lf 9224444023324234301610) (lf 89620801650718)) (node (node (lf 10671579275) (lf 918834385984782390) (lf 10671579275) (lf 10671579275)) (node (lf 128106595131529) (lf 8781451909986754379812) (lf 128106595131529) (lf 128106595131529)) (lf 1958079) (lf 116559172304980)) (node (node (lf 15772115115) (lf 950352989393338382) (lf 15772115115) (lf 15772115115)) (node (lf 114912858317001) (lf 1098992666072973368) (lf 114912858317001) (lf 114912858317001)) (lf 3359031) (lf 918817895189413912))) (node (node (node (lf 900803497552822404) (lf 86869740421150) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 12752183474) (lf 6567779557548658819084) (lf 12752183474) (lf 12752183474)) (lf 7852597349) (lf 3383707)) (node (node (lf 46732801155093) (lf 6442975272) (lf 46732801155093) (lf 46732801155093)) (node (lf 1663171) (lf 103365234393126) (lf 1663171) (lf 1663171)) (lf 131407344877774) (lf 98962489499700)) (node (node (lf 104464343359642) (lf 7822338323837052616762) (lf 104464343359642) (lf 104464343359642)) (node (lf 8634004080183119200394) (lf 9003074047650059616292) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 3293449) (lf 711652306692849688)) (node (node (lf 7449600043) (lf 129756533358700) (lf 7449600043) (lf 7449600043)) (node (lf 121510330671253) (lf 1071986466303623276) (lf 121510330671253) (lf 121510330671253)) (lf 3522881) (lf 86869740339228))))))
set_option maxRecDepth 524288 in
private def p22858 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x31526aec3370841356e19a83e306cd35661b6838c980f049421584530276336c6034d5786ea0e9a6aac3350841354e1aa806502893546124824b16c5353e2f685ac9a9b06ac57f4d4b8286051c0868cf498eb149c63a4d0d88a60a446864d498a3a14f26a3c07d028931ae0a681688cb3149c635460f8a1e19643074c7587d231d2634c45318d119ce33a86730aa931d62aa810518e931fe2298c7e9a8b02dc05d80248b5719fc2d5861088bb114c22e4d43829a18426a0c115028534fe22b812302e534f607d8cb69a770f446914d3989e60f742874d3781da33021d0c3e1074134d6335860e9a6710b409d45978b2e19ac2fc82ee9a63192465b85a98c0216a2697c28d19e5176e33485da9a5b06e42104d2b88820f1a694c33507c63322693c0a500490fee1f483fa9a2b03e468a82f49a4b16842fb45e38b5e19ac2f18d089a470cac1a946598cd61962690c28d05e531ae0828c6a9a3f04140b44d1d848605a22b5c00b0c7615aa68dc14d0b6b115c2da4c09824604da310c0ed02d1184622b8c088b3318442cc413d8cfe1882099c13d082204ca68cc5df0be9345e21a81689a2b04dc689ccd90bf13446208840f04f9100e1f5840289670fac2594d0f8c9217fc17a465d861a0e9232dc65d0cb534360928cdc99e3109c6784d0b830a05f40a38143016e042c67a45d78c02175a684c1ab04f9175632e85d49a0f03ec0b44c5f88ae317a203c3eb080d3416168812305de317463b4d0398f217da08bc0f919ce165409b410f822e043c0124d0182c2060a67fc15319cd33f61ba844c990b0b3c322cc850c8933ee2d386470cf533e61718c8299ef01f40a34cf580ee01c401245e1854617842f6c6750bd9177e33f85de8c6719fc319841c8bff18042ff46278cba189a679c2d305dd33c607d813698130b7c6044cef859a0bba676c211057933ae1728c14880f0454203445988520f7422c4ce9817e3072673c0f902d1339620c813499c7083c13f4ca38bea17f433f86470b56191465181728b6b31fc091864902e618042da4ce196222cb41238af099bf19ac2f14cdd885631fc09b8cdb8c823366335859699af19d4339855699ab17f4323864508b9334e33f85df04f1317e62f8172991f114c0ac845b0c7a19fc09182dd191d324664885aa99a315342a5847a999f0fbc2a5851a88130fac2044ccd981e16ce2d98c85990a0bc2665c54f05ca1582664c0bf0781330e1f58cc2998f03340c14cc586521082661c44f080d2f4e5e9824516e133061f5840688070c2c2014cbf8bea0bc265ec4eb0ab132ee1f584029973191c322422d81d208b265bc15302d132d60b485958b421652659c14d024631640b945938b2604da658c12318ed32be25b853c995b0b3c1784cab85960bc2654c3390841329e254848f09893296279850e9947104422e4ca181b6051264fc52f0a6611ea64ec0fb18d70fa46354c9b8a8a155264cc2111785325e2aa8c958ce619d4649c5f705e1324633f863c991f16ac0b94c8d82be02dc0be4c6f884e0fa46374c8b981632261778c878c8a321632385fc9907087413f4c8185c2305263fc42b08b931f60ac854508ae04ac10882db054617b433a85ad02e531ee19a836698f319d43394c7788ae0b440ac817298eb19dc31783fc8c6318fc605462d8c62191c33d85548c1b0d5431686750c1931ce2aa8629181518be335862e98e30fa421183fd184e302a637c3fd026e31b631686750b2931ae1fe862f0cd6168c0b44c698aaa1174314c6290ce5319e1f5853109aa11ea632c6470b65318e61081688b4319d42d04c6185aa303c62fc2ef18bb16ac33f85f498b705346078c5982d2315e2d5867f0b3d066e01d819a8967113c18584048373064c25981b88b37191c2cd4c53832e314a62ac4ad1875314e0748257186905ee0bd82e88c1318ec3044c51866e0d9a530c1c114c1313e0748045023131361a184be98970ce4012409b8106026a624c2f707ee0c1a623c04b0802047a0dcc0610371311625984209853012c6144c4382ca058c01245838cde160a2b1c56300150e7e0c5827104310c9e17d839f064d176617b848907ee0c222c6c58d0cd216121cdc39b072611322cec66d0bb115d609d85750b39310617d8326987f01842104c3d8952131261dc05d036d19460d981b5002e11c40f045c38cda170a2b8c191009a12840d343bd88ce15c4328405f85fa017c1de84af0681085e07282168bcb176433685e498730bec02684a10645164617d804d09420c922b6c1070ada16422e7c66d0b9d0eae24a849f0a790e961d5843b074930de0f58a728b0f18ec2c346078cd2181a61ac519046516ee33485ba8c9b121c01b819e8acf159c3268466986719fc2d54ae196e6092c5704c3181161132308c65d0c2130be1ab8420985b136427f45538aa6154423d4c2b982e060c0af802498530bec200849d064d135626b84d50899309e31f8c258cea18b2611c15f011930862d086298cea18fa2b9c5730c51307e08a8144983b0cd41ba83df0781306e19a83c4983313640f045938b5619fc2c942bd82a60a8a15dc2bd08960aea60bc15d0305303e22b814d181d30560b0817e98270a1c166821104f1304617b83dd07b60c12607c2d518113036282850317f1302e229842308b930260958172980f10ac22c4c0581d208c2601c1890335) (q (ReplayFast.packedGroup 6 0x9dc20d82749cbb00b46014e5b8066300a326c0f9052e193272cc4f907aa0ed24d5c3db07aa0f744d54e57899e13c272ac35f0926010c1924a6b822a330c53584089ca710a422d4e518f8e100c3e44e4180ba3902727c2c71bbd2d1603b8113028129ae29e81450086124c1af832294c703ec6864a5794c62da45a281c314ad298e53581bd0392298a535ca6b037e2e4a726c65b0c8538fe71f8642948b291458081bf15ed392e01f807e9783003400c811a96c330840b54ad59bde33fa568c1ab15f916ae0a68c6b0b56167a560cad115aa2d841248ac095ab091c1228ad495a32f04568824b16a139261ed845a9c8f14742014e45809201342024e4388d613fa720c1bb0962158271fc65b0a193836706863e9c7732ec71d8cc08b2b165465b4e3d998232ec0748e3b8096046271ccc45037538de0c18c2b08920cf41e04e3586fa0092719c449030538c60228047080935167138d450301180e30183069c5f05346f98c0a9c5b30cc6a14e2b87ca0da26f3cde71ac538a619e80bd0781389e0ae817e9c4b149c6384e239bb20c12075c15d01d5388631f8c7e9c3f05742264e1d824a193270dc3cd1c330db41da4c6f81fe31ba2c9c0fb084e05342c94e17829a34fa70ac4eb0aad384e27585450aad37b60598ded02f110de21b867a8b2704ac2c98d628c5b18b41fe4e118a9a15826d1c5bb0b0919de21385271b4618bc33b8c9a9c1f12ac210460d87b21832706c619071d37a66f481389c1702fc0be4137824a04da704c30307f5381e65c845a9c0b077c23d4e0382a605aa700c2d51bff192c1774deb81f237aa318c5a70bdd04862d08630823b0484008811c9bfb03ec3264dfb9b5e0eda6fcc5a1196d37de64d8c790b59182e305800a8c2f159c30b4df589c635a2265c4cb09ee186a301c4670c0537ce2d5863c9be303ec0a68c6398c631fa6f7cc2118fd37b66cb83b69bd70a2c09b42ff85fe11326f4c06506d1379e6488c0a9bcb149c64d4de382b20b740ba4de1899e11ea6efc21d1bbb153c15f4ddb82b20b7469f4dd98c1617026ebc4fd09f611ea6eac14d02e50d061a084209ba72aec5788245162137462a285f29b5b36b40b845f1854617c433e4dcf98d6308422e4dcd8a9e15826e5c335077d372631f8d758b4231e46ba4dc78cf6371665c845e9b870db42f94dc188920e9a6dfc32b1a2936f621183d7060635e26ddc0bd004935fe6bf83fc9b730c9424c83a6898f131c2f94db79922116a6dac2290a3536ce2b7800a8cff0cac33f4db1894231026d7c6270c8536b620c83b29b570f3468a4da9896e356a6d3c2db02b2358a6d2c4f30ac11836181860d07f533961aa835307ee33926d1c0ff0a4e0ff26d0c2e704fd367e20c813a9b3b111c1d443118a620c4465d4d9b85ce15826ccc0190231365e31385b0807b010c01e83a49b2b0ddc23d4d93843e146a15cc2b90899364600e81189b1f0c041d24d378a3a34da1ddc4d507760dfa6c6c3350781362e1bc83a29b13010c1904d8786ee11326c2c123029a05c2613cc2707f1360e22e814d1b0318f461981709aff30946bec63f08b935ee05483b49af30fec612863f08b514261d885090ae715cc32f4d7781ce05f26bacd170aa933562278cd49ae719dc2aa4d7185ce05fa6b7c375077d35b61b683b29ad7309c1fe4d698ad6186a6b3c4930645359627585088b17158c2c54d1586da0ec266ec13d0761335665d853d060212dc1a64cb3871a10c42ab4ca38cea025a647c5350a79319e3218c078cb6144233fc4f9076d19d62b285848cdf14ec1b0466d8522301a335c03f00861012334c05b08410c5e18b8cba8ccb13e4286465581da102230ec38d076204f430e465389d61442328c52d18cd193e14a8d148c9b114c66e464b88a63352323c457196518ee2298ca28c7310ac647419b891a066a31bc1950ca1085e0c782168c030624326417588ae05d210dc18f043508660c7821883b706340ed430585ee0c12183c2f7060d0c2617b8308833f06240cf43b388aa0eca1fec3e907f90fe61f483f888bf114c22f417988ae05e20b8c45702e105de22b8176876f11541db43b188aa0ec21dac455076906760c4819c8be318042f845cd8c02173221bc647086d1076323841c8b4f191c2d346138c8e184a2b2c6690ac915ee334857a8bcf19a42f3461f8cde1992302c66f0c0916e633785b88b9319ac2e446198cea187a2f9c67f0c3117ae33f85ea8ba319fc2e8456f8be615ba31ac5f30ca5182e2f9860a86e718ec1b9457f8c7615fa2f4c6550bd1163e32a858e88cf19b423345638cda158a2c4c66d0b11119e32584668c37193c23344378c7210da30cc637086d107631a841c86e718641b946178c2e0dca2b7c61b06e5002e2b7800a8ad315a400545658aca002a0d8c4a50317062c0d8445988a611626b1c12b02e7115c0b94d618856116e229845a8807113c201422d832e08b22ecc0390bb130ee0c98c3a986b065c61a4c37896230b260cc1951831069e0c881a6863f0bec18f432585f60c9228dc3ef0a3503ae1f880ea8377064c0dd41b7832606da0dac193036906ce0c981b2880b0fac202437f85fe0dfa190c2fb06410c8e17d832286830bf41a041e1832a078252acc3714a908ce0cb8232846b065c11a4231832e08c2117c197045d30160cb8c049abf0b846804c558326) (ReplayFast.packedGroup 6 0x3e4e1bd83c69f2308b40a04d81829a360422f4f8f829a379a7c6c63f08bd3e2e6968062992305346484e0d86da0f342758e0d08bd3e2633d8cb91cbd3e1e0208495034d14661f883eb023d097e28c822e831f097c0c74f8580a63e0e014806c810f021c0f0437f85ca05842a7837e9c83104420c8352979339040c14b7797922ddc11c8bd89f0318f42f58ce3054531be14a8c6e9d533aa46054f7f8356083203fc05900fd2b0e561824316d93df662283409ef703e43234f799b8a197a6e1c4551b853dde07381189eeb0fac1f785369ee700a423e838b1ee30d241824ccd85aa33327b7c14d1b7d342e685815d1d093db607d86469ed7056416881749ed3123c29e4f679d321c127b2c28705d53d8e26184c119a13d860bb841108b53ad62d88db70c4e10341db43178a620c5a682c2951a0938661e78e189c13108c1fc439387263ad226ec4251c11022e26e808a99cb10b467244cb85f2132a328c65108053d7e754845c9ebb095428c85369eb739540218325093a14f27acc64b05e13d5e260833706c13d561438e009ea70f5422f4f518a3a32ba339cc5f05de10d433985f69e9f12f4633462d884618b27a6c22704fd3d2e1f883ef046119761f2865c9e93108c7a24f4788560a3c70043b39b5e0eca19dc33b07813d161ea80b31b6e05da47dc0b311f53ca61ee8f289e8701a4336461b8a3e148c30d4f41824605da79fc51f0a4635a279ec5471ad13a9e1f18ea69e7703841d24f3987aa24da79bc37901190bfe1f682fe9e6b12bc27f407580ea0512799c3e11e630dd41e14f2f88ba18a631485569b5b04f46198435086236b2796c31908093cae16e85b487bf0dd41ef8dca9be710c41e84b7b9be6116a53dca7b16f606fc5d34f2987aa263a793c585012d3c9619d84209e47012c1b14c21984231aa1fec0fb07f93c8616e893e9e3f0b7468d4f1d92e20b6c4a94f1b8026008408c4f1986ea38a278bc3dd07b6263278ac49918813c4e1ba8f118abe0f0a740c04b1d013c3e2fe8cb91ca53c3661983dd0c7a394a785c13d1b553c2609582d502ed19ae089866a8c4318846604f07832e064c1424f058bee168468b4f039c9a143a597c55f165d3c060cb819505753b260918ec89dff38a46214c3785c637341428c3705893bf674d80249df704ac16f8d088bc704ac16f85e30c213be61e98ed9865602cc76c4599827216646914ef7808a046a6efc2e31bbd3bd6308894e9de70b6c2da497787ba0f544bb4ef18ae20ea2777c3e506160e8a6a7cd4f05493bb61f283669dd70bc4692816a9dd300b40ce4ebd90d62164181886092f725ec75e89829b7336e41d14ee78256317a2c6c58d012d15b6072856c9dcb0dac1e84ee3841e099a770c37507c20e9a76fc483033d3b762ff82f08adb15b42ee4edb87161dd276cc4f90ae538c621885548cd70c4c3358e311c8a013a6dfc5b302e50f2e1e58dbe9daf0b5c0598e8a9bbf08746ef82bb032a310a76ac571074938ae185807d1c553b4e1e9850e9da30c2c17e807306c53b3e31d82f0992f151464b45738a1e15cc1db4ecd85ae0bc2765c65b0cf13b260a682d702e535b61e68d6c86ff0dfc2264ec787de1082762c2e31b993b0e24c831e98630cd41f18e9486ff153c61882c109ba0dfa760c4f31b99312e2fc82f485fb0bf46254ebf8b0615e275ec30313113aee07f862c99af0bbc62f85f7086a335a60dc3e318353ae61e780b31c3105e61e780b302f2365c70c441386da04f42f984131a293ac65b18bbd047e2b5a2f8c5f1193536c62348eb0855301346d8418f8092069a0c6c18d031e0aa275bc0e90465022e04581e0980f301c33c4d6786b6359a75ac49909a213c224dc49b034d3ace1ec89789d6311c42784dd188ae3742757c3cd08b536ee05c8dba9d5b127c0d3479b83561e6a755c335082937a618083f71bd13aa63148c9a9d4f0cd41be4c2787ae0c0c613845a9d4b125c708ce571c2213c2618c54f18620b02751ccdb18fd3a8616784f905da143c32d85fa9d3f0bb468185589d3b13e470c85730a19386627c8e189d3704340a04e99832e064c1404e9787de08cc1404e9586ce0d8c749c49318811a8e2f682a28d431a8c35080249ba305646e84e918d921b2c0124d8d87c636326d2c53f1b4931be2938c6e9bd704946f5460d884a1832639c52718e509de12482769c9f0b8c7274ddf85c6377a1b9c2f906e515be17c856e9d031274740419b8312066a6bcc4231af13a3e1118cce9d1b04147034e8b8b6605d271ac3c507860cf471a4c6788b20f74633441587d610821e8c3d106560ec21ddcc3308ae151463b8159082a17ca044c44d01120eea30ec36d0c393a2632c843518e93a1e0b0817c9d0b06140a38c8d19e9381e2118dce8c5b149c3164adb9c0e19ea564cac115b608e456442b3856611325b0cb611cbd3a0e1f682fd08410df605c837d07813a062008324993b109c64e4c9188be32440ba4327808e12641934e7f9a1e302a73ec4ad036939ee2df857f00d539e6036857f0b7d399e733819e8b270a442c94e77896206d273ac05d036539ce02c81b69ce30164737c4ad036d39b6029806a9cd70d0c1f34e6988522642733cda30129399602c826f896206da10cc2a104de0862731c05503153986276847a94d714d45354e5f8846116a20dc4b1187509de1228b7684eb))) (q (ReplayFast.packedGroup 6 0x9c0168037138e278c81689f0800306a4141821b142e09cc0de83eb000a16742db80010362062c50e84611f3a00ec0168a191caa271a000c1bd07d6000402a8f9d1f3e271c2468a1d1caa286210dc23704723d2c5084005800a398c4f84005942a285c13981bd08c2119411a8a1104360e7c0028f9d0b7a0b3c2f4829a846b06a414183ef07e208d416382309cc7285c13981bd1cc6036c4e3502d87d60fc4815c13f023540a61f583f11ded27264f28131139139ee0df802d048a04c473d8f9c979b091c5e64a37871628da810c4971ee928e61c48a3897b309dc1558aa895cb0534745427797b209dc562824715c90ad64ca8303134d066e1c5819a85670ad41594ff181d2046a7e4c62908b537760b08ddc860f0d241834e678066399a0cdc03b033539b60148e6c990f108c6434e97884e3fc21fec3f11d2d0c26246830880ff109c1fe4039891200e2020c04100fd0c5e22783169bd3109c6f44599885a166261bc54f186d104e22a84129d3b0f3c74e4f2d88563022777c44f1ddd0c2601d83089cbb143c7268e5e9bef37dc6d34db5968a35122a8c5511b69388e098806e83371234711819a96d32da46d18fc896d300cc1c4809692c72da40e38b3c92b3113c7964711890e3972386c23f204115a64b289530ad2251c7e6858f85ae22722b4c831020f35fc3d981530e1a1c444ac889d05a218ec17789630c7a18fc61985a118ee3dac65b816b024e04a404080310ad2163c083829311cd258e4b1845e92b306141678cf712b2409e2148f589aff321463f496382a60f541ed83dd12c625744ac8375183a34a405482cf1d162272651c081015e328a63ac42318e9348e0778564990f03ec6bf4175829a05d2625c28f026e33646254b6d8856406c6438e48880b053467343cb88520f2a011c4bd1a45005617d80150046113c65d8b6d089e101221bce13086e19ec2058cb91c9133ee076851d19f540960c28cf6a0470b347754cfb99f6326a6f7cdef1a790f2e7248daf079510de2a2845506da10da7cdc5451e1f0b3c7874ded8166378a613c4f91bd92b0e1738f9a9583108c6134aa995522b0411e824115852dde6a88b769b6f36dc6ea5021848a2c3234dc15902a61a6a807c2d11f1316cc63b4d3b85320bd25b6c53502312b2629a900e95532b04564823b047e2db254fc4291a7528f65548a9f039228f26e4cc7f01f237227aec49f1eb93796141825e8c2f3e246f2432d86560cb430b501f8bd63eea80ec0f91571406e1478cf2a03305f42248d289a2703e468942fd86ce0da418782fca02f0d5c61c5015851e3eaa809c53508114046114827ea01f04542044dcf81da373a806c04b1acd402e3248edd85ae3b72804c1151fd5401e0ac82d11d9d10de21b8e12a00b02246e65003852a03fc6044f7d85ae3db2175c28705d5387e61f8f7c98af05346358c5702e52e661f88e1e970f2e6459e8241170d400658081cb15d1304e2ef8c129fff08cc13f4b7b829a2dea7fecfd114b93e5e16f8f969ff70f941d34d3380d234ca7fcc2df1ef53fde2158dea8bc3178413a4ff598ca369a636cc6d027132661668c98822f0534091811698930e646b34039807231227f9c14702392eee0148387177534966928cac9f0305347674cfb99f632da787c1531f0137666ec819a8c5735c42258d9a8baf175c31542f39e1e0bca7f8c0fb07f50ae619a83e306c50ade15b82b89ae718bc21a8d729fdf17dc17a4d1385ea344c0994fed81da3fae29a8cc29fd303b47f4416781f6059a7f4c51d19853f9e0878cc09fcb05847f1c18502fd101e29a84069da3383c26240e788221172050cf71089210fc1f284b31dde19ac0738f7701423b440874f71889210fc1f2830f014a0e8a0c7c49f031d2eee2408f70801305842a782e50581001e004800704e2086c232818a97532edc5cf81f9155d2d0e5dd81f9175106660cc8b43038e29ea0ccc199039a29ea7f0ce770ac13f7e24784f08bcb08f42f2420d89f208327eec10b02853f6e6448c7e9fb30b4464a4bcd84722f327ebc197032a0b127eac2d705a60b3c4494e67890e399a774c48b1dd13cd621084d51e690b861708c82981b3f546068bf30a022fd27eacbf717f6141c5ff4d77828e3a140648d769fa7057c0be4fd18392070c59f4bd997b22b5a6a8cd51047a091c5a94d5196c609045de4bd99aa22f62630c28718c13f3e0a2828300e201f47be4fcd830a33aa7e5c47b0aa614bc111851a8bcb0a742f28fa09f93121c72d4fc787b6117a7e2c143028e00fc08f4fc388d212b429b853c9f830a2477d4ded865637b2795c1591e553efe08f81449f7b03e46314fbb8a8a0af27dcc42b051e3eac22e4fb785ae3dba7dac42b052a3ece687845c9f63326c076820f0a3a099a7d7cd8708f53eb62ff8cac98bb01840db42eb85a60bac62e8f969f3310ac3258f989f5719242ff8cf29f530a4c17a45f18a8a17c2773c545042217c2693c2871dcd028e0518d269b870f3422d8dc30c793e9e55d8b2d04922c427b1cf630ac13e96249832496130d6c18f42a196420a8458441db8992076a300c24b0c013e8e07281069f43145410d4f9f890606727cec1bd03393e6e2b0844b03053e661478cee826f0a3c09b4f97816604ac0bb4f9589d63a726c5c15d02f919ae03e844f061612cc1f2866b06c6043417e80a11b15) (q (ReplayFast.packedGroup 6 0xe7c486444b889615740bf8b2105b6221210dc1890b8a167c486879f0a9e0b242b6862d023a24ac07d821b157518b62cf8189125a1e7c2b6818b033a054c2e1459f8ada062c0ce81530312167c3e786090f9a111c14d863f08be11641ed87c7097e1f22304c4230cb1167e0c4856d033a171430489550436054c673859f1866112c6b88ddb116d18262b68ad5033917160ce85c50422153c2a5826d045e0b242ae85d985b22f0a2e2c56d031606740a981890f3e24b4090892b0b870a6c71041218242341a2dfc10501f21f322dec00f1b2106760c4854f123215b40c58189033a153c0a684470ab625cc7468971053618fc22c845f12d60f241ea8dcb12dd06760ce81890a9e25ca0cec1890a9e228c0ce8185031615b40c4854f0a7e10f43dc80f91b9231fc316851d0c8225c466c8e3d1fee368449f456d8312201c2b687711032153c41b82c90aba16f413f882904220a245de45bd8a9e152c193822e8437112c10d81868adb06242b6854f0592062c41b884d085604bc29f843d1ebe3aec28e884b197638f42b88d508b731fac63e88028aff0f747a1456d8312206207fc0ff109515360ac8ef28317062c0c4884e831715340c5844b0aba3f8a0c5c18b031222e2253c42907ba2dea0c5c55d031214fc253854f12ea062c4ab83270a9b153425381891352153c71085a119fe25d22b5c2d919d915360c487d083170b6c0c58cec897f029c77744a7831224ba17bc503042f32542ab4189842e153c17b82c9091606241748b210a9e0bdc164821709160624174855b17d2111c17880e1019a17d45f183c3155630cc1d7891d1222369c44541898a9e122c2ad854d0896110c2ae8be9030606245cd805d1c7112961478fda89170b3c169890a81cb0394018856d1f41085e24582f70a9e085c24fc2d7059e220a10bc2cb042d12366638d708917153c164855d164215742ad8327030e033456142f78a9e0b2417b855d09162b742468beb04922f42246c54b0a9a153c2218bd1048a08ec5b78bc30322127c6f28e83188a11ea245c54b0a9e3adc5e18bd1047a08e45f5818f16dd118665b86311f750ff667a8140873f15741cf42f78a9e0b2422582f707fa11846b882d7059e1e14232c2951621118e165827e88c311841fe818688c30b2c2258cc687fb0b2c19382f687db14f47c38276864f153c2a5832708860a0c0a28c451ce50e7e2a5854f02860c9e75b827e85ef0b3c169854f05960b5c449854f05ee1ea414a89491a1e31fa17bc44b1fc50a6e29f843d0b4231e40b48d370aa909ce16b82cf115908d60fc82011745086e1738cc6842f112c0c18443050606c602e8c45036d0676225855d02fd021e10281fb154a021c5d6419b8bd617d20c5cff50bdd062610281fb1556021c5d9417b85a2325a098c4eb180e384a02cc059146e28ea08dc49316110236019803113c101ae1f5841f1e2a3b0c021836680b30e1c51c405786861312022c0db13e900ee1f583f1023500060008a0303d62852000c0011425001e2548006806f0fb41f8819300b20094222844101aa0324046400180022852003c3ef07da123c6f04005899e13fa000c1f1000e00144ea80330076271c0e48001143a3e7c2df857f006e08d2000c03b138e07244ea8033000e00140008a0707d612b462a89df00a602040228e6d025e04c44f18bc1036d01160c485770af216e40ce8ee908c6288c2b1825104ba284407289e28077036c4f8403784ba14f2003c007138e00045038e65144239c450e853d2042140450f4007800e278c0028065039204c40a28794800f00141f583f1000e2754019811f023a00fc025812f138e28640e4848d033a16fc2bf8e6d13be07cc50c848d000a275401981c9033a16fc3048001140e287c7b98c551439001611b8245048e08e44f18a23142214ec50e81cb000e27541f88c4700ae286400289c6800f011428c4005a042287c29d8a1d0692066a000c1a90002001411b823904360ff450a82ab142100160de83eb000a16fc2bf8007091a121c24584831432287c5118a1d064e39544ea89c700660154036806b068604c474089e2800f001c4ea81f11429001e0028037143200ec2df85b70b3a170c00081bd0312001c0c5405787d60fc401f8257023d001e50a89f105ee18240d889e3000e0a6c1398a22800f06a41408a1104e2001c07282170ad60a7c02b817b13bd0a6e1f783f10556094411942738bb20e1c06e8a1a83630fac1f8803f2055062e0028037143200ec2df857f0b6e170c00081bd07d6271c02a8e7b00d6278c0978a15023a093c50882710316129c1cf406f88820fac21c81b0806f16fc2bf803713aa09cc00083eb00de0a6c4e38e5506ba362450e8397143e14041cfc55f14410a6e01981bd07d60fc402a8e7b00d6278c097811a84e706f4021804b138e08d64f181311cda277c06689f080df00dc4ea8033037a01bc021804b138e278c02a8e7a80df170431a85bf0afe11041f5843900de287425284bf068606c66dc832080df0fac72a8fa5138e0d0c02a806c806f170431a85bf0afe06f41f580470362286c01b8a1d1caa3e944e38343005a01540378e23025e40a44f141b1808e0fac6248399143a0c842528c4c806f0fac1938507143d001601b80048003000401bc48b0906288c29d8a1c800300042e285b903520a0c10d80059f3a) (ReplayFast.packedGroup 6 0x9fc14182270ad312c40db8e73001a3efa202c2d71d9d055e0ab81551255055e0ab82df0ad1055e0a6863b05e205344a98d630b5e30cc66f863d08ba103c7e088fc805700ac0ab883f10961de4215845d0c9217fc20282e113fa2082202c779109610ac22e86490bfe3b343fd4157880a055c215897108ba19242ff82f5053223c2202c02b0b1600ac67c815718fe18f431f8649186616842ff84051d9227f444644059256101445a46b381ee348a0abc02b0f82055c2c5cc81051703346af41578f9a1e3c0aac2d71f0100ae3a9828b10ba00ac4a38fb912e100ae0158c7f0c9217fc4a982f50532239a015cfb900560b942a78c7f0c7a17440b088fd0356332c27982c705820754084c20901523402015c125085608dc46386b30d6e212c3fd845d051e0b54751863d181204ec2da8c33005605540ab8f090212014c2c548c798fe18f46198d431f7222d242ec7b30f9a217416982f10bfa32e43ea485d8ef21f343c782d51f010a2e463842b10ba2084418828b1f66212a42ec8c710ba31fc3208cd91fee3ee449549139c5a18f2463c7530ef21ecc3d187cd18c20a1c3c78fab0fab117c22c83d50faa33a43f0485d98fe19242ff89530fb727f448947538ea6231c4f689988ea726643ed875312b91f6e42e893112fe0b9c4db8545136a3c3c63f84590fb640944d6493192623f343ed4931936a10ac4cc845d0ea619244ae85ff05c224c44fec29505e927e6172854f02c2107c8028d008eab0a1c1668dff19de10442078c130be91d4e4db89b513da231c3a9893110ba1d5463f87db030a33ac4bf89f78a8a16ca3aac85d050e27b446386410c9233642ff8ff71eca33bc3ed82cb1fca25fa3a9c9b513da231c3aa87531a163ee43ed49f18bfe406a4f7c07d1ab527b64da82d71f022172072c1531f76326c65b8e031a3a03924f4cf4d1f8916fe0e08a5a804710b403480228613376418440ff8b7e03fc3b849e793ce0a54143879693cf238c145879893c70f5c6db49e184922bea4efc5190841275600c800d023d274e08280f90f811936091864c939f00fc08c49cd82b2353c6d349cb9396400457e49cb93962c640de8af6939707040e28aee938f2c4452181cf164d2716091842b1b6d270e14189c18c56106c0c040079382001c6708c531ba5001e00389c196222c3c11c823d04762cb4578818f157526be0fe8a98931b112421f81ed1de1058e2248163188e0ea248ec27f0369001e4888fa7186a0044003491180923adc23681a691b3054c2f84795889e32ea2cfc14501a6050a046c08d10fa21cc3f588710b3e1dfc2a288750b6621bc2f28879201221ec6428c0a8bcb384c2dcc3db1b8d16ce1668ced03363d922cfcf9910e902360b7808d0b7204ac2d9859f11e623fc6078c330bea32b22cfc14d0b3e0af46d38c330c7a16b463c82db029a384c22c8de7193623e447b8e4711f916e647488e1200e238a2d9c805100e0b6c7c4459f91da0b5462d8c0f01da30cc6f3863d11e2117c7f583db11dd023604688db11b2237415ecda705b616ca046c08d0f2a16e2046c8e90b721e5447088e30a8a2b54168808d197e167c2f58411024e0af42f28f5e8b7316e4402479598c231f4476463586461022052c449087e02941f080bf0746010c07143a186ea0e82318c3db1ac9131e2a184c70aad16ee2a782c48907387c140434f823a3fc4131419d9faa067416c82df114506767908894811b0564168863b05dd01566928d3c807710b469a8cd91b3e0d3a013c2e51bb9001e12a8eac800310843188635019a108406480270002012c0a3803a80030344062844108720e9c0f780cd087203140688441074e079c00083810192001c62a8055011a020c4fe89ed033a067e24181cd180501560468083138a27044e580970b0a16ec76f8237049640844e74007819a03244e1808d019a10e406280d108820e9c0f3800101060e043ca800700de0d0c4f78055019a27b40df819e800f02340f3800101060e04009800713de01544fd89ed13fa06fc1a5819f812e3afc7c140278c6a033421080d1018a03240cf8013004e27ec1c489ff03ce01ac0008c55000e1e564f781fb14011a8e1ed877a8af727a41c489e6890f13e43bb4027884218d4066802703ca27d20cfc3eb1d2a01ba013c0c9019a0fac154800101a227d40138083138627b44ff8029090e025c2c285810b76173c0cf81db046e0a7c164402781060fac1548f151d8601ac00980270686315400380970b0a15ec4f781fb139a281402a81bf00d918d606680d1084227ec2108631018a03442208439074603241b180cd0882270c4fc8347070e26344d789ab077e02fc45d82d70abe27da318c0c5019a274a112c2250a3518b62278cfc8bc3113c6ab45d9852a40722e2c4950989167e0a98dd518ae16b411d86a28adb039c0b9456b81da191a150c2a1161d12fe1448211097d152e0068d98897f0b640d585e0873f17ac2b5432785ba118210dc3e1077d06766d1809683170f6c56d8e12831306742a5854f05920e7c2ae818904da084411785d8831315741cf821b0ada062c0ce815303120c9c29f895518ea254c223829b0c7e117c22c83db129a12fc4a7444b88523d7a1cfc1890436153c164856d031606741cf844b121a24b40a98185110a369c16d8de70b5a0a6c495444b84361574193439f8896)))) (q (q (ReplayFast.packedGroup 6 0xe0407d842705ce3c1c1f9808918fe321c1ed863f0c8614746bc85a10cb634f450b872b12f614f425b8ca51ec5022602a80fb05ce262c275806b1586060c279814b193a05a428e85a50cb632bc509406b815202fc74e8984809f0e041738f0705c205842a78d01182a332c08e82ff018602ec06380b7019e02241f889d10af6009470884cf1fbe01ac0d2804e80171b9c437800b0f021e443c184230e491e060aa856f999a1ed2005c6e710de002c3c987910846117474486490f0217fc67c8cad0f09002e50d81550015133665687c4801705341f487e90d2a1a443e182d10a8a28e407a8103143a380c76b8cad15ca17d404080ad0bd6374400582a5099a15ba51cc2d1029a28740b44a1b943628de2118a11a0161172437cf7d10de03ec2138a1118fe18f431f8641027a16846128c7919b23a5c09b83011142226468b816902da155c219808f09c20e941f283e11447225c44d8a2189f20f42508c0fb084e312c44f486f9efa109c5088a2118fe19242ff82f5052a0a644374a2191ae3a244474a119efa284463f863f0c9216842ff8d3d19f20bd414c8872942333e450848d187b61432373c6e711a2288446b8a230f21165e1478597026d085e27582169447109c74480fb111e13ac51181691a2e052c2ab867b1c9e166c09b889e944703ec21385a30b4233642fb813705e2227c1658c82944323443738f7d1437286c3f44a1f85ae28762d08c9294370b5c6668f6f0f6a10441718c831d121e9250cc51d1979284e275850a91a31b9c4688a110f0a27343c94a11942216842fb8cad1155284669e88aa91a33df43f482d705e2340c43fce130f851b9e211845d0c7a18fc3208649027a16846128cd90bfe284c76688d11d2e03ec37383cd142e13e46d5887f08320a6467848d187b62842373c42308ba190466c863f18f230942d0807f1d2e03ec28e8301060604dc3738d17142e0e142ab46e791a2230c45086e50dce0f8c19a83611d8a15442618dd6942f345c0b6838b1f912846211845d0c7e16843c984eb1422285663c861909d632f41fb8cb29427108c22e86490bfe32b4211845d0c7e16840aa8785115a0f6c07d84eb1423345c7e44a079f763ec465b458f85a6163a502c1ad035e35a2501cfd91c25251e0a99022919b2334709493781f205b2264cc7f0c7a04f470d8fb5126d119e0798d68842b054c2a282cd19de16cc2fa85f70bbe17ac63c8fbb054a326c2ab82150992139c295866308ce14e40d7827c820f251c083896494032cbc59a49ff995a2622333c5a10bda199a4f6c1231f6d273670986159f5a19f22bac02300d215d430a49b780fa30c24dac4b713dd26b62148b7a919b19c427c8412917f0f6c2758206911b1f9c56a893a840f081c286485d8a8a3f2215ec2cd0422217417640e58836060a015c0e5057a18cc015485d83360a8a319c2e71e0e3a0c31947d59d321e3e7418d0a8de714f40a28e71050518ce17381851a8a01dc0a3402b8056041c15e80e50f1e0b343aa802b057a03943a981850c6606147418d0b028e11bc23a819303221bcc0ab89ca8c670a7c164863316420dd41f080bf1e211e8e2af8b2a8c673ce44638cac885f10bc2a48d69025a0cc4319478f820e054c4d385450e821cf4685892b097e23f215ec7530056039415e878f025e1e8c46a82cf0a8a09b40a98453197e1c3c2f5845d08be11647dd840b07920f5445f820f0be62334140836b07be38a427e81b68f47039415e802b200e1e3e4d388b504da0b74097870f08ba1164208899118ae1d860768d46857b00ac072812f020e1d8411b878f059a0af446a858d8a8a054c65f85eb054a3eec0a98cad03ae3bac2fb85a1196e00c42c642bd857a041a3c7c1070ec208dc0a9829f116a269c78e8da7025615142d68c57139a16842f6816b1f7600c4041858d8b1a3e8a3b0c7610eaa0af44464761916a24ac63e89a6888f10f422383a28ebf0f841d246b38ebe1d84685415780fa1312072c02b02ae039463f86490bfe18fc2d0863d0bd630cc0a98ddb195a22d44d3816902d61514173873f0e76054c13f820f054e075c173828301ee025c2c289c30d660334028826f1585039613687cd059e32b42fa85f70bd6168463c80e50fcd1c4e16e870f8c7a18fc2f585a10ccf31e407241578ea600ac083870f18fe18fc63c85a10c7a17ac0ab823702a60b6425289a70a8a32dc70185550aae3eec15280f7090a08540eb852b0cce161c04b470f82a61f3416c8cad0bfa18ec65c87d50f1d055e0ab8ad51f3224aa0abc7a30eaa1f32083c10712a500ae0158157107e1c3c418884b05a61c4c407472585a63d620abc1570056217439288a8933304440a2497f88be19242ff893185a60bc2392c7250e4621ee0c28d77028521760a6840512e11b66059867e82af00ac3a981570db21c3e67c86b68db7061464046d990f624c47e6870f0db21b6c16982f10bfa32e422c845f117e0f5403e885d119924c639e87411a1622d2389c1ab051a24c4690470f8e261c3c685889c90f725fc7e6889d111a257443d497f9f9a22d24aec2d3050e3d940d589318bea17f42ef8cb91a221172473c28d15a1055e01581570ea5231e6e285fc82af055c67c815702aa1cf43a089531a8630cc31e845f08b20f544c8899f00fa21766ad83df0952130c27d8fca82af055c35bcec505c6) (q (ReplayFast.packedGroup 6 0x107431f8c79184a168417882cb05ae09cc13f86cd0d9e014428e82571c1232f42ac8143028a167c18088a709c203741d24051850614f437984ad01da06dc1fd81691a2e05b4028814f02a2155c01a856509d63c9a20ec42308ba19242ff8fd505e10e1e181842308ba18fc2d08e8302ae18cc211845d0c9217fc65682f11262122c265894a82af06146858143028e11bc23a8193032203b40ab89cb196e1ba2181cfcd07e60c0c35b842308ba19242ff89311d9a13da181cfcd08461174321865b0c9217fc67c83030a6614bc2a7893105e20bd416582d71b9a3f8436586c910e213cc6eb889b07aa0b1c20e430399f23f34211845d0c86196c32485ff0a7a3a3c0c6c4b71262063417884c305960b5c6e686cb0d9213cc6eb850f07aa226a0c6c93105e20b2c16b8dcd1a72225a096c44502f904a6005812d06060fa41c38457029a0b5c76b8dbf05e23a2c09381290bea17dc05585a118f2347c0b4893d1242040c263818c870f0e1c319888f1156235c1678527192d0e1e16483870ace227a1c3c1851d06050c00386fd1aed0c0e181814d0bce0e1c1718ec504fe089c1f9856905050e1e0a68a1f1a3e2452181cfcd111e235c08285271aea17dc7d4887c825b002c1c385db025a05342c2827313161d8c3b28dbf05e23a2c77584110832049c09485f70bf202ac2d08d35196e03b408181451a8e15944848065060626ca2c2c14d08ae0fa434280ed01ea040c0a28d4700ca0b5c76b8ae51ede0bc477580ab015a104420c85f50bee17e463c8d35098e0634394872711e625e42b28303897a0d442c28303012d06362f5814d07d215145018dd1031a0be46d94685829a287c0b445db9d0618cc685902508de11d40c987170dea1d3c262828d035612f45c9412d846e181c36e86e11156235c6568153059e151464b85f50bee3bac10b85eb0b423eec1528cb703ae03d408180970b0a176c7d0826d0259181e0c28e831a16409423784750326064437a84c513950e1e67c8607029a179c16b8e8b1dd60bc438a87191ede02ac05685f9143e104420c81271a6a05a40768103028a351c2b288e900ca256c2c284bd06a60d441c380968c0f3f3467c889f05a6235c49885f718f21a1428e853b0ab213841638607181a21f407080df138d1a167e68cf90a7a227c1638e7d10fa0a3430ac1ab1719181e2af82c717a20a3443e42bd850e0af22f3c2d5025636fa2b3c8d7115627dc44744f7913e220445084cb820a3892251cecb0a190c167b1853c83370dcc265408992ee25e44bb83d31309015623b84fe8017002c04480550336108c22e86490bfe0c144988cad0f510c16211845d0c86196c32485ff060a0414244c2e50a9e05845e48ccb09e624c43ce82f5058e1e5c20e83db07ba0f543d787ad19d21ec220ec50f039e071452e8aff01ba2e72182cccb09e6108c22e86490bfe0c141fac9310f6d0c16638842308ba18fc61283fb0912190c32d86490bfe31e42d08e251a2e05b40b48557006a054427580970b0a179c3038305182224c417a850f097a0a720cdc00b00aa02240cd87e90f6a1f0c34a86910d0604b430a4333817e3cca096c10301ea0b342a2815307d224c44a38c970bea17f41fa851f0a4617ac15281d903ae025c2c285650ace014409681ad094614e419984f703761074505855f141d1a0e2a282cd042d18563da87c309eb0b3450e8cb68337002c02a80890f6a1a4c34b83f305ca332c3f484f3033611443ee89f912620dc42fb85fb142a196c1e483cf07b2284c3f187d7096e02fc71b807906cd0dc616989311e0a085a0cdc05501121ed416982e50a9e05845e487e9126217dc0cd810506e21e92246c50b1ea215621b8c2c70f362e6a0cdcc790b420b941f98d1702da35d42ab808f0a4e13843d282c7004e2b745908ff100963cea02ac089084e03ec0d2805518fe18fc32085a119b234f409b894b190e31fc31f8c251d2e122418080fb084e190466c81370b4234f4380870318f218f409e851f1a2e341c0b6855708660544047803509c213ac2718943012e0e942c283e107ca159c4a2894109ea0f4202ac19b00aa25220d2c2e503490dbe657850a8337109c07d8c4a81130b9c044858b091a18540cd842308ba19242ff84cd0846117432485ff195a1b9c08180f50846117431f8c790c7a04f4341868510fe02a405f87bf07aa13e472c83b708620dc41b7832f06623cfc2aa487f85ce0a0c561818309621114437cc3f036d1f1625e850e8dcf108c22e863f18f230942d082e702d20fec68b816d02960c04373855683370b9c044858b0fd21f0c13f820f059e32b40cd8fba8e57349465b46158fba1f7c3de84231f361172246c58b01121234211845d0c9217fc31f83db0c2a285426646158846117431f8c250b4232dc1fd8a170f8912362c5808905ff1fa43e1861510fd0226044858b05fe1cac246478193fa248a395c72b18fe18fc2d08d3d0c9217fc69d88f48e5731fc31f8c251d2e0c0463c85a101f60b9c68b8d0702da155c0a586e7811e13846b881830af7033c1d2448d80aa03ec173857b02d2052c246457b8b4217dc17a829911e5008e1e9802285ff0b9c67180fb05fe31fc31e863f027a168469e8169029610cc0c180a9017e39644be42ff937226041678460834b34040668c14818712c4141408981f60fcc1c08451009e) (ReplayFast.packedGroup 6 0xb940b081511792055c17a85f70bf6168463c865b035e12dc29e851d197a25a448482d30dd106be509850f0a1624f41c48936835b03e41b841519266257c4dc87590eae0a1c07c812505a624c4689864f0bea17dc20785df0b4231e46ba827d04f2339c0b68d170a4214940d781ad042605440148df50aad041e11b82e10a6a3a3c083848d06223f341ed845f0c92190c2ff865b09110c462a7816105ca3f5c6658fcd0f5e1a3c1698f5905e210a42fe87d31972117c1ea87d9017e36346eb843b062112361708535091a31fc32485ff0c7e31e430c85a1085634ec2d3893111d5169e1ed84eb1f9215d66598d1709930c0432a448d98fe19242ff8d3b1262239220ece3f08bd041e7e682e5199613cc170854f02c22f2420e84c9020e1ed427589310bee17ec63c865b091913264b482d309922422083cfcd05ca0b8420e82e1020e0bd42fd865b0bee31e466584f309d6123220ec7dd12be0a3c169841c899306ac1638b9a883b0b1c5e84107851e0a64474404f80be002c3a9804f083a15d4083863305ce132463f863f0c8631e432d86ff111a2622083c2c9020e169c0c289f51a5a2bfc2d987550bca24ea2d9c1ab11e1169e2648f99026e274c48f4575927226fc4c38e130a8a19ec2d985a7020e33fc31987e4883b002c0278753083a15d435982e7099231fc31f86490c8631e42ff865b13fe1bfe27583db0aae369428644c989921f9a359c753009e15d40838fb90dfd15d674186b30bca1c8c68544c98bca1f0220ec00b137e27344c3404f8ea63f3466584f3083a013c2ba8d5f015202fc26487e10fce0f3c7ca4575809e10747e687530dfe31fc32485ff1f721f6a027cfcd083a11443a98939137e1f9407c804f06e2259220ecccb09e63f343a982e1083a15d44b38b6d0fcd15d62ba86ff8f660f6c4bf457598fe190c32d84af89d6234220ec2e105ca26fc4b284eb05a6107416381e717cd112e2598cfb08050dde61a8e3c826f0a3c70e405f8016017c0c283811f9a18cc09b83eb20121b341648aff000e112c0a180ed045a32dc58785a10bee0ddc1388cee8897242c0d588da826f18cc7e6802b0aea261c08386070a8a16cc49c405f895e0e0438183eb002a0c5c09b84010e32062422582e71e0e1584210805f0a5a1d346eb871680bf113c2018e3b00be305a225c7290a3a14b43a686ff0f6e1ea422587ac8dff1bfc1668755192e1e9a3a6c44f062e00541f584b306161d7478d847b0142361a394c44f1982100c076872b0dfe1ea238ccfeb0a6a03b4201872b0dfe1d6c3d446ff8f761bee214872488031f0c3f482cf0e563fa464b413787021c0c227874d080231fc31f86490b4217fc09b814b02ba05a471d8c3501f23ee46d08377995a242a09bc189089e0fac67e844d06d60ddc37f8c7f0c82336431f8c790b4218f409e842b0df6147409b80f91f72245c64d890a826f168465b81371aea252a37dc42b089e330420180ed196e04dc4a08a21128910061c087030e9a113c200815d1c7630d46d082c90e321bec394828f15ad1c660768f770e523dc438c440187021c0c3a68189089e0fac67e844d06ee100437fc2e70ac2030c27f440187021c0c22783eb0e9a062467e84010966330c70f874f0df703e448a89210df61bfc10a893c8e9f097c1648acd15a61ca41388ad688030e04381844f07d600543a68189089a0ddc18b80ed1e361ca43a7852d080211ec38c875d87ca3d5a3a7c4030e311d361f58feb0a6a03b4201874d02961d6c631874e8eb70fac3a8c6cd08ad1d36076874d0e9e10ac63f863f0c8219242d08cd90bfe32dc09b8d3b11c11d3e07687190e511d361738457030602fc70f47298e56252238ccc4b085a25e43a889b30e9a0852381c00b00561d743ad85750e06261c65682cf042a17d408385eb05ce338c7dd47179c3e115a10ac00b051e049410a44af82c20e0400582e519961c04257870307d61c5a381c02b0fc912be005858b095d15d601589be895f332c38185750e320b943808381005625944d8893105a60f942fb85a119ce24e420e82c7185a2c8425484af01b60d9a2bac2e50e020e042168719005626ec4b283d3051e04942ba89048e4f029c05b837903ba308a381c4330e06029c17281610a9e3f5c38c87268d9735d43654727886a3a0c1c0802b137e25944d8893107ca17dc63c855709c20e941878cc71a891c0e1728701199613cc1c087030e330fac66582e50e02058438bc44f1e691c5625784208e0700ac4dd896512620cac1e98cdd0be91c0605f8d008dfb1b34141413380d204ca0abc15711d20a4c48a46f5888a060a374c1ab171d1b9e6a48c8689070614742848302ba382a370c6cd05011b7603881468db317dc65546cf8b0a0e941d3830d1b291b362108c4518b901fe64e8d7300fd1b2e2fb893089071f540a18fc5204a0fc407484828d2f320c4f446938abe3f3a2f6c545042d176e2d682578b4217b412b458589de39822b4c9b50a21159e2118f588acb0f4c36c44f789320da224fcc170461122e05f8e331a51115e1738282883b0b1c004438785ca0584162434180320d02181c7a5050e1ed202ac47300a9095e63c8a0682af0a3414388de829f12a42e2412981da37e2028ce8302ad002e00581290846117432485ff06060e1c02882f104e63a2424f40518846117432485ff195a))) (q (ReplayFast.packedGroup 6 0x54623e815105361e2a0a8c42b18fe18fc32485a10c3231e42ff85a713fa2222061c18901861474296815107ea1e0c169878b1eb204de3a6813682a331fc6e4864913e22202061c0c307ea1e0c169878b1eb2100c09bc4290f11030e1f5842b18fe18f431f813d0b42186463c80b10b4e06bc2278cc3080633f40d680ed026e288a00ac187018600540a887e91316341449e415185920c4c0a8851d02f505462a282d106de085c0a8436f880215ac6614313924211943e14015818600543f4848912790056061818706263b14171836f0a5a14c478380151d4a123427584e4802b053400a8dd71dae3edc09187e286df3b1427982e308fa123427584cd06dd139616b8b30899b3b74330448d92661f74244c2d71ef511f622784559c7a09fa061c187111e1e4414a80c305922c42061c88f0f220a5407c88d7018614746ba8fee8187115444f8ec505c6223c3c8829501f2235c37186df0aa20bd42fb85a118f202c468b855709d62324061821488ab223c3c880f911ae115428e86ca88ab223c3c880f9024a11541b888c888ab1e444478403118210b432742ff801629ac17f430387b6117c31f85a10c3231e418142ff801600ec17f8155030e115423e87931afe22b223ec53508fa1e142f2878b08063fac3c480ed1a62116223ecc7f0c9217fc31f8c790c32168421585350b4e34ec43c88731fda32da22accf90a6a3a3c29e8e7d08aa1e0c473877e88ab31fc321865b0c9217fc0c6442f87aa231c69742ff80160bfc535814d085e11543f4898b02460b446df4455885e27b43e184010a8a0b4410b87dc885f33e4189c9ed0add0bfe0058a6b0076235c0058535030e1e4417f88ab0a8a0b3c395821701da0c4666188c885ff0bfc14c887c85ff0b1c58842f798d6315c2d084111af9002e005831100760c4c01582ff00560bdc49d83db08be19242ff8fa9120d0bde17b802b083b0f6c22f863f0c8631e432d8cbd0a3a14f425b8ec509e618c2189c00b00760c4417b88d306261adc4c38a39082703b41c6cca102850c4e49c81870fca04742ec4311801600ec188831300560bfe0aa82ff11a90c4e00583110076234c4df898706261f9451c80ed1a8e05140a1859f120a26c406e80c71eb612f4501817b1df21d4c28e89bb074a14f46538f3086270b440918f6e8623002c01d8cf905ed0bfe2f288a885ef0bdc2c782f10bfa32e417f889d02aa259217fcccd1f8e234a17bc02b11a633344b242cd8a6a3f9a14dc4eb07b6107213cc42b1eb108561f58317089e084e2a98fae809f0f340278e1a835b0fac219836b053611320abc3130811041e2278650816310fc0a58620812732e47e3406b9a32344202fc3d71e85014674c8e831a95013e6d7845e8077017c02781070076014431982e700d602c404983db08be18fc32485a10c3231e42ff83110999024e63f86490bfe18fc63c86190b4210ac0498cad0f0102c605887a10f7a1f7c39582cf197e325c121901e816331fc32485ff195a27f448d406b82a20bfc035898b016224f2035c9cd09d6248414a82f500d617dc0c185a10296339a0a8c7dd12662604058c0f90e550146083805f009e00ec164800b00a202c40a883db07ea061459280df028d05460a8898312c21d5449a415185920fac0a8870b0e121ebc4a18185059e15146da870f0abe117c17b8b2a82a305443aa827882a31ef40c28d2d1a9a23ba058c2c9042606140ab8b1080a301440588c7f085618fc10a85a10c3231e404940b18162262c4b4893d01f213d2058c42f051e0b340d68920812728642d3405182a201444878ad51285014663f864119b23fdc7cc891a80770fac3a880b1001600ec04983f500a102c60c28d4080a308dc0588cad04f217dc3ef85a100a109e6167858c81631c7c3de87211a15024e30387c30fd21ed434187dc807714d401d80930162085663f86490bfe2db4656894a816331fc31f8c790c32168421585a6812731fc32485ff1f7232b44a1403b82a214d4049898b0ec61d944b48153195a13d414785f50bee17e44a380ed01ee03bc30c80911982102421d8301016226f405f8d8d13660f6401d8069121102c609e836d079e13e470c8ea1071a345420980b108fa13941978f3c812714d4217828f012602fc10a40938a6a024c13c82cb0bee0bba217c9cd129108561478215059b384c6818cee842b0dc449880ed0bee33042d0861918f210ec1818d8d1d65024e29a821513161d8c3b28969137a054c166828f08aa0db41e782ef0bea17dc09e85a10c32380c65b8091012603b40778cc1081210f41808561071a13cc2748d150826103420b832f0a8e10ba10ac53504f217dc69d88e9051e085213cc5a10c3231e41818e13079e261210acd2f19de23ca0a8c95f130226e43ac87570429041e027805f1f9a041c2c58151042609e41fac3db08be18fc32485a10c3231e42ff83f5062332f428e830389d615d42ab42799f9a162c3d783110f420b4c498852d199e0a1c7ac85f5041e10442078cd284271e943f483030f6a1a5434887dd09d60b4c1b88cf3042e3a7c07981010bea17dc21a85410a86149412185df0b4205ac13a8091140905460a88c7f0c7e31e40d782790a3a32f4109427998fe18fc63c86190b4210ac2d3821398fe19242ff8fb913fa245a0d7cc7f0c9217fc7dc89fd121d054666584f30a9e) (q (ReplayFast.packedGroup 6 0x21220f4c5350a8a054c63f85c30c7e168463c8cb70aae03b42708feb1982102421d82fb0926099c38c82cb0abe095c12681e91872333c26f84c108f51c6624983eb0ac230bc61e4267832e0644133471583161ba2389c971106e37c4451470b88ba1c2631f8c790e07352464d46ff985602dc01246fb909e37bc4d346e99a7a00aa297c52f1b2513266ed87f286ab302c12b863e826b0d5426481348dcb1adc16e884f1a361f42371c2c70edd1b7e38987868daf002c436407b822201ec0a243f5829a0fd2365c54502a617ca24fcd5f093d1b26480829112ad1b1e363876b050e1db2363c28f052a20522b7c3f3001603ec2b746c582b220da361c8670016268a35bc8b900161ffa2b2c5651b2e378a359c3cf0a8a054c46646af929e0a4447c4695827a1592348c73300161aba347c8b500161fea342c00b0fe11a0e457800b0fe9118e23181748c1f12f430780228d0305344514667952e141c54a434186821f42330c123029a03ec65a8cf08b2b03ec2ca8cf08cab020c73346519d8a357c2798d7a8c9f002c3fb89cd0fe118d6127827e8c43048c303c2d7042e10d46df459980d216622fdc3010bcb186463c8cb283330d2c73c81988a43048c2158d82845b14842f2402f805e08b22ecc5d90d7517965f98a7306922fb22ecc00b0e8516ce00589a080df0d7c02184c500de383a2d3cc3f1cdd169621489e28b3f0334594458f81c22ca22c6c0d7165115d621e8d9c8adf03fc3cf456b887e37022aac9c9144d15265ce8bb503f62fda292c1f9177113a62748ffd171913a627481bf1fa22d8a274ca51037a29a2272c4e509d22f540de8b728a4314945f7834b14e113de29084f68a4b0d141a38a748a43148455081f71545148610181fd1709142e2858b5304762b12285c239048a2b4a27bcaab173607e45d944e989d2139227ac4f516e629440e78b6289eb13d40e481cb14e913d65ea81cd14d113c65fd8bb704022aba274c1c503822d8a272cb9f167e072c5c644d5902606ac41a44cf987217842c84309824631ba04ec385061102661c587c880070264001809c899b28d451683f713c9026e1a18322806700cc6d18e5a806700cc04d44a39c9a3922246c4f11fbe13da244c955035623fa23ec427200511de23b883705b220a223bc2cf05a6209a232c401135110be45884eb1171107643684eb10bd1006275899a87fb0f841ba8eff19f90fd662c8d84874f113c7704387897a3b62181c55306050dc62138e8886df023c6c7434189d61f22196c6670b590c4e5a28efc862315240ec82a4860f16141d243039c0a0b0217fcd8f06990be60c28db484e73a0c71a425f85ce270a116c481060d06be0408b68835b153c1c3419f84a624420ccc02d033d063617c832c82f711cc7e1416580ca06620b1c4b304ba100a0aac0eb030a32341fe41519a8208bc12f8f91045a11b403e8cc30c69030e16a8d2681632f6c5b28241177d00ee6dd8c1a802b168463c85551fd231aa005c03b00160bfc00a80c302aa02c20a4c12b08520f746db40b1816204dc0a488ad195a09cc2fb8f590b4210a465b87611185052674c813707d61b3414182810596083c1788f590bea17f421485eb19723eec22f88a507b619ac45340b181621b94450893105a617f47ac8cb90852117c46183db0cd6232a058c15101620b241748fd517a23f5414388930e56092464b40b182a206240a480b102c601f41f1853b18f5058e0b182cb05e23d642fa8411081e10a42ef8877112e0a4c68441638a6214b428e8dcd0a7613cc0b2816302f505961f08e831bae1b2436186d7050e0f7425e8bdc81630c0c058889912ba21e2058c3eb089e0f841ba8cc319fa38a4086811302ca02c40d78e910b421b0c2fb8d2e82f722ec37d88988293063428e8149035a0b2c17885f718f235d465e80ed096605ea0d6c51d1b9a14ec2798e2b02f6058e27583db094632f20a4c18d0a3a0fac0d682cb1b9a058c22787150291090e089895882933a0c1a084ff08f2135c26784d502ca33d40a4416382f626ac6e38cbc829310fc0538163074e03840a4418d860605ec201853d035a0b2c6e684a9031906be1f5844f07c20dd43ca8cfd1c520bec621418d87d60d040c68dcd059606b61788f590bfa10a465c8f53117906362af84ff185a11dc11885bb016216942d0865b0bee06320bdc899118a10bc43c41518d8a220449882d30bfa3d6465c842908be221c1ed866b111104de1f581368187005401d800b05fe030c20986848187030c46b88ab0a8a0b3c3958c97042e03b428e831081870fac061813785c61bf2061c8d70dbe223c44f828712620b4c2fa85f70bf2177c63c85c910fa06ac13a80c3119219ac46084bd03a2090411f8d7481870dc41218cbc811313e476940158076002c17f801502aa005404487931f6a2242044c0c305920624044851d0a5a05443c285e51ebe04dc3c5415198fe372431f888318f2326a044c189030e02243c285e50f16330c076872a81130fac2158c7f0c7e168430c8c790162169c0a8844f1986100c3ca8cfd089a03b41c88cb701122c920a8c8a715aa2222061c18901860b8c76284f302a214742968531083a3c1c0bd86810f16375c3a6878d0f12116431e863f027a31e471883d082f713cc0c48c7f1b9218f431f86c7111204f463c8dd70e9a15544458df3110d) (ReplayFast.packedGroup 6 0x1fcc1aa88b4811b0bec383871d0d361b5456482db08dd021607280ef010a14f428e85330a6a097412d81a3011a0ba40a78e771942272a0a7c561088614fc6688d2d18d212d419b8149884639a2042c0ef05d203bc0ce808501ca14ec23a808d1cee052412c8d47029d05260ce814900fa0634203843b035624fa21dc1590876351a203c1ab112906365c78b410392297a0a4c14901da063421d82f70d8906360c688a28347255c4ba86b705b611d2042c0e501de0ba40ce85611ec614ec21e844308ea101c04680850292068c7078cd082933b8c0a4408581da13142428084898b20dc17b88a2890b056421dc0ed022a0bdc21d8de7109511d64ab884f12ea1adc6d3814d1866379c31e89a708be40241ed899c829311d449f8837114605244b544758a8a06340ac82a30bde32e4632856c831b1fcc457825707ba18fc72940858a7e114c36888b50fe622bc1f484231816054c1ee885d03163d7c31e864116c21384242842f09c6147c2f98d35011e02142ba830103190fde16d83f688df379c3a0443b912a0bdc414442d909e0bdc35b43f78bb6369a077c0e51d0603bc6858351832e06540d6871a81df039474180ef0e86342a077c0e51d0603bc3a48d0a81df03947418a6b01de108c38582519a1640942378475098903be39e8d0a81cb0394077825112e503be67c80ee84a303943e789a904a222dc16e884d060b385c7b686470b5a0d444d2425181ca26a42a280ef0f9e115c12f884d02a604e44d28d070b4616a4317867d1d2e384c2ab8301133613840538f3a81cb0394077825119f21ee2128c0ef01ca09441828cf90e250c162bf8c8f096e31fc31f86430b42196c67c88a318d603b44ba8feb0a510946173845705c23684783883711da1c741288c7f0c7e19042d08d3519b204e44b88d07190e052c0e9818312d6106c18240e581ca1b94072845301de10b434387710f321e1c0a9843b0f9a0fa42118ea91816062c28e85230a3e18f431f8641186637442d08c791a6a0dac65b8e03098e0fdc042818d0f8e14f425b8de3033602a46c687ca831b0f7425e818d069910ee13683f30a6a1b7c22c845f07b63942216c0e5085a10ac22e82670c7a30cc264442d88560fac29a8c8f08ba18f431f8c330b42132465b80ed0812093661784931da1039607784571b420944126813901ca1bec3e840e58272368410782e71382151407287710f321f340a984231816062c31e863f0f9217ac12b84df054e07f406680e101b628f2072c42b0a8a0b9c783845d04ce18fc32086ad100e212c63c8d3519b2062c2ab8c9b108e138405381d3108a0f9429e856b01ca3d8a0e9c06907ba12f4672413987d61b32077c0ef135204e445b89550f9e23fc148884d0cc226940e988b712aa0b6c6d386470b5a0d460768c791fd6384c4cd413981de04e40e9c2c712e504e607789a9027221344aa87cf11fe0a4409281d30e8a1d0c1f581631952266c16686b313410b366948ea708760b320e9c595134904e642687cf132623fc25e8069085a2554148812509120b640e985c70b96177c2cd861304fa04e420b80ed01f60d444d28301202503be07785050fa21eac3b887870b3205340958da705b616b462b8de718f203b43e68e131fd61f22282c0ef0a0a255c42786b71a360b6c2b1450581de170441487f30a9a14122e0c0ef0a0a10ac22e863f18f216842a28cb704ce155c0768feb085610bc0c5854d129d03be07785c10b31137e1ee83d509be1f1a2e0c0ef0ac603bc282c2c7106e24fc4768c7f0a8e0a4470e81e90c7e14d40768163081225b418083db077b13ac2f240ef877a1dc43e887ab01de323c3e6842303161f24044870909cf116c1ea84de8113108c0c583e90f321a1c3e384bd05b202221dec0ef077a24044ab884f1a1a03ec64789a6877b10ac14f8c8f04ce20a442588070522062c42384770356139c422853d04b60ef422d83d519d221221dec42b0316211c14881250d561a9c2a2863d0c7e19042ef8c2518f2336413a827d1936155c28a8539090a138c30d83bd014e0f942c385c11bd2000c1fd86670c02157c5408a830a0a2a12273c06908b212f40e985cd0c9103be07784e70b330b1c3dc44e781de139c2b1c2c712e9139e07784e70ac615fe16388368ac70b1c2a3c93f11da298c4b844e781de12dc63f86430cb6139c0b182c70a5325b41ed865289cf0b1c0f4c93f11da15fc4b540ef81de1dc43d586870fa212dc0f487cd07d2108c0c587c905b202243e3819b09bf33a43e5419b87aa13e472e408982a6151422983dd08b2319c31e863f0c86139c27185eb0d9631e432d8fbb054a326c044850f0a2a075c0cd41e98fa212dc29a81e90686058c72883411c260f6c60341e98a6a0fac25b87c708520f7422c8c670c820d0469a8cc519a903de07b84371ca103de1ea842908b20cac0c586410f9234d466a40ef846e10ac0f4874b0d9224043a38957109e3434092815318fe03b407d80f701de18fc32089a70b42336429a8feb198210240b5813b133a10ec033806907b602442b189950cc634a41ad86c317be28a46e185470a5107a611b81e904ce20a44038291035639f40f281f103d607cc5c18a89167a19545ca4267885631fc31f85a10e2907a621584b703d220a4403812503160a444238feb089e058c0f881f301da3b8479488450b32))))) (q (q (q (ReplayFast.packedGroup 6 0xd040ec8e0d0c6234542f285590a86150468b8035012211fc198832f08cd043e1f5844f089a0dac0ef83b481ff002c08487d10f72151407b87ab0f960f5422f839f0c79021607b800b01fe1f3421187d10a4e35ac04241098b160b9c07b810918fe18fc2d08ce7029607fa084c2e701ee022400587d10f72151463a87cd021202fc0c18c1704fe10fc1bb4109801603dc3e8854518ea1f341f581530f9610dc3e4844b0e2d03de00580890f3e31fc321865b01ee332c49784f3021212bc49341098112002c084890d01ee332c27982e502c2062408787011251043e005879f18fe18f409e83d5021e24ac1f5844f089a0dac1e883b1124a0ca41f28403061619ba087c00b0f3e15bc68688dc821303dc66584f30112002c17281610f3e31fc31e813d0c7e1bdc37c8d5f015202ec05f8929186e013c1ea8e59044e08a449383b708661bfc194832b082a2494495830f02cd03de00580890f3e002c48c8c7f0c7e31e42d0892f193632dc70982670a3a03b4661892681130224033800903aa009c11182e102c20b9414f800b06a203dc63f863d0ba2332c279810f02da04240f489008213058414f800b06a20b94033800903aa332c27982090a6a31fc321865b0de204240e988f8841331fc31e85d103d306ac10481df8152060a0b6c08901ee0a7c005835105c2019c01382230012077c66584f3021e31fc321865b054605b4257802a82db049407d8d0d18fe37f4643851d09e6190c32d800b02da1abc0e9ccaf0c6105b600586f118fe18fc6128e970602029c37384a909fe16143af410f98fe190c32d864119b234d431f8c2500161c1c4ab88e3095e253c053810912a6321c74b81d3060225343ae83e5060d03de044800b0d1a1a243e880f702121f2466584f30535042629a83eb02c21c9c661827d021e0cfc21040f780161f34605800b01120b843d5806705ca002466581d509e61e6431e85d103560422044c089001605b407b897518fe190c32d82a50a6a0fac005871b0e3a07a42018ca912da12bc16682a789f225ba152c00b0a8d03de044816d01ee0a8c63f863f0b42054c1f58067001605a40768feb133a0f6c4ab89011a5a06ac57f80e117390a8e0058957024a269c3648dfc83ff331c0bf41d787061b2a0b6c089001605b44ba81530eb604844d3416787ca1d742c2816682db022400580f705ce1d6c4b88c7f0c7e309407d842b07f60c042d08d1718f2002c090816d0296155c047838b02fe060c270857b12d903de63f863f18f210ac64d80e504ce14740768c8f082a102412e8feb202d022600581d70fa21ee42a2845301120d043e4855703161acc338840b08521f2c36587c706d634a2044c00b0f72029c1c0854502a6002c04487cd0a6a113c72884590c7e31e42ab84e11dc203dc3e540898016137c3d580670f3202240d583e5173a28bc69641d780161ee400587d10a8a07646d0820f03ad07663e883410f9216e42ab41d78a8a054c005868b0d0e0e0426f845f0c7a18fc32185eb0b4231e432d82a3054e05ac0b48c9b03ae07fc0ec8031012e03b428785871fd61e6425c861b0f99021622c808484fb14d41f5844f062e3a3c109421f843e09fa0b3cc250b42059c1b78e9684f31474076820f04c109ae0338dde84d33a0c71b426580161b1a131c06704d10986033826484bb019c135425b80ce098a12cc06704c1095e03382c884a308dc1f6424f9d32120a105c03f13bd06a60f7898c800f08dc00341a38c521162052c37507c238a467e815f02ba02940124163816615920adc42308561de2042ce490109053e10585d7076d04ee1ba83e11dc238a4051413392aa002c41941278bca18fa07ec71b0e3a342a078c8b700161ff2072cd3108b902163e484e70f8d019e07280670dae0212033c0850016039403382c71081019e03380e5010a002c11b87fd01e209b40ac82d10a8a403c7458c9705e2085c76b8127015617d42f583bb05460c441b985dd1f4103c600587fd02b2179c419406780ce0394042800b0ef61aec35f8d0a80cf039404285450016204414c8d3b0bea17dc2fc85df0bd631e466c8e1310be04cc4348c9b0aae147c29184e109c60b3c033883305ce097c0f880cd01c215ac0c14067884e0a6400586bd0d7204942cb813b01e203f403381ab04fa14e46b481d702b60a92099cfeb02c603b4099885681cb021400580e5029e0b1c0d187ff200e210a0d1ca6b058e002c0d181a9146e20fa0d4c2c7200e068e00587f1059e193c80485670d1d06362158a10829f021400580e51d06342c0c2869d04a2064c0c889ca81df1a8c3ba40e5858e021400580e50dc610ac22e86490bfe34ec40240e5810a002c0728d7f0ef903960428545059e09e400582171eb21dd421184290ef2058c3b94085829e26a404280e519f225cc07788b7109a0b741c6863504ba093c12c853d05021b842af84ad0352107c2208c3b078e095c4d085d3016608320a7c0ef029e22e4072808519f225d416e838d01da10b20a7c0e5010a03bc0a780e50a7a09741c6414f94d633e425b838d01da18d4127825905960a04370814f0abe12b461d841f08820bdc1e3884b03362122046c0db02850216163808513522134077895512e622dc16d8da70b5a07ac12b4085858e03bc04281910e0a1d24369871b07ee1aa2042c0e501de0234042414f9146) (q (ReplayFast.packedGroup 6 0x21423a814d04ae06a403384a31256131448682e30d2e0482262c383010a11d403381a9097f128c717892a89470e0c04284750352019c251890d0b5603b41c18067094606a4497890d010a11d412b84bf124e0f6c0ff8f8c897f0fac2a7801b02f6113c4ac83fd124a3ca44d644a3826e095a0ffcc7907b613ac0ff412182421e7a1c1c4bf0353002c03384c51036128c0b781a907d6095c0b0801b05ca373426483831aba041a264c0670016128c12b882505ca3734279800b06aa10ac7e6876a898b019c00584a302de20940d4825702c210a422c863d027a06241728dcd09e613141aa881c898b0fac22780f7089a3b9440f44a38016019c41284750036128c20884230852208440d817b096b181c40e44a3942211d20d4c25708ea128c25a808500ce20641728fe5035112fe0338818896b021403388208947162c23ac067110a002c3f643b1881a3c2c32b408b85ca157404542d9902e002c48c42a392e6099600588408353099473f41a38a8a068a0adc15b0545057e0f5815e82ff0b4c16c897282bf157c0af81910762068406681a902fd0ec62af80cd0859057e2af815f002e060c6808445183230fc27b415f8abe305c0af805503220ec401281a104de11d40138d5f046111d660c84f6876306442af800f0761057e1f080bf06ea38a42ad855f030610fc0af847482b705ec0ad4485903612f44004483890621941e9885689070f741ea885288fb1444726845a88f7057c79b4479801602144d444759732064401280a3009a0e8a12dc3ab0a66096a237cd9b05ce061436d8e27030202fc02a8ffe88cf3f4c0124465843a096a0cbc19716962d3c11e8b4c888713641cf42bf9d060afa21ece830d9d05ee741817a849f3a0c12741079d06041a052ce83014904ee741813a87fb3a0c1fe43139d060c4a109ce8304250856741821481473a0c051443b9d0636ea050ce83014109ae741826a886f3a0c621442d9d063512205ce831bad0fde7418c9e87db3a0c67a43bb9d0633421dace830aa50ec67418c2a873f3a0c23d40259d0600921c1c81d010a22221bbc95709d6253a1b9c9e705120a4c14b87aa85e322c400587f6859b1074005846485933ca44c983d31341042608482c9048a2782164cb1f04962bba0efc2c90e1a077a164cab7157208e455a410982122afa142c285100e0a24414428585260a1c40142419c4e320411881ac842f085c54782411515085e11c82471519065e0cb8bb104722eba0cbc24704822eaa08bcb5916fa08f45b34021807e3c8a00dc5d90036085c344842b0dee06440108013032e1aa408c808501f21b4c0c38ab5156e08e408b4217842e006c37b85d90d523d9c0c88197010a1b4c095814d05be184462b8c3301da18f455484590a7627bc397421780363d9c2ec873707aa0b34369812b0d5202cc6c0419380161a92073cc0b19b611f2043c0b3003f039c178401b8bb2006c1bb800b032a065c352801f035a1a6200fc00b05ae101450882f1029610d421180e7042e153c35a80b30d220fac31686b080370dcc14f800b08f20084009801f0326065c00d82c9050a095c3508c990422157c5e3808717110dce2ec900706e50dde00586c086e7002c34c42858326065c173828486e311a472140e78bea17f46198cb901ce05da05ec33d017a018a1b7ca65172e07245a3436b925a002c41142fd85aa108c17e4355894612ba1a8c12b0b490d062938ac08663002c16b87ec865f0b543394311816602b40558db285eb0f5417a42fd8c9634820a8c07b02a100f601e82fc85eb231c17a41d383a60c1e17d83cf060716cc43242fb9336002c42f41d387aa074c1ed82f98016216a16dc97305ba22da168c743059b021435442c98dee002c34f42c78dda002c34e42bf832a3812153c87500161faa0b2c16514f6298452a410982122ae2152c24115dd0a8e21584290ee505ee053844f02f50a6e296855084ff147466a427d86161d7213dc5350f2900ee741803a84370dd410d42678ae239147568cba849f154c6218025057e08ac181423b93aa051211ac1ab0fdd08a67518f2c844f06ac13d420987b63de431841ff8ab2147407685fb081107a616e82f683bf2bb411d8aee83b303947f48f5e82f70c2c201875d07ca14b436741559e0611720a8cc1d136d04261238ab481fb03a4140817b036d0216042810901fa3f341f5800b0e361c740c28c8d168a0be402880ff02a2108449f88ed02aa095c0d5810d004a157c19e82a7174503f604281091f9a002c38e8257030a093c07e80ff127e246447682890c29075608a85351592402461c825c83a70f6c1ea87370cd6265a0b6c1970322096a0b3c45907ba12f4781412d817e4062084c085030a18cc07f829f04ae002c08481950dda3d9c16c81ab17362e142af8235154203240a341099d0621ec04240ff9cea04b4696408b8116113207bc3eb0c59022609c8282810b042407b80890312002c042842b01f231fc56a863d0c7e190409e85a118f233646f5893f02c2332c4ab84f31b920dc46738d170a3a254c219855707d613ac4a7844f080633f44a683d112a1021608480f700161eac04280bf0fa203fc3dc810f85ca340207fc00b02a6151425f8798810b002c345868701ee02240c487cb010a1f441ea80ff02c20b9466584f31ef2117c31e863f027a168463c810f0f92) (ReplayFast.packedGroup 6 0x92c53e8b1b162a29041c482cd068e0bc411487d286630cc45838a9903f22bf2198c281048e2c2c54d81f916090a065798ae903ee2baa11ec247047a0cc2138c2ab1b99085e47f800b1021070610b81c1174a06fc53c41c1839a070210bc21716f1071e0e38ae8842f2d040e38a52839f28fc0e78af6838b085c47f4099838a073c525408d8a163ac202cc6c100161d22020c1ed083e01141f5859103de0104220843907521d4c02c800107ce0f1c0c883ef0756102a02cc05913b227741c289da808307bc1f583f1008202341f580450b2207ac2668f5d008102360248253023d01060f58a3103da09c4020818f008a14f425685c4808307ac220843907d601142c883a9008202644eb4041808a0234020409987d601142c88145013228b42aa8eda81330fac0228591001605145168555013109c6220843907d601142c881ed075207ac516828113ae0e2c5138a2514121154138844288ab202c423828d105911163ba800b0f91011602283eb0552110421c81ef03da3fea221c00b129d01162218045083e0d8c0338444808b110c03380448887107c221836303d6111607089f48887107c7c380df06c10f363e6800b0ef10ece00f879e8663020c5a8431396362c0c0e18a4680c7107c1f88062851f073c5eb427d803e20620bbc3cd1ab1041e14c8d32814b0a3c64440a186da0f3416b80b3094605dc7b084190765007e0058823014a0cc4005801f0c8a006c60584591f8e208440d881d014209f4083401f801602943f68331062602a400f88228627002c411800b014a0cc43f68825200e205c7628815025612d4189881b08523d14799881e8627006c60d8117103e3d2441040a58016110c40a80a50ed6208c2158313202a116a052c00b1046002c052831387b60f741ea881d103633a440f40a5801606240c28c8d0036121440f8455017e04b431f864302fa362c40d8c250cb610fc222844907da11bc05284f3103a0f1c0a0833d01da0c4c26e8820890b002c81284f9103611bc32f8cb908b111be242850e88ab002c0c2812d1046116440d44438b16002c0c4846f0ed60b646bf8822886f357c0638c8084830b9412042f580fa3bb20edc3d30cfd02f60ca81da80e301c405e416d82da006a09ace41026909661e9860e807b263c00588528027003c0098011007907060e08a5e80c7018c0124217810a201a10ac4370585076e2548442822f09f417a80a1042903be10e8258811f255404288288107020c22a82168107076c5bb81f316ba020c5ad808f0a022d7a047c1db01062d6c262819716ee07cc5ae8507022e034454e81fd097d020e5bb81f3098a065c0ed8b5d0992023c26c8b5f01de020c26f8b57006a025a26fc49306b630f2047c1db16ee07cc5ae84c9098a065c041808f01de025c0148035149a2d5c037c49300dd03be0ed8b7703e62d742628197010603bc2c044c995520e041c584c889b308040fd8a9d18aa2cea264c38916ae403408b44c583ca2dda25fc55f16a9076e5bb8247047211540d781e5175d06be10b8b7703e62f3411c824703b6299c0648aa701be2f2c0d78503037a2f3c7328b8a83b7020c0f98bcd03921c442db80ef8b9e03bc0ed445583e22dda10bc21708a9128e619863d0b62189c757840d1ad9120e059804e88eb05347de8120858b0ed415f82c488ab29fc11e8a86883b19a472540038b0e000a1a8c36b0806002c43a88e311f223dc16f8350880b100c00588750b56238a201c7eb01ce201a1c1c7cd0fa21ee430b87ce854b2c7c1528b0c8057002c01589a484972cdc58b824715e909261258ac716fa09245b3424b84962b9c1238ad8849709141258bde85f3212407387f885df0f6c1ea82f905dd0dae43e80e711fd0cbe0908e8d00550c26164800b09050bd6296840285df0f6c1ea8996850b22dc1ea88b284cb0b24073826504760f4c460426587ba0f5445e423b919e2684073c0e701df0a7c12b40e781ce03bc0d4c25700ce0b8c762828309620224739823b04dd056e141853d01121bcc4ea8e6e81df0b5c0778257001620d42a781330242200c1428fa919160bd47ac863b106220bc208814b01ee335c275882c81cf06a4132800b01ce056c3bc40e784ca002c09080e70efa31cc21a840484cb002c090877b10d20c2443641a983520994077813304ca05bc00581870ef60b8c16b8121052a2c4a132c26502b70b5c0ad426580161df4077800b00ce1db476282e309e609940058067003614b4298840b0eee021e16b808684cb115429e844f096e08243ba41a985ae002c0d441d38016209a0d4c2650ede056e090842b052a37fa086c10d004903be090828702560b5400580ef10da335c20e800b01de048416a8287025621b462f832f0a4e21a417785f51866052c033818901ee3e5c43240ef85aa0484143812b05de17f465c85f50bbe317c0a5800b00ce006c7a38f5508be06a40e9815b01dd074e03381211eaa103c214818900160f6c0e9848301ee21420e9c06703120484143800b00360dac0bd81d286d703dc77d880a83530b54090828705de17d47aa84290bfa32e422f8c8b18663c24054800b10aa0f6c1ea8753183a218a090c06706d60e0c04284750352019c09084bf121904861c180850242061c23a82570352019c76282e3026e24ac1418c0b096218fc2d08c6b01da39cc0a241218706))) (q (ReplayFast.packedGroup 6 0x434558814903f22e820a4c0131462169a093c013051d04862c78bf4823b004c2c6410d8026167a080c00b10a103ce20a82a881d308045dc40e780262ca204cc01306860d241918bf08123036c594407580262c9a033c8b7132626840b18972806b00d452b80670b7e293a033c1cd12c500e60c38dd2805b00b40cc40219aaa11046c6401584420092009c0390122004c090837303d6005401080670792037c07080751d8a026401a81cf04de072c122854b157901d60738075027200d2048c0150026061c01c801302420dcc0f581f1002a008404840e782420dac05780e7052a1dfa057c8ed0f323cac43a409184ae3b1404889cb01330a9c10b840301ce11d43cc40918836399407140398122157c0f980210072038458d8b1d0a022c62048c1e5007203840688b13135e2c1a01cc0150026008401c81871632141c58b403983e6061c58d403594ae072c04c4015802a043c12b401584ae0334675401384ae3f340d48015006a002c090801313523a344d3802100720f7408e81488073002c0a98956802b00d4009814d0016008409080e9021a055c1ea845f0c7a18fc2d08c6b02d60404079803903fe056c47c86ef0dd600546518dac807304842d08c6b01e6040463c83d51d1a002c39d873f065e254c27580910256049c2f285591b020d0c01c80af0c15056e01a845f0c7e1684635863d1866002c033814d00420fac0ff8d2d1dea113c13389cb01b603840b2415782423a34005899f12a205240a9c91308bd0526033801b061205ec177410d82423a340f9800b13de05240f988fd021a0d420a4c14d001605244a68d43051230cc2f1863d081e11720a4c00b07ba10a47a78b7b06ee254c086c0a7074d03a60a6800b024225541b5828901d208ec4f78993091212f416f8d430b5a16bc2d085c919be05a40e8823f04e903a61b5814d00160eb408680e9132609941c3410d92aa0b2c6b184890b6202cc2ea820c81d301f41b5800b12aa019c0c481eb1fc20b7c0e04013806a002c45b81210d6e132c34783eb112a07cc0108067054e004c45989ef0d0634b41ee84bd03562e9c0708b0080270a9c1ea845f0c86196c27c84af02ce0bc40098682806b008401a81490352100c09080e70fde0a1c3fe80e905a60bb42fa85fd0bbe32e4688845908b604341ea89ef05f1052612b82e51fca095a093c3d50292264422d86950c7904764f78994806b213442781f30d4e1aac12b802100ce3f343f981a91052100c08e82f907aa054c422807d0026211c275836d024e13e46d5861d0a12188c09e84810972186463c863d071e155c2ac8e5f006a150c2898602824f0ca4206836508b60c04093401380fa029c17a865d07ca06e400981a702c9054e1ea8386823b3f3420187f3109a07cc09089ef021a0f7421484590c7a19042ef8d351f8212f47a7841709d60d344238301014e1d7a08cc2cf0545043634180e7108904263b880850f9d03060e28489010a0472058c0b102a61a02058c6c50fe50276089810c810706fc536407582420a5c14983828043095c29d81eb024200846e6827119963b141658bd91cfa03b41198b87047a020c11c8b48804314ec04e855f004206bc2548075035a02c471380cd182d02c60b080670462015405f818280eb0afc1578cce8043157c04e8c3d095214ec0f580c103ca07c42af81f300ce062400d81211fc202c4667822b00aa0f8c75380210212092403a807d004a0ae40ab830f032e039c08c815b059a1224567419781e20f6c178415b824204644268105134904661ed8847065e22c2010cea7066a0f8c00d8021023201c401240b180ce06242af8fe103e6006c090839f03f6135c55482c5032e03b421f84051ff602c2060c1e500ce006c09085510816056c08481870a9616f413780c1066107ee0338c051a8e04220d7c58b04ad042609081870211027612b8495091e1244249809d03f608a46e6846d06e23f9403381891fc207940f88121071a03b460284050b76065c21f83a1016306bc5c381f7016106be11e81af05260a241bb8b7e8453027403381fb0922056a0fdc22904ae0b940fd823500ce11b424a8491045e275407682ab059611a409081bb04662e1a0fdc23500ce11b424a8491045e275409082ad0556065c11e8121092a0aac2488083047211a42af8b81037607ec5a442358596124c248849502420fac20480ed04ae0b9415682e3055607c40cb8d2d04662e1c11e81af169108ce20280e90912047417b8406823b06ac41440e98016039c11a409d8922125423680670466027411780e9023908be090806717b208bc554409d84660b9c04e423380ce0274248849508da04840f280e9023a2aa4119849f019a0902119c491092a11b40908067155208bc119828318aa305a074c09d04ae0794249849108da019c0d684090b16301204ec491092a11b40908067030e04242a5809d01d20a9475b82af05560344737833081d3019c0908491092a061c084854b1cde03a4090837304530b8c12b40e98922048424a8187013a03440f28330813b019c0908491092a061c2618109023a0fac1f9854b0926123c074824b083a0dcc12b82e31d8a07941378229013a29241238a3e813b0a0412381c9013a2cca114cb39048e2be2074c187092212540908109054a061c2498491091e1254090806701da03a462789cf074a) (q (ReplayFast.packedGroup 6 0x19242ff8211105a085e6908060842313ac0eacf4f00c1040e05f855f09e613ec08181a9204e17640ea8269001e0784366824683ab02fc0adc0e10301040e08c80f782ce0182050c0a10dad039e108815a815f13e40b340a1814200b4005884305ca37341ee845909e6190c32d80a58f8a0182050c02d059e409a044c0a51ac100f62758018805b022400580a1015e3f34341802d01ce20ac01e827d03aa2154061c2fd00c100f6044800b014202bc7e6868301ce20ac095854f10b200b47aa80c305d6181c211814b007a214407b885481cf022400580a1015e3f34341802d026e28dc42a40af8112002c050802d0ee631fc32485ff20363ed44158cf904f90286044800b005a20e40508d7f0ee50286044800b107200b48038683030a18cc03080ff105606ac0ab408981ce1a0c42280a1129a0b7c04440a184da028405787c6811300b439780891a361f1a057c84501ce1a0c0a6802d0e5e02bc762854f0a423ef40598925007a0874297825b081502be0738683108a00b478f896a814300b442280e70d062534050896b05ba104c17b40a1805a21140738683014204dc4c840a188a6302c31e863f0b4231e4050892509962652050cc3307d20534398872d19f226544b58cb71c26378c36584c701ea040c1884089811230cc07388451a861a0a044c63d005a039c3418c0b08be2644164810107d607542278243132a249463e896b03120ff2016c02d13250186044800b042e0b1c057828105a6018415384a50ed20a3c2118429101e2024409817b10160f6c7e384eb0142190c406865b0ad10a3e0448217015e1c941404061811202bc140800b042e01847e68fb90ed1018604480af05020b4c0058217058e01841478769102615140c2878f10023d9415e85f5029610cc09e817d015202fc72c880c851f02bc14080891f32085a057c089015e0b9c1478061059e09e2147c58b015f022400580af100a0b8c15382d704f306a437e40af854e0224803821681130a3c1408807038a21d40a68217011223f421180af05ba23b44808cf90cb22372057c1c5042e022447e8c0b0c7e31e42d0863d0bd6108c1478281100e21d40a689010cb2237467c8061196e326c13c8fba811302bc3cc828f0502201c0e28875029a0fac53580890dc2237448082cb05c6083c03084610be208fe076851d047e0512147c0af0f32201c0e28875029a085c163861105be379c61988fd0c7a117421488f71f8e19ac47c40af815e23e40e28875100e085c63f8d1b0a42190c32d88bf120102be1478807042e071443a85210152307447b812f029a3ef446e80af094e33e4140428f900e071443a821711f61482143c479109d0a06401800b11c509de423808505f509d636e802484e3046416d410b82160512080cf1707b60f74080426793521f444e288b8845b30b40f84013802608b201cc0130071099600984e4842b004c10a4257802613d2128c0130f45093e00984e88497004c127424980261522123c01309ed091600984f08483004c1a740078026001a11fc01304a1009e0098026847b004c15040098026002211dc013175108e60098c0c846b004c1bf423380263c02046c013011908c60098ae0845f004c5cf422b80262f92114c013173508660098be08403004c59141ff80262ab20fdc013146507e60098bf683eb004c5f441f380262e8a0f8c01303e907ae0098af083cb004c55d41d1802628ba0e7c01317c5072e0098b208383004c56f41bf802627ca0d7c01313e906b60098a268353004c51541a780260b020ccc01314dd05fe0098bf282d7004c5fe416980262e720b2c0131521058e0098b7082b7004c5c4415780262bfa0a9c013171905260098a428277004c588412780262aca090c013155d047600982c2821b004c15d40f380262ed2074c013176d039e4c98085108902d60058085134102662608c50812b0dd419d409180262c92040c2e3202101b6009827680c323b4005880480a7004c5e9401f84fa007c042892c805f11dc005808502fe023a016c00b10ad00a61a18e808033004c0488a7701ce00bc0148bf900322dd40868ab100a603840168bf4805f004c0148bf900322dd40e681528053004c0868ab11462169c5d0802917fe157c1018be68053004c0868205156100660098a310032169c0ad4019802603a40798149023a2a4c0488a7700520434558805300c22b8c024812703222fe409081571742078c1378e77031e069c5dc801904da300411b825317ae11fc5e28515005e2fc4040806d0686026426783950275020628a80810aee15e42be85890b3a160c30f85e9016a086404a81630a5500be014805301020d247c285770af215f42c4859d0b0618142f480b50432025401781639eda0a72090c013021a2ac40488a77024e047454984a117e20d247c285790c0a2eec09041498026043455883ad01e62ffc1d7812081d3004c5ff810d1562078c07440f380260184571804906e2055c5d084b1034e094c2af891c80c3004c0b1814900c2037c7328c0c80c3004c0b181e302922fe45dc811d152600c4093810d1562020453b80e701c22fd4100834b17fe3e14137857900c2160c302809717760e040798bf082c7004c0adc15717410246009809082af004c0868ab103c61492093c013024e054e0488a76824f004c09381e31771049e009812717f2) (ReplayFast.packedGroup 6 0x8244a781150852108c016811712a504560058133006608244a78101015230740a781548203117431e8c33001603144a8870502de14840ba87ab059606746e684fd02020f241ee83db005a253c03e83351d4e27bc78c8363061e124c125410189e6029622e86430cb6055425b89ef014a00b2062c3d509f202cc062405380a60702058c39918810226016810107b20bea02cc3dd02de04bc0c3809101be0524034806080a3376c091816f016225b42da88bf02e100ce019800b13520164016842908ba190c32d805103120f7404482cb0ac213cc05240898066002c4d48059005a10a422e863d050e1adc028814d186618444ab892f011204dc74689a6811300cc005828713520164016842908ba0f74133863f0b4225d42098cb680b300cc0058051125e0a1c35b89a900b21f44326806080b300cc005805913520a1c35b8d4701da30840058c0b1f8e269c335899c80a300cc005808912ae0a1c35b89a900a21f4468d82dd19f225d2028c033001602244ab8cf912ea014414386b7135229ac4d38c0b0c7a30cc0e38de30d86030e054802081130144019800b050e1adc0a689a905be184468d8de718661f444d3863d022a12cc7e3899c80a300cc00589a9005a10a422e863d18660a1c35b83dd00a202244ab80c305960b8c64881c701521b0c1f08f12818700cc005802d00a202244ab89a90852117431e8c33050e1adc67c8975038e378c36180a9012b0f8414180951e3206da044c033001626a41ee8429050e2dec35b40518066002c4ce8051005a018453584bd0066002c4d483dd085211743208cd91a6a1f44034853502690146019800b135200b41ee842908ba190469a863f184a269c15a8dbd1d2e03b43e88061097a354a019c84f00a21b0c4368033010e1ada019c86d109e01443618089006620d43198c810efa096c4214033909e0b4c427803300a21b0c43683d5011204b443083e5018504b6427886d1f8e19242ff8216818713e4500405190da213c06186b705ae0144016845907ba0bcc31e86410c92190c6198d350bfe196c0968931106904b642782d7025a1df46588d3f052a210c0a58e4f04f904b64278089028e019403087c5097a13cc7208ec502a101461f1805108823552061c089109e04b40194051909e014435b8d2900650146427808905ae030c41a8159015202e40b980511d561df40168f0d1e8105ce044884f10d6302c31e8c331ed63d04421877d05c61a5a0accd8d078600b41ee8b2e8187213c0448275094a30cc3be8f09018602a459783c282a331dc4214089811205440c286b682a3213c12f883510da054409b8a3710d50546030884310da213c044825f106a054413e829301b6035a0a8c159109e021c36182d7011229ac4358423181618f43208643186634d432d81731bc610640548151005a0f743e284bd069a13cc7998ebc84eb213c2fa821684bf21b442782d30112061435b80870d86030c12f802d05e609a6146806084bf213c136808913de0f8c73e806109aa0a345c840c3909e01641ee83db005a218433580c310d50226427877d04be20d4169886d030e00cc5b6808910c20f5467486c284bf097c145818684bf061c43688430efa213c01182e709161b0c12dc2cf08560f54322845a8437109c63683fa838b0e7c1da81c4840b1fbc00588948403067c005876683ff3f7413a41eb83fe07e4102816883930d9401641ad85de0c1a0cfc1090f0d066e0a480750692080206bc145035a1b34370819f049d035606b80d5029201840f681eb039204ea0b2c09104020d1403a40039b16119a000c061014e0004016825b097a213427984f907ba10a4424821b0652394c7a7864109c234d417f4001800213cc27c83df10910006053884d00c21aa435386ab109e0004424800302f6212a000cc1d066a0002001c42307020f540cd8e5f097218fc3218c250cb6143427084e3074a0c041fc861b0006059212dc02d02ce213212cc3670059091e0f783a4845f0cd4016421187920f6405a41f5983a00b20e6c8b300161fe20e3cded12e907161118214834b29140e681c6808b0fac022859082c713e41aa83b1095d057e03e802c829f0f74016411987ee14f2009c013021f0da40164103907a002c4b740c5829a3ad40b88411083237ec22d40b59b9600b2050cec1095d008e01980b500460a7c0168061097a028404780c1018a08bc0a9853b05120a440b6801f0f1e0422062c6371cee39f412240a180c20b9c561845704be18cc0c184f304de038408484491c52096405040b5817e02a40168309014213e40ed813d0cae1f140e240a1816a2122011c0a1018a00cc7e6802d0212043c05480bf1342076c3128d35004623fa062c2a3014302140508033005a0b946e684f302ce0712050c8370067040c18481a5005a00cc214845b0c9217fc00580f709f232b441e403382060694050800b0232219427c81f506e200cc1c084eb1cae0062019c1a50232002c081886509f207d4016832b0612217c0af8211015203440628573029e058c0b284bd097600ca108c10306e2069408c800b10ca0c2410882e702b6073a108c5d9001600b4108877b030a323403080ff187a362c1f680348423096403041f5861207d40fc80e104a1040e0d280a1001600b405f810306662b0c23b821110820bec1ec8131097a0182108c00b08b2)))) (q (q (ReplayFast.packedGroup 6 0x164010800b00a2006c67c82710e8600c453589a5084a00b46aa807b07e206a42af803a80b3014402c802d0852373c1c64059806201446aa83f11d560cd46a38059023e082c02fc04b05710166028801b19f200c4755800b1a8e03b470381e912e1014600d8021001601443e7803300b233e415182710609016600587cf0042061c496818901f23dec0f283f50596152c101856104de055a028c033003600c4005805900be31fc68d85210c7a190c16580a91866196c04a805080bf016401081870062002c3dc81af1aaa00b421483dd031602441f0844480b3006c018814d05c63b1467c823309e601641d98609079a0a6c20583170a621114657820880b3006c76284f305c600c40a6800b18fe14847de86430152196c0508927183a0292018c14d0012006c005830300621f2c68d8fbd05ba24a467c81028063016431e8c3300610166004800b06061cdc605845f133e0bbc3358308806300240058033003604bc39a8739029a09b431f85a118f2017c05680ab00b2040c16e8e03196e1c3c7098031012e03d433a40598012002c00d8033060633e402c405f803600240058303006605346f184630206087402cc137125218244cf40239aaa008a027c41f1a550086004808500420c0a004c3ad001613e4004808507aa031402c837100be0bc40278f7900ce395c21782070abe2cc2033c009010a031402f82f101ee00b40c3807d0185017e1d680590036002406283d5010a13e4005845f0c7e168463c805f030e01c403388a3196e0744076869280cf00cc042800b00cd01c6042818707aa00cc22f863d027a002c1f280dd005a0514195842907a203b421880e5011e228c67c888480bf0214005803300be228c033ccf9110a132c09b868e80bf0e040058c9b196e14740768cc302861ba40cf405980b20024062808507aa13e40fc80af00c1016600480850016006c76280c511460224178400980161d0c00d80590012320415180330d66266c01182e71ae23dc4216400980660024151800b0d66266c02c801b0c6604243a1802305ce0f9422589a50cee01fc496851d050614f410f84c10b4e035421c843c8013006c02c83ad1abe10dc0678ec50046002404c8c2c80b3006c1d6800b116e02cc02c82a3006633e476282e3026e02044968371050626942938537096230ec093405989f2002c45b82dd00b20a7c05983ad1bc6019c2d6807d0252051202cc18704a2072a013c00b04ee0bc200fc36f003e29640e18b6a803f06f4041401b8036008c042800b05a20164013818519d601f43c780ff05463e4406080e7003d009e02c801b0042008c042800b05a21f3c092805f11fe0a440bd8033010a0c0c27c800b04ee06b416686b30a1a0a8c32b80270bbe04f41078d15082e089a02fc01b0042008c02f83e50036021400587cf134a03ec18184f900e239dc0d98d2d178227aa038c01b001602141818277018201c415180898d6600ca038cccb059a11441b88e57141a08d202fc01b010a002c3e789a501f601640928021060613e4011805f11fe03041488071011239f40a9408986ce0d840328301043501c600580c1010a1f3c4d280fb03722b2c7f88027005e08a42af81f280bf00840118079001a008c04c81bb0022021400587cf134a03ec47f80c105222b2c77b804906de00ae002822c8043008c05f802080370164005805f05be006c01584a7018a3e3c0168d43186618f47e389971d561d4a015c05900be0534005812b05be006c4cd8179060600ac044892d0016122447f874305be01c43e781870b260a444d283eb1a5a2bf2038cea700fa27bc73e810b00e2009429d811103420972044c05900be04ac0a682df0036002c4cd8179060600ac19a83e3059a3fe43e7801900fa27bc261848d1cae33dc0668f928057006c166800b11fe017c02c802d011212f42888e2d0cad006e005805900be0b7c1c0801b00563e3c0958d430b62175408080f107c23c6424481b3022a157c114411587c20454798410185be045c03081ab0201045e05480b3183a0c0a080cf7f041a13cc1ef8302803700cc16f800b0202147429a801b0312048c2538d1b005a37dc33581170f71048e29a801b0a3a0b7c095814d001624b47fc8ee70f9e0a8c121844f07d619ac1fe80f08203330c07685aa81e300b40a6800b06060b24613405f80be03c402c8061035602bc0808e75022b03340ab410181e2002c080816903a234b2080c3dd03ea0a12057c3e107ca0734057802c811f117c3208d350852132c634827f0d1d017e07882f10016065c02c808f0f0e00cc21780610856017c3368163005a019423e8da90399023e04780f1001600b421781d481ef13e41e5408f81e2065c03e808f039a030e27c82f101e2002c7e3863d027a36ac194863f0c32030c25b8365060210bc0bb40c3841200ca047c2f11f8e190c32d800b13de12dc217851080b3002c04780f700b2081400581010f5604cc0628951022a18f461980c302e904563828c0b1f8e254c335894e8203346c09940f7840a04cc0168429020202a400580c512a203dc2798f33005a002c1bb81d481ef04cc052c0f7005901660058205033a0b2c01981331b9a03142798951022a12dc05287ab18fe148432180a90cb612bc4a78c1d00b200b2052c00b018a25444f7802d08520f74052411589e600cc00587050266) (q (ReplayFast.packedGroup 6 0x17400181f101be0784030846b08e2029402b83eb10de00d202ec4990145016e29a809c808b330c05240038ae2000c15485350942013404d804500d100ee1728006802b014c14c84448007000c053801503de03842b54015809a011400a84a1014a113c00180a703de038404085e11e6a08e200ac08900b6000c0c380a7002a07bc2b581830abe020411c4015809a01140c880bb016e009402e8068800700540f781e300060134250804500ce02240528feb04a600ec37082e880cf024404080190a0e01d2001c0a70322013400184a1011e063c02e8025017605f40338feb0149023e29e8081808a0932001c017000501760c7825501d5016e02d805d02bd016e02d818f0289016e02d805d0942064429e807b077501a621080810a79016e0f6805d00b60134022808f0322042c0128379089a019e04480f080bb128402690090149016e250804d089e02941ce843f00b6057c0f18f37019a051a02dc4a1009a113c052815f008a0644085808f0049005602e854f009a12840228061002a02241ca839107c2037c052844d02c2307c0c3814900d2034c0728166802b029c2a7804d094206440f781e300b615ac08e8015043a03d422780a500ce01147c540f58ad6047410e82230322013400a84a1008a084c19f8f8a80bb034405380f100b6153c07b805d03c601141cd8061034e033407a40f79c9e01142a7839b00c2016c0f181a7019a06cc07ac3130122140c128405b8192153c05380df01ea01340c8805b03c6005610a8f370029016e02684a100e2016c20a80a481eb029c078c1ef0ad503b61718006801306641a482188003002400040e780121152072c009090d035e00486a881ab002442440d380121dea067c0091051031e004884a818b00243b840c180121fca013c3031ac2009a058c23102d5017e02f825881470e5c04d40998012213203bc15f028d019602b84ab095235ba029c009108d0146004827c80933b14003403b847a04340034031845e021404c402f80f60302010c40b077d001e00382a300ca0084030806908b20f7425e86411a6a3364720810680430194017803b05460124029803100ee040c1ea84f91ef2143c17384b701620a8c03b810307aa13e40328f790a1a13840038d610c7a04f40298031005e00ec173804900420ca40338d15076e01440548183182e028c2b540b18842096437a80c713f5021e05f86f480ef08bc0298031009210842208cc880a70194003818d0545012603282a3009200c4043805280930194017803b009202a4173815a80930124029c0850205012615180070792358431e813d1c320224028400b86ea02c2003c0490012001c0058c1f107e002441b82a3000e108c0a38185019d002e16c8009106e00bc01d800700c20a4c06b400780160b6402980dd000d014e062800b05b20a8c003815f00ee034c09f805309363b52029c3dd00a50316151815f01b601441eb80908017002c032c009106d000e05b80028017036c0af8061054603240058d41107e302c3208d350852019406f83dd097a059c1a98a9f09e60ca41e28102813b1274052408f80ce1082017c0d5011e0a8c0628185005e00841f580611a4217f465c845902be0504210811300ce000c05b809c81ab01247dc82a2811f00c4151812b05aa031401982691c0219cc66b84290a3a13ac028808f0f29031600582a3107e108c06280cf942200c2062c26d05463ee4024818501fe01840d5828d02a500be136802e818708bc01640c180be00b205cc2591d260262058c22f078102be03281a4805f00bc0ce40ad808e02c2055c343063d02961a1832481430d0c190402d86c200b204cc3630059025e1ad802c812b0d74016408f861600b2044c3e5005902161f1802c80f301e4016408386b200b2040c357005901fe186802c80fb0c54016407b898200b2039c35f005901c6039802c80cf0ce4016405f866e00b202cc94f001620b2028c96d001620ea024c7b900161dba01dc1d3127d00c634288a2804f1f2c00587768043064c38d401b8e6e002c3584009803600ec00580310042002409b88a2801300ec0188021001622dc01983eb001207346aa802d0852062c0ec80268077002c0188021007622143478105116e3894019403f88163b1201dc031004200fc34783eb0066002c45b803b040231fc31f85a10c7a10ac0c384530036012445181d90a8a380c0138f2f037e075a024c21d0dc100fe0058021006222dc01d82010856006c1f98c8701f6147407288a3043a11941308bc1009209aa01dc0210016006c67c8031114622dc535868f0846104c072403180a200c4535800b00b224b400d803107d600ec10786e08077016401080510062006c09b8271054600cc46c823f064d00c60058059134a006c3a18051006200ec0a181470dba33dc0768065007e018401684bd0c1a266c1f0805f1fba07fc21d827306fa107c038405f828603f47e2403b801601644d2803b00361d0c0288031004200cc744892d19f209c402f84211e4a0cf4070807100ce031c05c899902160092038c55f0df9019e3a183c31e620dec20081191fbe006202fc41f088206a42af83bf019e013a01dc00b00b20144018803b00ce2694212802d066a35546a3820b00be1462033c01b00b2008409b827100b2014400d813705460fcc0198411025e09b41968dd48077) (ReplayFast.packedGroup 6 0x75403b400989e60024000809907b6000c1dc8090801310540638033000202642118354800f000404c8003000a003c173862b0302006c27980a91c3602fc06a40038002002400280d701323f1c321865b0066002c001804901da005c02884f3068218c41e580c7096e035429e8531000d002e00480990066068c00084eb00650026000803301ae02647e3863d0c7e190c09e8c790cb6002c0608187009e08bc20a80088017026400282e70016021c011400b80020f6c00280d5006e0db4381800a8013057c117808500621084763804700fa110401040058002002404c83db002a0074019802d000a397c008402d8002007406a809900520f2a002c00109d6035404c863f0c3205dc18086430cb631e401b853d005a072428e8c9b019603740024037800212dc0148630803b00dc00e8015001210842af86f4806f007400a804a803b02fc004401b8002006c311401580020ca404c8fc70c7a04f400a80d5005236aa00ac00101323f1c004822f0852005400084f306aa00ca00ac0010c7e31e400a8038803731e400a4009800202647e3863f18f218f461980c1019e184421a8e150065000600d8009000200fc803803680130024000803f008a006c16b803700c20104690805500d637fa004c01b000200fc16b80ed04f1000600d8001030a00dc00e8c7f0c9217fc029901b1f6a0114004805080a7006c0008185003a35fc01b400180a604bc03080010275014e00e814702be014c06f809080ab06ac022405387b20f7401b404f9d720352026c4990726007c05a404b809e108200ace13006500060008014808f000405c404580020162021c0010359010600080e6807f0004178403780020bea01ac0011d4900be0008fde805700046d840258002384200fc0011cad00760008444803700040294007807e001a00bd011000d002e328800680130b8400340059d0e001a001ccf9000d000600280030002018406f8256800b000c000808900c212f400680d101be078c09080e903fa09142af80090455000e030800101be0384001853b002e01042d380668007000c24a80010112010470780568007000c29d800101be038400687951fe5000e030800101be0384006827b01421b745e040018002000c005801b003a123c25b84e10006000405385110cae197c09e8cb91ca600140f38057095a0c0c27c8b4303b5007600180010016000403084bd02fd006e00080030036018425e800b02fd006e05383a5092601bc0008057095a029c015824f00c1000e0018001014e00741d285e109260294025804d003500760018001091e0192001c0030026000c00080db02c9000e00080a70006010c00f85e10039007e000800300c212f40648f311cca079c11d4003803e000c1ba8e29004a0184137808e804b029c0718d6f083e01840d8808e803f033479883751c52000c030826f0069006e29d801680170f741e983028003029c015801f0192002c00080051cca036c4e580608003007c064800b00f2057c03880a70056018401b83a5088e00bc01984e109da13bc0f38e7300021584165801b004a01441498e9f0a3a1e5402d4025873e07141fb852f044a0ba423d80248037176400d83d503d500de00f8079014e01cc041802b0472079c02280370841011613280608057000c123401f803e043c001806104b2107c3668034803f00ac0538047000601fc030804500aa007c0fd85a680ab018400c824f0a0607442d3404589da018402285a7049d011e1d2805d03de0184366824e8057029c0318005021e000c02f802a800b0dc402a84a9017a001402383a480cf055c0a481c30275018e030800b083600c4001824e80bb10e422083a280b7090400b4047800607c2022c3ef0a7601ec0b6839e8073332c003402989f20352008c415018d003e6408006801b00340088095012e0384001808f00c1003600880970a7a00440448003093a30a409c8c41015a003400781b7036611c42398db10a6e07c407781e080230384008401d813a14f200bc06d04ba0142008c0030022005c02e80d903e1005e0088003001a011c02181f109320e5c0308db1097a06dc02b8a448023004400b8003003a00a41ca839106360c6403084bd07c200e4028806d0a6e145c7ba80550566158201cc25d0a7601d2014c01d008600340018061097a00a408d80ab08d206dc52240298006005c00e8e6b00220c7401483eb1b9a13f402b806680530ac404680510a6a098a00ec011032a007400b80030052009401c80bb1d0d00e600180170072018c02840298052011411080510073050c01c404583be014402d82628053305415880ea8023007400b8003005200441f881e1183211ac26d809b014a0e547f5805101be01142b0815d0115011674d8038805300a4021800d003a000c03081e108d611c402b80808053005c0018028803b005c001800f003a017404f81f103ba00a603084bd00c6014401484931ace14ec022406380b60972014c237016230d4046401780d2018c001801701be018401480a19cde093a014c0290a79023e0578148810306dc01a406980960e541ff80a080c7012c031809b08d202846b3800307d6019e06f8061097a21bc52240638052012c02e806700060e641c881f101be03442a78195009601a4031853d05660adc2498dcd0a3602f2034c14702720902033c0d90096))) (q (ReplayFast.packedGroup 3 0x400284eb00320f64003804d0085001e000800307b20f3c1ed80050012004c061815f119e18843f14005800213ac00c800b003e0f240158009001a12dc00281ef01be04c402b8049010a06d4127887d000e240a002c001001a12dc27583c900090036070800109d60f2400680850a7a147465e867b0cf232e432d80770cca009a006c00d01be066a005c00109d6006424b8f688013000c000800900160b2c2f6803a8017009401a8f68801300f40004005800a1442003c00101663a72002c0930cbd000e0008099000e030400180d50052120a001c001000e030404c83db0006001400480490c720314000803309d6) (q (ReplayFast.packedGroup 1 0x7442d382488007000400284eb003200ac00381e70006004c73980f3049205a42af81f7039d000e0008003000e13ac00c830109320ef436c8024800f) (ReplayFast.packedGroup 0 0x19800109d60064001802f09a2134c247801f000a001c1088042800f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22858 : (runProg 6 (evenMask 217) (s22858,get4 s22858 0) p22858).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4601 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4629 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4631 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6371 := (m.poolC false [18, 30] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6391 := (m.poolC false [18, 54] [46] 0 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  intro h16 h23 h24 h30 h46 h56 h64 h75 h78 h84 h87 h88 h92 h108 h124 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u123 := (R u127 (R u124 (R u107 Z3031 107) 124) 127)
  have u60 := (R u124 Z3052 124)
  have u126 := (R u128 (R u127 (R u124 Z3291 124) 127) 128)
  have u112 := (R u128 (R u127 (R u124 Z3296 124) 127) 128)
  have u96 := (R u128 (R u127 (R u124 Z3297 124) 127) 128)
  have u86 := (R (R (R u88 (R (R Z1249 u84 84) u87 87) 88) u96 96) u120 120)
  have u72 := (R (R (R u88 (R (R Z1252 u84 84) u87 87) 88) u96 96) u120 120)
  have u8 := (R u72 Z353 72)
  have u22 := (R u86 Z1095 86)
  have good : Claims4 f s22858 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5075 u78 78) u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u23 Z1164 23),(R Z6282 u16 16),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2201,(R Z7792 u30 30),Z2201,Z2201⟩,Z3620⟩,⟨⟨(R u1 Z195 1),Z5235,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R (R Z1410 u75 75) u92 92) u123 123),Z6940,(R (R (R Z1410 u75 75) u92 92) u123 123),(R (R (R Z1410 u75 75) u92 92) u123 123)⟩,(R u49 Z2525 49),Z4056⟩,⟨⟨Z476,(R (R (R Z5380 u84 84) u96 96) u126 126),Z476,Z476⟩,⟨Z1731,(R Z7315 u16 16),Z1731,Z1731⟩,(R u56 Z2841 56),Z4469⟩,⟨⟨(R (R Z775 u75 75) u111 111),(R Z5727 u112 112),(R (R Z775 u75 75) u111 111),(R (R Z775 u75 75) u111 111)⟩,⟨Z1943,Z7486,Z1943,Z1943⟩,Z3372,Z4924⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5121 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1286,Z6438,Z1286,Z1286⟩,(R (R (R (R u107 (R Z2241 u75 75) 107) u108 108) u111 111) u123 123),Z3680⟩,⟨⟨(R u72 Z277 72),(R Z5256 u126 126),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1477,(R Z7086 u30 30),Z1477,Z1477⟩,(R u113 Z2558 113),(R Z4142 u78 78)⟩,⟨⟨(R Z511 u78 78),(R Z5603 u112 112),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1779,(R (R Z7362 u16 16) u30 30),Z1779,Z1779⟩,Z2953,Z4524⟩,⟨⟨(R u86 Z926 86),(R (R Z5769 u96 96) u112 112),(R u86 Z926 86),(R u86 Z926 86)⟩,⟨Z1990,(R Z7535 u30 30),Z1990,Z1990⟩,Z3452,Z4983⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5143 u78 78) u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1316,(R (R Z6769 u16 16) u92 92),Z1316,Z1316⟩,(R u109 Z2322 109),Z3760⟩,⟨⟨(R Z352 u87 87),(R Z5280 u112 112),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1516,Z7191,Z1516,Z1516⟩,(R u124 Z2662 124),(R (R Z4182 u78 78) u126 126)⟩,⟨⟨(R (R Z613 u75 75) u108 108),Z5654,(R (R Z613 u75 75) u108 108),(R (R Z613 u75 75) u108 108)⟩,⟨Z1833,Z7403,Z1833,Z1833⟩,(R u45 Z3111 45),(R Z4568 u96 96)⟩,⟨⟨Z993,Z5962,Z993,Z993⟩,⟨(R Z2044 u111 111),(R Z7695 u92 92),(R Z2044 u111 111),(R Z2044 u111 111)⟩,Z3496,Z5006⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5170 u78 78) u126 126),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1354 u92 92),Z6800,(R Z1354 u92 92),(R Z1354 u92 92)⟩,(R u49 Z2490 49),Z3832⟩,⟨⟨(R u88 (R u72 Z399 72) 88),(R Z5352 u84 84),(R u88 (R u72 Z399 72) 88),(R u88 (R u72 Z399 72) 88)⟩,⟨Z1610,(R Z7260 u30 30),Z1610,Z1610⟩,Z2734,(R Z4235 u112 112)⟩,⟨⟨(R u109 Z660 109),(R Z5685 u126 126),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R Z1884 u108 108),Z7442,(R Z1884 u108 108),(R Z1884 u108 108)⟩,(R u127 (R (R Z3263 u111 111) u123 123) 127),(R Z4688 u126 126)⟩,⟨⟨(R Z1094 u87 87),Z6174,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R u72 Z2079 72),(R Z7769 u30 30),(R u72 Z2079 72),(R u72 Z2079 72)⟩,Z3574,Z5036⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5079 u78 78) u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R u23 Z1171 23) u24 24),(R Z6366 u30 30),(R (R u23 Z1171 23) u24 24),(R (R u23 Z1171 23) u24 24)⟩,(R Z2205 u108 108),Z3639⟩,⟨⟨(R u65 Z233 65),Z5239,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1415,(R Z6949 u92 92),Z1415,Z1415⟩,(R u49 Z2530 49),(R Z4082 u96 96)⟩,⟨⟨Z484,(R (R (R Z5410 u84 84) u112 112) u126 126),Z484,Z484⟩,⟨Z1756,(R (R Z7323 u16 16) u30 30),Z1756,Z1756⟩,(R (R u56 Z2861 56) u64 64),Z4482⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5741 u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1959,(R Z7513 u30 30),Z1959,Z1959⟩,Z3382,Z4928⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5128 u78 78) u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1293,(R Z6545 u92 92),Z1293,Z1293⟩,(R u43 Z2247 43),Z3686⟩,⟨⟨Z300,Z5262,Z300,Z300⟩,⟨Z1492,(R Z7131 u92 92),Z1492,Z1492⟩,(R u113 Z2602 113),(R (R Z4150 u78 78) u96 96)⟩,⟨⟨(R u43 Z530 43),(R Z5610 u96 96),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1784,(R (R Z7366 u16 16) u30 30),Z1784,Z1784⟩,(R Z2969 u60 60),(R Z4535 u112 112)⟩,⟨⟨Z936,(R (R (R Z5781 u96 96) u112 112) u126 126),Z936,Z936⟩,⟨Z1994,Z7554,Z1994,Z1994⟩,Z3458,Z4991⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5150 u78 78) u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1323,(R Z6777 u16 16),Z1323,Z1323⟩,(R u109 Z2326 109),Z3764⟩,⟨⟨(R u88 (R u72 Z385 72) 88),(R Z5287 u112 112),(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨(R (R (R Z1568 u78 78) u96 96) u126 126),Z7200,(R (R (R Z1568 u78 78) u96 96) u126 126),(R (R (R Z1568 u78 78) u96 96) u126 126)⟩,(R u49 Z2688 49),Z4206⟩,⟨⟨(R (R Z617 u92 92) u108 108),(R Z5658 u112 112),(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,⟨Z1853,Z7409,Z1853,Z1853⟩,(R u45 Z3125 45),(R (R Z4582 u96 96) u126 126)⟩,⟨⟨Z1003,(R Z5994 u30 30),Z1003,Z1003⟩,⟨Z2049,(R Z7703 u30 30),Z2049,Z2049⟩,Z3510,(R Z5013 u96 96)⟩⟩,⟨⟨⟨Z161,(R (R Z5178 u78 78) u112 112),Z161,Z161⟩,⟨Z1358,(R (R Z6839 u30 30) u92 92),Z1358,Z1358⟩,(R u113 Z2506 113),Z3854⟩,⟨⟨(R u65 Z440 65),(R (R Z5358 u84 84) u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1619 u87 87) u96 96),(R Z7293 u16 16),(R (R Z1619 u87 87) u96 96),(R (R Z1619 u87 87) u96 96)⟩,(R u56 Z2746 56),(R Z4270 u84 84)⟩,⟨⟨(R (R (R Z694 u16 16) u30 30) u46 46),(R (R Z5700 u112 112) u126 126),(R (R (R Z694 u16 16) u30 30) u46 46),(R (R (R Z694 u16 16) u30 30) u46 46)⟩,⟨(R Z1889 u108 108),(R Z7448 u92 92),(R Z1889 u108 108),(R Z1889 u108 108)⟩,Z3323,(R (R Z4905 u78 78) u84 84)⟩,⟨⟨(R u86 Z1126 86),Z6218,(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7773 u30 30),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3585,(R (R Z5049 u112 112) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5083 u78 78) u84 84) u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1255,Z6406,Z1255,Z1255⟩,(R u43 Z2214 43),Z3656⟩,⟨⟨Z256,(R Z5245 u126 126),Z256,Z256⟩,⟨Z1421,(R Z7003 u30 30),Z1421,Z1421⟩,(R u113 Z2550 113),(R Z4101 u112 112)⟩,⟨⟨Z499,Z5591,Z499,Z499⟩,⟨Z1771,(R (R (R Z7353 u16 16) u30 30) u92 92),Z1771,Z1771⟩,(R (R u56 (R Z2866 u24 24) 56) u64 64),Z4491⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5755 u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1970,(R Z7525 u92 92),Z1970,Z1970⟩,Z3418,(R Z4932 u112 112)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5132 u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1304,(R Z6586 u30 30),Z1304,Z1304⟩,(R u45 Z2309 45),Z3713⟩,⟨⟨(R u23 Z319 23),(R Z5269 u96 96),(R u23 Z319 23),(R u23 Z319 23)⟩,⟨Z1503,(R Z7141 u30 30),Z1503,Z1503⟩,(R u113 Z2614 113),(R Z4162 u78 78)⟩,⟨⟨Z579,Z5626,Z579,Z579⟩,⟨(R u43 Z1802 43),(R Z7373 u16 16),(R u43 Z1802 43),(R u43 Z1802 43)⟩,(R u124 Z2986 124),(R Z4555 u96 96)⟩,⟨⟨Z960,(R Z5802 u112 112),Z960,Z960⟩,⟨Z2017,(R Z7595 u92 92),Z2017,Z2017⟩,Z3464,Z4995⟩⟩,⟨⟨⟨Z88,(R Z5157 u78 78),Z88,Z88⟩,⟨Z1340,(R Z6784 u30 30),Z1340,Z1340⟩,(R (R (R Z2381 u78 78) u112 112) u126 126),Z3774⟩,⟨⟨(R u88 (R u72 Z389 72) 88),(R Z5296 u126 126),(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨Z1575,(R Z7238 u92 92),Z1575,Z1575⟩,(R u113 Z2713 113),(R Z4213 u96 96)⟩,⟨⟨(R u45 Z627 45),(R Z5665 u96 96),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1861,(R Z7434 u92 92),Z1861,Z1861⟩,(R u109 Z3150 109),(R Z4603 u112 112)⟩,⟨⟨(R Z1011 u24 24),Z6034,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z2054,(R (R Z7733 u30 30) u92 92),Z2054,Z2054⟩,Z3536,(R (R Z5019 u96 96) u126 126)⟩⟩,⟨⟨⟨(R u72 Z172 72),(R Z5196 u84 84),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1362,(R Z6849 u30 30),Z1362,Z1362⟩,(R u113 Z2511 113),Z3873⟩,⟨⟨Z463,(R Z5367 u84 84),Z463,Z463⟩,⟨(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R (R Z7298 u16 16) u30 30),(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64)⟩,(R (R Z2781 u120 120) u126 126),(R (R Z4276 u84 84) u96 96)⟩,⟨⟨(R Z746 u16 16),(R Z5711 u96 96),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u45 Z1905 45),(R Z7455 u30 30),(R u45 Z1905 45),(R u45 Z1905 45)⟩,Z3328,(R (R Z4911 u78 78) u96 96)⟩,⟨⟨(R u88 (R u86 Z1135 86) 88),(R Z6242 u16 16),(R u88 (R u86 Z1135 86) 88),(R u88 (R u86 Z1135 86) 88)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7778 u30 30),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3596,(R Z5062 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5117 u78 78) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1276,Z6422,Z1276,Z1276⟩,(R u43 Z2223 43),Z3668⟩,⟨⟨(R (R Z271 u8 8) u22 22),Z5250,(R (R Z271 u8 8) u22 22),(R (R Z271 u8 8) u22 22)⟩,⟨Z1430,(R (R Z7058 u16 16) u92 92),Z1430,Z1430⟩,(R u113 Z2554 113),(R Z4122 u78 78)⟩,⟨⟨(R Z506 u78 78),(R Z5598 u96 96),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1775,(R (R Z7357 u16 16) u92 92),Z1775,Z1775⟩,(R u113 Z2928 113),(R Z4495 u112 112)⟩,⟨⟨Z883,(R Z5762 u96 96),Z883,Z883⟩,⟨Z1982,(R Z7529 u92 92),Z1982,Z1982⟩,Z3436,(R (R Z4942 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5139 u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1309,Z6638,Z1309,Z1309⟩,(R u109 Z2314 109),Z3739⟩,⟨⟨(R u72 Z330 72),(R (R Z5275 u96 96) u126 126),(R u72 Z330 72),(R u72 Z330 72)⟩,⟨Z1510,(R (R Z7178 u16 16) u92 92),Z1510,Z1510⟩,(R u56 Z2635 56),(R (R Z4169 u78 78) u112 112)⟩,⟨⟨Z589,(R Z5638 u112 112),Z589,Z589⟩,⟨(R u107 Z1819 107),(R Z7393 u16 16),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u43 Z3019 43),(R Z4563 u96 96)⟩,⟨⟨(R Z986 u84 84),(R (R Z5830 u112 112) u126 126),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z2028,(R Z7601 u30 30),Z2028,Z2028⟩,Z3489,(R Z5002 u96 96)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5163 u78 78) u126 126),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1350,Z6790,Z1350,Z1350⟩,(R (R Z2456 u46 46) u64 64),Z3828⟩,⟨⟨(R u88 (R u72 Z395 72) 88),(R Z5340 u84 84),(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨(R u23 Z1583 23),(R Z7251 u92 92),(R u23 Z1583 23),(R u23 Z1583 23)⟩,(R u113 Z2720 113),Z4230⟩,⟨⟨(R u45 Z634 45),Z5674,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1867,Z7438,Z1867,Z1867⟩,(R (R (R Z3184 u30 30) u46 46) u64 64),(R Z4631 u112 112)⟩,⟨⟨(R u23 Z1057 23),Z6074,(R u23 Z1057 23),(R u23 Z1057 23)⟩,⟨(R u56 Z2061 56),(R (R Z7739 u30 30) u92 92),(R u56 Z2061 56),(R u56 Z2061 56)⟩,Z3553,Z5029⟩⟩,⟨⟨⟨(R u72 Z180 72),(R Z5200 u84 84),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1383,Z6858,Z1383,Z1383⟩,(R u113 Z2517 113),Z3877⟩,⟨⟨Z471,(R (R Z5374 u84 84) u96 96),Z471,Z471⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z7303 u16 16),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,(R u56 (R u23 Z2797 23) 56),(R Z4432 u96 96)⟩,⟨⟨Z750,(R Z5720 u112 112),Z750,Z750⟩,⟨(R u109 Z1925 109),Z7463,(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z3352,(R Z4915 u78 78)⟩,⟨⟨(R u23 Z1160 23),(R Z6266 u16 16),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R Z2176 u46 46),(R Z7787 u30 30),(R Z2176 u46 46),(R Z2176 u46 46)⟩,Z3616,(R Z5066 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5076 u78 78) u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u23 Z1165 23),Z6298,(R u23 Z1165 23),(R u23 Z1165 23)⟩,(R Z2202 u108 108),Z3632⟩,⟨⟨(R u1 Z200 1),Z5236,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R (R Z1411 u75 75) u92 92) u123 123),Z6941,(R (R (R Z1411 u75 75) u92 92) u123 123),(R (R (R Z1411 u75 75) u92 92) u123 123)⟩,(R u49 Z2526 49),Z4077⟩,⟨⟨Z477,(R (R Z5398 u84 84) u112 112),Z477,Z477⟩,⟨Z1742,(R Z7316 u16 16),Z1742,Z1742⟩,(R u56 Z2843 56),Z4471⟩,⟨⟨(R (R Z776 u75 75) u111 111),(R Z5730 u126 126),(R (R Z776 u75 75) u111 111),(R (R Z776 u75 75) u111 111)⟩,⟨Z1953,(R Z7491 u92 92),Z1953,Z1953⟩,Z3373,Z4925⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5122 u78 78) u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1287,Z6442,Z1287,Z1287⟩,(R u43 Z2243 43),Z3682⟩,⟨⟨(R u86 Z283 86),(R Z5258 u96 96),(R u86 Z283 86),(R u86 Z283 86)⟩,⟨(R Z1489 u30 30),(R Z7098 u30 30),(R Z1489 u30 30),(R Z1489 u30 30)⟩,Z2575,(R Z4144 u78 78)⟩,⟨⟨(R u43 Z519 43),(R Z5606 u126 126),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1780,(R (R Z7363 u16 16) u30 30),Z1780,Z1780⟩,Z2963,Z4530⟩,⟨⟨(R u86 Z927 86),(R (R Z5772 u96 96) u126 126),(R u86 Z927 86),(R u86 Z927 86)⟩,⟨Z1991,(R Z7536 u30 30),Z1991,Z1991⟩,Z3454,Z4985⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5146 u78 78) u126 126),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1317,(R (R Z6770 u16 16) u30 30),Z1317,Z1317⟩,(R u109 Z2323 109),Z3761⟩,⟨⟨(R u72 Z381 72),(R Z5283 u126 126),(R u72 Z381 72),(R u72 Z381 72)⟩,⟨Z1517,(R Z7192 u92 92),Z1517,Z1517⟩,(R u124 Z2668 124),(R Z4190 u84 84)⟩,⟨⟨(R (R (R Z614 u75 75) u92 92) u108 108),Z5655,(R (R (R Z614 u75 75) u92 92) u108 108),(R (R (R Z614 u75 75) u92 92) u108 108)⟩,⟨Z1837,Z7405,Z1837,Z1837⟩,(R u45 Z3113 45),(R (R Z4570 u96 96) u112 112)⟩,⟨⟨Z997,(R Z5966 u16 16),Z997,Z997⟩,⟨(R Z2046 u111 111),(R Z7697 u30 30),(R Z2046 u111 111),(R Z2046 u111 111)⟩,Z3498,(R Z5007 u112 112)⟩⟩,⟨⟨⟨(R Z139 u75 75),(R Z5172 u78 78),(R Z139 u75 75),(R Z139 u75 75)⟩,⟨(R Z1355 u92 92),Z6801,(R Z1355 u92 92),(R Z1355 u92 92)⟩,(R u49 Z2493 49),Z3842⟩,⟨⟨(R u72 Z401 72),(R (R Z5353 u84 84) u96 96),(R u72 Z401 72),(R u72 Z401 72)⟩,⟨(R u127 Z1611 127),(R Z7261 u30 30),(R u127 Z1611 127),(R u127 Z1611 127)⟩,(R u56 Z2736 56),(R Z4236 u112 112)⟩,⟨⟨(R u109 Z663 109),Z5687,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R Z1885 u108 108),(R (R Z7444 u30 30) u92 92),(R Z1885 u108 108),(R Z1885 u108 108)⟩,Z3317,(R (R Z4701 u112 112) u126 126)⟩,⟨⟨(R u88 (R u86 Z1122 86) 88),Z6182,(R u88 (R u86 Z1122 86) 88),(R u88 (R u86 Z1122 86) 88)⟩,⟨(R u72 Z2082 72),(R Z7770 u30 30),(R u72 Z2082 72),(R u72 Z2082 72)⟩,Z3575,(R Z5037 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5080 u78 78) u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R u23 Z1172 23) u24 24),Z6371,(R (R u23 Z1172 23) u24 24),(R (R u23 Z1172 23) u24 24)⟩,(R u43 Z2210 43),Z3641⟩,⟨⟨(R u65 Z239 65),Z5240,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1416,(R Z6982 u92 92),Z1416,Z1416⟩,(R u49 Z2531 49),(R Z4083 u96 96)⟩,⟨⟨Z488,Z5587,Z488,Z488⟩,⟨Z1768,(R Z7330 u16 16),Z1768,Z1768⟩,(R (R u56 (R Z2862 u24 24) 56) u64 64),Z4484⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5745 u112 112) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1962,Z7520,Z1962,Z1962⟩,Z3412,Z4929⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5129 u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1299,(R Z6570 u30 30),Z1299,Z1299⟩,(R u43 Z2249 43),Z3688⟩,⟨⟨(R u23 Z314 23),(R Z5263 u112 112),(R u23 Z314 23),(R u23 Z314 23)⟩,⟨Z1493,(R Z7137 u30 30),Z1493,Z1493⟩,(R u113 Z2604 113),(R (R Z4151 u78 78) u96 96)⟩,⟨⟨(R u43 Z531 43),(R Z5611 u96 96),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u43 Z1789 43),(R (R Z7367 u16 16) u30 30),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R Z2970 u60 60),(R Z4548 u126 126)⟩,⟨⟨(R u23 Z941 23),Z5789,(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1995,(R Z7578 u92 92),Z1995,Z1995⟩,Z3460,(R Z4992 u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5151 u78 78) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1327,Z6779,Z1327,Z1327⟩,(R u109 Z2327 109),Z3765⟩,⟨⟨(R u72 Z386 72),(R Z5290 u126 126),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1572,(R Z7205 u92 92),Z1572,Z1572⟩,(R u49 Z2693 49),Z4208⟩,⟨⟨Z618,(R Z5661 u126 126),Z618,Z618⟩,⟨Z1856,Z7412,Z1856,Z1856⟩,(R u127 (R u109 Z3143 109) 127),(R (R Z4583 u96 96) u126 126)⟩,⟨⟨Z1004,Z6010,Z1004,Z1004⟩,⟨Z2050,Z7721,Z2050,Z2050⟩,Z3514,(R Z5014 u96 96)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z5181 u78 78) u126 126),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R Z1359 u92 92),(R Z6843 u92 92),(R Z1359 u92 92),(R Z1359 u92 92)⟩,(R u113 Z2507 113),Z3861⟩,⟨⟨(R Z455 u75 75),(R (R Z5361 u84 84) u126 126),(R Z455 u75 75),(R Z455 u75 75)⟩,⟨(R (R (R Z1646 u16 16) u24 24) u30 30),(R Z7294 u16 16),(R (R (R Z1646 u16 16) u24 24) u30 30),(R (R (R Z1646 u16 16) u24 24) u30 30)⟩,(R u56 Z2748 56),(R (R Z4273 u84 84) u96 96)⟩,⟨⟨(R (R (R Z695 u16 16) u30 30) u46 46),(R Z5708 u96 96),(R (R (R Z695 u16 16) u30 30) u46 46),(R (R (R Z695 u16 16) u30 30) u46 46)⟩,⟨Z1890,(R Z7450 u92 92),Z1890,Z1890⟩,Z3325,(R Z4908 u78 78)⟩,⟨⟨(R u88 (R u86 Z1132 86) 88),Z6222,(R u88 (R u86 Z1132 86) 88),(R u88 (R u86 Z1132 86) 88)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7774 u30 30),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3589,(R (R Z5057 u78 78) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5086 u78 78) u84 84) u126 126),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1257,(R Z6410 u92 92),Z1257,Z1257⟩,(R u43 Z2216 43),Z3658⟩,⟨⟨Z265,Z5247,Z265,Z265⟩,⟨Z1424,(R Z7005 u30 30),Z1424,Z1424⟩,(R u113 Z2551 113),(R Z4102 u112 112)⟩,⟨⟨Z500,Z5592,Z500,Z500⟩,⟨Z1772,(R (R Z7354 u16 16) u92 92),Z1772,Z1772⟩,(R u49 Z2898 49),Z4492⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5756 u96 96) u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1975,(R Z7526 u92 92),Z1975,Z1975⟩,Z3432,(R Z4935 u126 126)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5133 u78 78) u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1305,(R Z6590 u30 30),Z1305,Z1305⟩,(R u45 Z2310 45),Z3716⟩,⟨⟨(R u23 Z320 23),(R Z5270 u96 96),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1506,(R Z7143 u30 30),Z1506,Z1506⟩,(R u113 Z2617 113),(R Z4165 u78 78)⟩,⟨⟨(R Z586 u16 16),(R Z5627 u112 112),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u43 Z1804 43),(R Z7381 u16 16),(R u43 Z1804 43),(R u43 Z1804 43)⟩,(R u124 Z2987 124),(R Z4558 u96 96)⟩,⟨⟨(R (R Z983 u84 84) u87 87),(R (R Z5809 u112 112) u126 126),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z2018,(R Z7597 u30 30),Z2018,Z2018⟩,Z3465,Z4996⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5158 u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1341,Z6785,Z1341,Z1341⟩,(R u45 (R u43 Z2383 43) 45),Z3800⟩,⟨⟨(R u72 Z390 72),(R Z5298 u112 112),(R u72 Z390 72),(R u72 Z390 72)⟩,⟨(R u23 Z1577 23),(R Z7239 u30 30),(R u23 Z1577 23),(R u23 Z1577 23)⟩,(R u113 Z2714 113),(R Z4214 u96 96)⟩,⟨⟨(R u45 Z628 45),(R Z5666 u96 96),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1862,(R Z7435 u30 30),Z1862,Z1862⟩,(R u109 Z3151 109),Z4626⟩,⟨⟨(R Z1014 u24 24),(R Z6038 u16 16),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u56 Z2055 56),(R (R Z7735 u30 30) u92 92),(R u56 Z2055 56),(R u56 Z2055 56)⟩,Z3538,Z5021⟩⟩,⟨⟨⟨(R u72 Z174 72),(R Z5197 u84 84),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1365,(R Z6850 u30 30),Z1365,Z1365⟩,(R u113 Z2512 113),Z3874⟩,⟨⟨Z465,(R (R Z5368 u84 84) u112 112),Z465,Z465⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),(R Z7299 u16 16),(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,Z2787,(R Z4290 u84 84)⟩,⟨⟨(R Z747 u16 16),(R (R Z5712 u96 96) u112 112),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1913,(R Z7456 u30 30),Z1913,Z1913⟩,Z3337,(R Z4912 u78 78)⟩,⟨⟨(R u88 (R u86 Z1136 86) 88),(R (R Z6257 u16 16) u30 30),(R u88 (R u86 Z1136 86) 88),(R u88 (R u86 Z1136 86) 88)⟩,⟨Z2155,(R Z7782 u30 30),Z2155,Z2155⟩,Z3613,(R (R Z5063 u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5118 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1278,Z6426,Z1278,Z1278⟩,(R u43 Z2224 43),Z3670⟩,⟨⟨(R Z272 u22 22),Z5251,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R Z1435 u60 60),(R Z7066 u16 16),(R Z1435 u60 60),(R Z1435 u60 60)⟩,(R u113 Z2555 113),(R Z4124 u78 78)⟩,⟨⟨(R Z507 u78 78),Z5600,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1776,(R (R Z7358 u16 16) u92 92),Z1776,Z1776⟩,(R Z2942 u123 123),(R Z4514 u96 96)⟩,⟨⟨(R Z906 u22 22),(R (R Z5763 u96 96) u112 112),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1986,(R Z7531 u30 30),Z1986,Z1986⟩,Z3437,(R (R Z4947 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5140 u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1310,Z6658,Z1310,Z1310⟩,(R u109 Z2315 109),Z3756⟩,⟨⟨(R u72 Z331 72),Z5277,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1513,(R (R Z7179 u16 16) u30 30),Z1513,Z1513⟩,(R u56 Z2640 56),(R (R Z4170 u78 78) u112 112)⟩,⟨⟨(R Z590 u16 16),(R Z5641 u126 126),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u107 Z1827 107),Z7400,(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u128 (R u124 Z3089 124) 128),(R Z4565 u96 96)⟩,⟨⟨(R Z988 u87 87),(R Z5838 u112 112),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z2038,Z7620,Z2038,Z2038⟩,Z3491,Z5003⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5165 u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1351,(R Z6796 u92 92),Z1351,Z1351⟩,(R (R Z2457 u16 16) u46 46),Z3829⟩,⟨⟨(R u88 (R u72 Z396 72) 88),(R Z5341 u84 84),(R u88 (R u72 Z396 72) 88),(R u88 (R u72 Z396 72) 88)⟩,⟨Z1584,(R Z7255 u92 92),Z1584,Z1584⟩,(R u113 Z2725 113),Z4232⟩,⟨⟨(R u45 Z638 45),(R Z5675 u112 112),(R u45 Z638 45),(R u45 Z638 45)⟩,⟨Z1875,Z7439,Z1875,Z1875⟩,(R u128 (R u127 Z3239 127) 128),(R Z4673 u112 112)⟩,⟨⟨(R Z1067 u22 22),Z6078,(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨(R u56 Z2063 56),(R Z7746 u92 92),(R u56 Z2063 56),(R u56 Z2063 56)⟩,Z3557,Z5030⟩⟩,⟨⟨⟨Z182,(R Z5202 u84 84),Z182,Z182⟩,⟨Z1384,Z6869,Z1384,Z1384⟩,(R u113 Z2521 113),Z3878⟩,⟨⟨Z472,(R (R Z5375 u84 84) u96 96),Z472,Z472⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z7305 u16 16),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u127 Z2827 127),(R Z4449 u112 112)⟩,⟨⟨Z758,(R Z5723 u126 126),Z758,Z758⟩,⟨(R u109 Z1930 109),Z7474,(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z3353,(R (R Z4916 u78 78) u112 112)⟩,⟨⟨(R u23 Z1161 23),(R Z6270 u16 16),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R Z2177 u46 46),(R Z7788 u30 30),(R Z2177 u46 46),(R Z2177 u46 46)⟩,Z3617,(R Z5067 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5077 u78 78) u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u23 Z1167 23),Z6338,(R u23 Z1167 23),(R u23 Z1167 23)⟩,(R Z2203 u108 108),Z3633⟩,⟨⟨(R u1 Z201 1),(R Z5237 u96 96),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1412 u75 75) u123 123),Z6943,(R (R Z1412 u75 75) u123 123),(R (R Z1412 u75 75) u123 123)⟩,(R u49 Z2527 49),Z4079⟩,⟨⟨Z478,(R (R Z5403 u84 84) u112 112),Z478,Z478⟩,⟨Z1754,(R Z7318 u16 16),Z1754,Z1754⟩,(R u56 Z2846 56),(R Z4474 u96 96)⟩,⟨⟨(R u72 Z808 72),(R Z5733 u112 112),(R u72 Z808 72),(R u72 Z808 72)⟩,⟨Z1955,(R Z7492 u30 30),Z1955,Z1955⟩,Z3375,Z4926⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5125 u78 78) u126 126),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1290,(R Z6498 u30 30),Z1290,Z1290⟩,(R u43 Z2244 43),Z3683⟩,⟨⟨(R u72 Z286 72),Z5259,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R Z1490 u30 30),(R Z7119 u30 30),(R Z1490 u30 30),(R Z1490 u30 30)⟩,(R u49 Z2579 49),(R Z4146 u78 78)⟩,⟨⟨(R u43 Z522 43),(R Z5608 u96 96),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1781,(R (R Z7364 u16 16) u30 30),Z1781,Z1781⟩,Z2964,Z4532⟩,⟨⟨(R u86 Z928 86),(R (R Z5774 u96 96) u112 112),(R u86 Z928 86),(R u86 Z928 86)⟩,⟨Z1992,Z7541,Z1992,Z1992⟩,Z3455,(R Z4986 u112 112)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5148 u78 78) u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1321,(R Z6774 u16 16),Z1321,Z1321⟩,(R u109 Z2324 109),Z3762⟩,⟨⟨(R u88 (R u72 Z382 72) 88),Z5285,(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨Z1518,(R Z7193 u30 30),Z1518,Z1518⟩,(R (R Z2677 u84 84) u120 120),Z4202⟩,⟨⟨(R (R (R Z615 u75 75) u92 92) u108 108),Z5656,(R (R (R Z615 u75 75) u92 92) u108 108),(R (R (R Z615 u75 75) u92 92) u108 108)⟩,⟨Z1849,Z7406,Z1849,Z1849⟩,(R u45 Z3115 45),(R (R Z4572 u96 96) u112 112)⟩,⟨⟨Z998,Z5970,Z998,Z998⟩,⟨(R Z2047 u111 111),(R Z7701 u30 30),(R Z2047 u111 111),(R Z2047 u111 111)⟩,Z3500,(R Z5010 u126 126)⟩⟩,⟨⟨⟨Z141,(R (R Z5173 u78 78) u112 112),Z141,Z141⟩,⟨(R Z1356 u92 92),Z6803,(R Z1356 u92 92),(R Z1356 u92 92)⟩,(R u49 Z2496 49),Z3843⟩,⟨⟨(R u1 Z414 1),(R Z5355 u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u127 Z1614 127),(R Z7263 u30 30),(R u127 Z1614 127),(R u127 Z1614 127)⟩,(R u56 Z2737 56),(R Z4246 u126 126)⟩,⟨⟨(R u109 Z664 109),(R Z5693 u112 112),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R Z1887 u108 108),(R Z7445 u92 92),(R Z1887 u108 108),(R Z1887 u108 108)⟩,Z3321,(R (R Z4703 u112 112) u126 126)⟩,⟨⟨(R u88 (R u86 Z1123 86) 88),(R Z6198 u30 30),(R u88 (R u86 Z1123 86) 88),(R u88 (R u86 Z1123 86) 88)⟩,⟨(R u72 Z2088 72),(R Z7771 u30 30),(R u72 Z2088 72),(R u72 Z2088 72)⟩,Z3581,(R Z5042 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5081 u78 78) u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R u23 Z1173 23) u24 24),Z6386,(R (R u23 Z1173 23) u24 24),(R (R u23 Z1173 23) u24 24)⟩,(R u43 Z2212 43),Z3653⟩,⟨⟨Z244,Z5241,Z244,Z244⟩,⟨Z1418,Z6990,Z1418,Z1418⟩,(R u49 Z2532 49),(R Z4084 u96 96)⟩,⟨⟨Z489,(R Z5588 u96 96),Z489,Z489⟩,⟨Z1769,(R (R Z7343 u16 16) u92 92),Z1769,Z1769⟩,(R (R u56 (R Z2864 u24 24) 56) u64 64),Z4489⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5753 u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1964 u46 46),(R (R Z7522 u30 30) u92 92),(R Z1964 u46 46),(R Z1964 u46 46)⟩,Z3415,Z4930⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5130 u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1301,(R Z6574 u30 30),Z1301,Z1301⟩,(R u43 Z2251 43),Z3708⟩,⟨⟨(R u23 Z317 23),(R Z5266 u126 126),(R u23 Z317 23),(R u23 Z317 23)⟩,⟨Z1494,(R Z7139 u30 30),Z1494,Z1494⟩,(R u113 Z2605 113),(R (R Z4152 u78 78) u96 96)⟩,⟨⟨(R u43 Z532 43),(R (R Z5612 u96 96) u112 112),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R u43 Z1792 43),(R (R Z7368 u16 16) u30 30),(R u43 Z1792 43),(R u43 Z1792 43)⟩,(R u124 Z2975 124),(R Z4553 u96 96)⟩,⟨⟨(R u23 Z953 23),Z5790,(R u23 Z953 23),(R u23 Z953 23)⟩,⟨Z1996,(R Z7579 u30 30),Z1996,Z1996⟩,Z3462,Z4993⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5152 u78 78) u96 96) u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1338,Z6782,Z1338,Z1338⟩,(R (R u109 Z2328 109) u111 111),Z3769⟩,⟨⟨(R u88 (R u72 Z387 72) 88),Z5292,(R u88 (R u72 Z387 72) 88),(R u88 (R u72 Z387 72) 88)⟩,⟨Z1573,(R Z7206 u30 30),Z1573,Z1573⟩,(R u49 Z2700 49),Z4209⟩,⟨⟨(R u45 Z622 45),(R Z5663 u96 96),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1858,(R Z7413 u92 92),Z1858,Z1858⟩,(R u127 (R u109 Z3145 109) 127),(R Z4601 u112 112)⟩,⟨⟨Z1005,Z6018,Z1005,Z1005⟩,⟨Z2051,Z7728,Z2051,Z2051⟩,Z3515,(R Z5015 u96 96)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R (R Z5185 u78 78) u112 112) u126 126),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1360,(R Z6845 u92 92),Z1360,Z1360⟩,(R u113 Z2508 113),Z3866⟩,⟨⟨Z459,(R (R Z5363 u84 84) u96 96),Z459,Z459⟩,⟨(R (R (R Z1647 u24 24) u30 30) u64 64),(R Z7296 u16 16),(R (R (R Z1647 u24 24) u30 30) u64 64),(R (R (R Z1647 u24 24) u30 30) u64 64)⟩,(R u86 Z2770 86),(R (R Z4274 u84 84) u96 96)⟩,⟨⟨(R (R (R Z697 u16 16) u30 30) u46 46),(R Z5709 u96 96),(R (R (R Z697 u16 16) u30 30) u46 46),(R (R (R Z697 u16 16) u30 30) u46 46)⟩,⟨(R u45 Z1892 45),(R Z7451 u92 92),(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z3326,(R Z4909 u78 78)⟩,⟨⟨(R u88 (R u86 Z1133 86) 88),(R Z6234 u16 16),(R u88 (R u86 Z1133 86) 88),(R u88 (R u86 Z1133 86) 88)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7776 u30 30),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z3591,(R Z5060 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5115 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1267,(R Z6414 u30 30),Z1267,Z1267⟩,(R u43 Z2218 43),Z3660⟩,⟨⟨(R (R Z268 u8 8) u22 22),(R Z5248 u96 96),(R (R Z268 u8 8) u22 22),(R (R Z268 u8 8) u22 22)⟩,⟨Z1425,Z7010,Z1425,Z1425⟩,(R u113 Z2552 113),(R Z4103 u112 112)⟩,⟨⟨Z501,(R Z5593 u112 112),Z501,Z501⟩,⟨Z1773,(R (R Z7355 u16 16) u92 92),Z1773,Z1773⟩,(R u49 Z2902 49),(R Z4493 u112 112)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5759 u96 96) u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1980,(R Z7527 u92 92),Z1980,Z1980⟩,Z3433,(R Z4939 u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5136 u78 78) u126 126),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1306,(R Z6594 u30 30),Z1306,Z1306⟩,(R u45 Z2311 45),Z3722⟩,⟨⟨(R Z322 u8 8),(R Z5271 u96 96),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1507,(R Z7173 u16 16),Z1507,Z1507⟩,(R Z2626 u123 123),(R Z4166 u78 78)⟩,⟨⟨(R Z587 u16 16),(R Z5630 u126 126),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u107 Z1815 107),(R Z7385 u16 16),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u124 Z2988 124),(R Z4561 u96 96)⟩,⟨⟨(R (R Z984 u84 84) u87 87),(R Z5823 u112 112),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z2020,(R Z7599 u30 30),Z2020,Z2020⟩,Z3467,(R Z4997 u112 112)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5159 u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1342,Z6787,Z1342,Z1342⟩,(R u45 (R u43 Z2393 43) 45),Z3823⟩,⟨⟨(R u88 (R u72 Z391 72) 88),(R Z5301 u126 126),(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨Z1578,Z7246,Z1578,Z1578⟩,(R u113 Z2718 113),(R Z4216 u96 96)⟩,⟨⟨(R u45 Z631 45),(R (R Z5667 u96 96) u112 112),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1863,Z7436,Z1863,Z1863⟩,(R (R (R Z3181 u30 30) u46 46) u64 64),Z4628⟩,⟨⟨Z1042,Z6050,Z1042,Z1042⟩,⟨(R u56 Z2057 56),(R (R Z7736 u30 30) u92 92),(R u56 Z2057 56),(R u56 Z2057 56)⟩,Z3540,Z5023⟩⟩,⟨⟨⟨Z176,(R (R Z5198 u84 84) u96 96),Z176,Z176⟩,⟨Z1381,(R Z6851 u30 30),Z1381,Z1381⟩,(R u113 Z2514 113),Z3875⟩,⟨⟨Z466,(R (R Z5371 u84 84) u126 126),Z466,Z466⟩,⟨(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),(R Z7301 u16 16),(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64)⟩,(R u56 Z2793 56),(R (R Z4294 u84 84) u112 112)⟩,⟨⟨(R Z748 u16 16),(R (R Z5715 u96 96) u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u109 Z1918 109),(R Z7457 u30 30),(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z3339,(R Z4913 u78 78)⟩,⟨⟨(R u86 Z1146 86),(R (R Z6258 u16 16) u30 30),(R u86 Z1146 86),(R u86 Z1146 86)⟩,⟨Z2171,(R Z7783 u30 30),Z2171,Z2171⟩,Z3614,(R Z5064 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5119 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1281,Z6430,Z1281,Z1281⟩,(R u43 Z2225 43),Z3671⟩,⟨⟨(R (R Z273 u8 8) u22 22),Z5252,(R (R Z273 u8 8) u22 22),(R (R Z273 u8 8) u22 22)⟩,⟨(R Z1437 u60 60),Z7071,(R Z1437 u60 60),(R Z1437 u60 60)⟩,(R u113 Z2556 113),(R (R Z4126 u78 78) u84 84)⟩,⟨⟨(R Z508 u78 78),Z5601,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1777,(R (R Z7359 u16 16) u92 92),Z1777,Z1777⟩,Z2946,(R Z4516 u96 96)⟩,⟨⟨Z907,(R (R Z5766 u96 96) u126 126),Z907,Z907⟩,⟨Z1987,(R Z7533 u30 30),Z1987,Z1987⟩,Z3439,Z4979⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5141 u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1311,Z6742,Z1311,Z1311⟩,(R u109 Z2316 109),Z3758⟩,⟨⟨(R u72 Z333 72),Z5278,(R u72 Z333 72),(R u72 Z333 72)⟩,⟨Z1514,(R Z7183 u16 16),Z1514,Z1514⟩,(R u56 Z2647 56),(R (R Z4171 u78 78) u112 112)⟩,⟨⟨(R Z591 u16 16),(R (R Z5645 u112 112) u126 126),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u107 Z1828 107),(R Z7401 u92 92),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u124 (R (R (R Z3102 u92 92) u108 108) u123 123) 124),(R Z4566 u96 96)⟩,⟨⟨Z991,(R (R Z5845 u112 112) u126 126),Z991,Z991⟩,⟨Z2041,(R (R Z7688 u30 30) u92 92),Z2041,Z2041⟩,Z3493,Z5004⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5166 u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1352,(R Z6797 u30 30),Z1352,Z1352⟩,(R (R (R Z2458 u16 16) u46 46) u64 64),Z3830⟩,⟨⟨(R u72 Z397 72),(R (R Z5342 u84 84) u96 96),(R u72 Z397 72),(R u72 Z397 72)⟩,⟨(R u23 Z1586 23),(R Z7257 u30 30),(R u23 Z1586 23),(R u23 Z1586 23)⟩,(R u113 Z2726 113),(R Z4233 u112 112)⟩,⟨⟨(R u109 Z657 109),Z5681,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1876,Z7440,Z1876,Z1876⟩,(R u128 (R u127 Z3241 127) 128),(R Z4675 u112 112)⟩,⟨⟨(R u86 Z1076 86),Z6086,(R u86 Z1076 86),(R u86 Z1076 86)⟩,⟨(R u56 Z2066 56),(R Z7754 u92 92),(R u56 Z2066 56),(R u56 Z2066 56)⟩,Z3560,(R Z5031 u112 112)⟩⟩,⟨⟨⟨(R u72 Z185 72),(R (R Z5203 u84 84) u112 112),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1385,(R (R Z6922 u16 16) u92 92),Z1385,Z1385⟩,(R u49 Z2523 49),Z3879⟩,⟨⟨Z474,(R (R Z5376 u84 84) u96 96),Z474,Z474⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z7310 u16 16) u92 92),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u127 Z2830 127),(R Z4450 u112 112)⟩,⟨⟨(R (R Z772 u75 75) u111 111),Z5725,(R (R Z772 u75 75) u111 111),(R (R Z772 u75 75) u111 111)⟩,⟨(R u109 Z1931 109),Z7477,(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z3355,(R (R Z4919 u78 78) u126 126)⟩,⟨⟨(R u23 Z1162 23),(R Z6274 u16 16),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨(R Z2178 u46 46),(R Z7789 u30 30),(R Z2178 u46 46),(R Z2178 u46 46)⟩,Z3618,(R (R Z5068 u78 78) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z5078 u78 78) u84 84) u96 96),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u23 Z1168 23),Z6350,(R u23 Z1168 23),(R u23 Z1168 23)⟩,(R Z2204 u108 108),Z3635⟩,⟨⟨(R u65 Z232 65),Z5238,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1414,Z6944,Z1414,Z1414⟩,(R u49 Z2529 49),(R Z4081 u96 96)⟩,⟨⟨Z483,(R (R Z5406 u84 84) u126 126),Z483,Z483⟩,⟨Z1755,(R (R Z7322 u16 16) u92 92),Z1755,Z1755⟩,(R u56 Z2852 56),(R Z4476 u96 96)⟩,⟨⟨(R (R (R Z826 u78 78) u96 96) u112 112),(R Z5738 u112 112),(R (R (R Z826 u78 78) u96 96) u112 112),(R (R (R Z826 u78 78) u96 96) u112 112)⟩,⟨Z1956,(R Z7512 u92 92),Z1956,Z1956⟩,Z3378,(R Z4927 u96 96)⟩⟩,⟨⟨⟨Z35,(R Z5127 u78 78),Z35,Z35⟩,⟨Z1292,(R (R Z6534 u30 30) u92 92),Z1292,Z1292⟩,(R u43 Z2246 43),Z3684⟩,⟨⟨(R u86 (R u72 Z289 72) 86),Z5260,(R u86 (R u72 Z289 72) 86),(R u86 (R u72 Z289 72) 86)⟩,⟨(R Z1491 u30 30),Z7126,(R Z1491 u30 30),(R Z1491 u30 30)⟩,(R u49 Z2588 49),(R (R Z4149 u78 78) u96 96)⟩,⟨⟨(R u43 Z525 43),(R Z5609 u96 96),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1782,(R (R Z7365 u16 16) u30 30),Z1782,Z1782⟩,Z2965,(R Z4533 u112 112)⟩,⟨⟨(R Z933 u84 84),(R (R Z5777 u96 96) u126 126),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1993,Z7552,Z1993,Z1993⟩,Z3456,(R Z4989 u126 126)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5149 u78 78) u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1322,(R Z6775 u16 16),Z1322,Z1322⟩,(R u109 Z2325 109),Z3763⟩,⟨⟨(R u72 Z384 72),Z5286,(R u72 Z384 72),(R u72 Z384 72)⟩,⟨(R u86 Z1550 86),Z7196,(R u86 Z1550 86),(R u86 Z1550 86)⟩,(R u49 Z2687 49),Z4204⟩,⟨⟨(R (R (R Z616 u75 75) u92 92) u108 108),Z5657,(R (R (R Z616 u75 75) u92 92) u108 108),(R (R (R Z616 u75 75) u92 92) u108 108)⟩,⟨Z1850,Z7408,Z1850,Z1850⟩,(R u45 Z3124 45),(R (R Z4581 u96 96) u126 126)⟩,⟨⟨Z999,Z5978,Z999,Z999⟩,⟨(R Z2048 u111 111),(R Z7702 u30 30),(R Z2048 u111 111),(R Z2048 u111 111)⟩,Z3508,(R Z5012 u96 96)⟩⟩,⟨⟨⟨Z149,(R (R Z5176 u78 78) u126 126),Z149,Z149⟩,⟨(R Z1357 u92 92),Z6837,(R Z1357 u92 92),(R Z1357 u92 92)⟩,(R u49 Z2505 49),Z3848⟩,⟨⟨(R u65 Z437 65),(R Z5357 u84 84),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u127 Z1617 127),Z7281,(R u127 Z1617 127),(R u127 Z1617 127)⟩,(R u56 Z2745 56),(R Z4248 u126 126)⟩,⟨⟨(R (R Z693 u16 16) u46 46),(R Z5696 u126 126),(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨(R Z1888 u108 108),(R Z7447 u92 92),(R Z1888 u108 108),(R Z1888 u108 108)⟩,Z3322,(R Z4904 u78 78)⟩,⟨⟨(R u88 (R u86 Z1125 86) 88),Z6210,(R u88 (R u86 Z1125 86) 88),(R u88 (R u86 Z1125 86) 88)⟩,⟨(R (R Z2096 u112 112) u120 120),(R Z7772 u30 30),(R (R Z2096 u112 112) u120 120),(R (R Z2096 u112 112) u120 120)⟩,Z3583,(R Z5045 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5082 u78 78) u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1254,Z6391,Z1254,Z1254⟩,(R u43 Z2213 43),Z3654⟩,⟨⟨Z247,(R Z5242 u112 112),Z247,Z247⟩,⟨Z1419,(R Z6999 u92 92),Z1419,Z1419⟩,(R u113 Z2549 113),Z4092⟩,⟨⟨Z495,Z5590,Z495,Z495⟩,⟨Z1770,(R (R Z7344 u16 16) u30 30),Z1770,Z1770⟩,(R (R u56 (R Z2865 u24 24) 56) u64 64),Z4490⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5754 u96 96),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1967 u46 46),(R Z7523 u92 92),(R Z1967 u46 46),(R Z1967 u46 46)⟩,Z3417,Z4931⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5131 u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1302,(R Z6578 u30 30),Z1302,Z1302⟩,(R u45 Z2307 45),Z3710⟩,⟨⟨Z318,(R Z5268 u96 96),Z318,Z318⟩,⟨Z1497,(R Z7140 u30 30),Z1497,Z1497⟩,(R u113 Z2613 113),(R Z4158 u78 78)⟩,⟨⟨Z565,(R (R Z5615 u96 96) u126 126),Z565,Z565⟩,⟨(R u43 Z1801 43),(R Z7371 u16 16),(R u43 Z1801 43),(R u43 Z1801 43)⟩,(R u124 Z2976 124),(R Z4554 u96 96)⟩,⟨⟨(R u23 Z954 23),(R Z5791 u112 112),(R u23 Z954 23),(R u23 Z954 23)⟩,⟨Z2006,Z7586,Z2006,Z2006⟩,Z3463,Z4994⟩⟩,⟨⟨⟨Z87,(R (R (R Z5155 u78 78) u96 96) u126 126),Z87,Z87⟩,⟨Z1339,(R Z6783 u92 92),Z1339,Z1339⟩,(R u109 Z2360 109),Z3773⟩,⟨⟨(R u72 Z388 72),(R Z5293 u112 112),(R u72 Z388 72),(R u72 Z388 72)⟩,⟨(R u23 Z1574 23),Z7211,(R u23 Z1574 23),(R u23 Z1574 23)⟩,(R u113 Z2708 113),Z4211⟩,⟨⟨(R u45 Z625 45),(R Z5664 u96 96),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1859,Z7421,Z1859,Z1859⟩,(R u127 (R u109 Z3147 109) 127),(R Z4602 u112 112)⟩,⟨⟨Z1009,Z6022,Z1009,Z1009⟩,⟨(R u56 Z2052 56),Z7730,(R u56 Z2052 56),(R u56 Z2052 56)⟩,Z3517,(R (R Z5016 u96 96) u112 112)⟩⟩,⟨⟨⟨Z165,(R Z5195 u84 84),Z165,Z165⟩,⟨Z1361,(R Z6848 u30 30),Z1361,Z1361⟩,(R u113 Z2510 113),Z3868⟩,⟨⟨Z460,(R Z5365 u84 84),Z460,Z460⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R Z7297 u16 16) u92 92),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,(R u86 Z2779 86),(R (R Z4275 u84 84) u96 96)⟩,⟨⟨Z724,(R Z5710 u96 96),Z724,Z724⟩,⟨(R u45 Z1904 45),(R Z7453 u30 30),(R u45 Z1904 45),(R u45 Z1904 45)⟩,Z3327,(R Z4910 u78 78)⟩,⟨⟨(R u88 (R u86 Z1134 86) 88),(R Z6238 u16 16),(R u88 (R u86 Z1134 86) 88),(R u88 (R u86 Z1134 86) 88)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7777 u30 30),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3595,(R Z5061 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5116 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1275,Z6418,Z1275,Z1275⟩,(R u43 Z2222 43),Z3665⟩,⟨⟨(R (R Z270 u8 8) u22 22),Z5249,(R (R Z270 u8 8) u22 22),(R (R Z270 u8 8) u22 22)⟩,⟨Z1427,Z7011,Z1427,Z1427⟩,(R u113 Z2553 113),(R Z4104 u112 112)⟩,⟨⟨Z505,(R Z5596 u126 126),Z505,Z505⟩,⟨Z1774,(R (R Z7356 u16 16) u92 92),Z1774,Z1774⟩,(R u113 Z2924 113),(R Z4494 u112 112)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5761 u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1981,(R Z7528 u92 92),Z1981,Z1981⟩,Z3434,(R Z4940 u84 84)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5138 u78 78) u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1307,Z6630,Z1307,Z1307⟩,(R (R u45 Z2312 45) u46 46),Z3733⟩,⟨⟨(R u72 Z328 72),(R (R Z5272 u96 96) u112 112),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1509,(R Z7177 u16 16),Z1509,Z1509⟩,Z2628,(R Z4167 u78 78)⟩,⟨⟨(R Z588 u16 16),Z5632,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u107 Z1818 107),(R Z7386 u16 16),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R Z2997 u126 126),(R Z4562 u96 96)⟩,⟨⟨(R (R Z985 u84 84) u87 87),(R Z5826 u126 126),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z2021,(R Z7600 u30 30),Z2021,Z2021⟩,Z3488,(R Z5000 u126 126)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5160 u78 78) u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1343,Z6788,Z1343,Z1343⟩,(R u45 (R u43 Z2395 43) 45),Z3826⟩,⟨⟨(R u88 (R u72 Z393 72) 88),(R (R Z5305 u112 112) u126 126),(R u88 (R u72 Z393 72) 88),(R u88 (R u72 Z393 72) 88)⟩,⟨(R u23 Z1580 23),(R (R Z7248 u30 30) u92 92),(R u23 Z1580 23),(R u23 Z1580 23)⟩,(R u113 Z2719 113),Z4218⟩,⟨⟨(R u45 Z633 45),(R (R Z5670 u96 96) u126 126),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1866,Z7437,Z1866,Z1866⟩,(R (R (R Z3182 u30 30) u46 46) u64 64),(R Z4629 u112 112)⟩,⟨⟨(R u23 Z1056 23),(R Z6066 u30 30),(R u23 Z1056 23),(R u23 Z1056 23)⟩,⟨Z2060,(R (R Z7737 u30 30) u92 92),Z2060,Z2060⟩,Z3543,(R Z5024 u112 112)⟩⟩,⟨⟨⟨(R u72 Z178 72),(R Z5199 u84 84),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1382,(R Z6852 u30 30),Z1382,Z1382⟩,(R u113 Z2515 113),Z3876⟩,⟨⟨Z470,(R (R Z5373 u84 84) u96 96),Z470,Z470⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z7302 u16 16),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u56 (R u23 Z2794 23) 56),(R Z4430 u96 96)⟩,⟨⟨(R Z749 u16 16),Z5718,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u109 Z1924 109),(R Z7459 u30 30),(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z3351,(R Z4914 u78 78)⟩,⟨⟨(R u23 Z1159 23),(R Z6262 u16 16),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2175,(R Z7784 u30 30),Z2175,Z2175⟩,Z3615,(R Z5065 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5120 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1284,Z6434,Z1284,Z1284⟩,(R u107 Z2232 107),Z3672⟩,⟨⟨(R u86 (R u72 Z276 72) 86),(R Z5253 u112 112),(R u86 (R u72 Z276 72) 86),(R u86 (R u72 Z276 72) 86)⟩,⟨Z1466,Z7076,Z1466,Z1466⟩,(R u113 Z2557 113),(R Z4138 u78 78)⟩,⟨⟨(R Z510 u78 78),Z5602,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1778,(R (R Z7360 u16 16) u92 92),Z1778,Z1778⟩,Z2952,Z4522⟩,⟨⟨(R Z908 u22 22),(R Z5768 u96 96),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1988,(R Z7534 u30 30),Z1988,Z1988⟩,Z3451,(R Z4981 u96 96)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5142 u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1315,(R Z6764 u16 16),Z1315,Z1315⟩,(R u109 Z2317 109),Z3759⟩,⟨⟨(R u72 Z335 72),Z5279,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1515,(R Z7186 u16 16),Z1515,Z1515⟩,(R Z2652 u60 60),(R (R Z4172 u78 78) u112 112)⟩,⟨⟨Z602,(R Z5653 u96 96),Z602,Z602⟩,⟨(R u107 Z1830 107),(R Z7402 u30 30),(R u107 Z1830 107),(R u107 Z1830 107)⟩,Z3105,(R Z4567 u96 96)⟩,⟨⟨Z992,(R (R Z5855 u112 112) u126 126),Z992,Z992⟩,⟨(R Z2043 u111 111),(R Z7689 u92 92),(R Z2043 u111 111),(R Z2043 u111 111)⟩,Z3495,Z5005⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5167 u78 78) u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1353,Z6798,Z1353,Z1353⟩,(R (R (R Z2459 u16 16) u46 46) u64 64),Z3831⟩,⟨⟨(R u88 (R u72 Z398 72) 88),(R (R Z5347 u84 84) u112 112),(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,⟨(R u23 Z1589 23),(R Z7259 u30 30),(R u23 Z1589 23),(R u23 Z1589 23)⟩,Z2731,(R Z4234 u112 112)⟩,⟨⟨(R u109 Z659 109),(R Z5682 u112 112),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1879,Z7441,Z1879,Z1879⟩,(R u128 (R u127 Z3246 127) 128),(R Z4686 u126 126)⟩,⟨⟨(R u86 Z1077 86),Z6118,(R u86 Z1077 86),(R u86 Z1077 86)⟩,⟨Z2076,(R Z7757 u92 92),Z2076,Z2076⟩,Z3572,(R Z5034 u126 126)⟩⟩,⟨⟨⟨(R Z191 u84 84),(R (R Z5206 u84 84) u126 126),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R (R (R Z1409 u75 75) u92 92) u123 123),Z6935,(R (R (R Z1409 u75 75) u92 92) u123 123),(R (R (R Z1409 u75 75) u92 92) u123 123)⟩,(R u49 Z2524 49),Z3881⟩,⟨⟨Z475,(R (R (R Z5377 u84 84) u96 96) u112 112),Z475,Z475⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z7311 u16 16) u30 30),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R (R Z2836 u87 87) u120 120),(R Z4451 u112 112)⟩,⟨⟨(R (R Z773 u75 75) u111 111),Z5726,(R (R Z773 u75 75) u111 111),(R (R Z773 u75 75) u111 111)⟩,⟨Z1939,Z7484,Z1939,Z1939⟩,Z3357,(R Z4921 u84 84)⟩,⟨⟨(R u23 Z1163 23),(R Z6278 u16 16),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z2199,(R Z7791 u30 30),Z2199,Z2199⟩,Z3619,(R (R Z5071 u78 78) u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22858 ok22858)
