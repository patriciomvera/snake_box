import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s16621 : Store4 := (node (node (node (node (node (lf 57349) (lf 16443187379) (lf 1621357445551800420) (lf 105564659515438)) (node (lf 11476787339) (lf 1126004373065261226) (lf 62129722695729) (lf 116012436815920)) (node (lf 1581217) (lf 125907571875973) (lf 16980599019) (lf 1153024868229808142)) (node (lf 1053936882281627786) (lf 1098995421161226388) (lf 3178813) (lf 1153024870645727282))) (node (node (lf 1597579) (lf 846777896962130068) (lf 7315742763) (lf 16644735148)) (node (lf 113259295359110) (lf 12953559213) (lf 141303419347153) (lf 936838891573641224)) (node (lf 1315106069256880132) (lf 128107132035209) (lf 141304157634800) (lf 140749300826160)) (node (lf 130304007577741) (lf 942187) (lf 3342697) (lf 140751448555582))) (node (node (lf 11074084997) (lf 100617327796375) (lf 139104396091627) (lf 1044951121154342920)) (node (lf 1220755) (lf 12953575607) (lf 16443662515) (lf 1071971069651173384)) (node (lf 15637733541) (lf 114912724033677) (lf 3244301) (lf 1153018272636338212)) (node (lf 34637904994319) (lf 7315726437) (lf 3219847) (lf 34637904994319))) (node (node (lf 13355835527) (lf 16711622809) (lf 1957999) (lf 14161674400)) (node (lf 12684894357) (lf 106115288670369) (lf 9298276040563618513108) (lf 936853185493450764)) (node (lf 15637880969) (lf 114912858317001) (lf 3227943) (lf 1153022671085568042)) (node (lf 16174686381) (lf 15906676901) (lf 16644243502) (lf 16174686381)))) (node (node (node (lf 548871) (lf 12013838485) (lf 132506789404873) (lf 16644407342)) (node (lf 1155085) (lf 173727132655674) (lf 141303419363565) (lf 116012436914236)) (node (lf 319523) (lf 8412670172895966150788) (lf 1135045111048913082) (lf 140751448162318)) (node (lf 103915728511147) (lf 2023623) (lf 3547567) (lf 1153052358436831282))) (node (node (lf 872488965) (lf 1499191) (lf 15906726091) (lf 116562057609262)) (node (lf 3288440841) (lf 2072765) (lf 141303419314353) (lf 936845488643506184)) (node (lf 15369347237) (lf 1044949476249731208) (lf 141303889133760) (lf 855787294031331388)) (node (lf 6936768500368374268044) (lf 1925349) (lf 3309933) (lf 9003056050843736145988))) (node (node (lf 13221601413) (lf 9076653869361651925142) (lf 139104396091621) (lf 950352989259120652)) (node (lf 1220741) (lf 35738356260921) (lf 204517015437412) (lf 936826797213990924)) (node (lf 12416508041) (lf 1062963875027697804) (lf 3522833) (lf 1153029267752779812)) (node (lf 25841409253391) (lf 7852630117) (lf 107215270019136) (lf 25841409253391))) (node (node (lf 1122313) (lf 33539064487979) (lf 110620845065368920025317422) (lf 950356289807319082)) (node (lf 12617777300) (lf 9445602264933595545776) (lf 16577880247) (lf 140751448145932)) (node (lf 1044936279761125512) (lf 114912791199944) (lf 3244331) (lf 140751448391722)) (node (lf 11289668611578869858322) (lf 7449944167) (lf 116561118691392) (lf 11289668611578869858322)))) (node (node (node (lf 1106053) (lf 12685090965) (lf 16175145189) (lf 864793394579767354)) (node (lf 11610988677) (lf 139101174472891) (lf 132507192074449) (lf 140753059340392)) (node (lf 1368227) (lf 15503777927) (lf 141304224719085) (lf 1153052356423565332)) (node (lf 95119232770189) (lf 1728715) (lf 3342661) (lf 1153025970828460092))) (node (node (lf 1409392645) (lf 34638307680295) (lf 16040943787) (lf 16913170632)) (node (lf 3422724115) (lf 4362592315) (lf 8892402629997261095088) (lf 936849886690082824)) (node (lf 10847144907794593103878) (lf 15772278987) (lf 3219847) (lf 114362363936836)) (node (lf 8707709976289488437388) (lf 1990887) (lf 3342703) (lf 140753461969006))) (node (node (lf 1105927) (lf 171528109367350) (lf 139104127590573) (lf 140751649472524)) (node (lf 1237139) (lf 106115691421873) (lf 139104933028069) (lf 936839991353720844)) (node (lf 11879620745) (lf 131405666967755) (lf 3178789) (lf 1153052357497307172)) (node (lf 34637770711055) (lf 7852564517) (lf 16644735171) (lf 34637770711055))) (node (node (lf 900803497552822404) (lf 103916399648939) (lf 1080995317913796814) (lf 950363986388828202)) (node (lf 12819112087) (lf 1630403) (lf 141303956299961) (lf 140748226936846)) (node (lf 10994520702000933650442) (lf 1745107) (lf 3244337) (lf 936852088397725744)) (node (lf 12550856883) (lf 15638257831) (lf 16644669592) (lf 12550856883)))) (node (node (node (lf 1335431) (lf 16443187349) (lf 16175145161) (lf 116561118855232)) (node (lf 1171471) (lf 12685107373) (lf 132507191877809) (lf 1152999579059339272)) (node (lf 160531180961796) (lf 114912455614601) (lf 1153060609204256956) (lf 846770199171924010)) (node (lf 97318390243469) (lf 843877) (lf 3178857) (lf 1153051259596275772))) (node (node (lf 4630683653) (lf 135802505339063) (lf 1941613) (lf 1080980472626806862)) (node (lf 945853788350218387) (lf 4228341807) (lf 1990771) (lf 1153025967338799112)) (node (lf 1035927981061849222) (lf 130306155323595) (lf 3350935) (lf 134154378543220)) (node (lf 61026184060971) (lf 1925283) (lf 3277173) (lf 61026184060971))) (node (node (lf 9597689991) (lf 1515703) (lf 8855504637150434525356) (lf 1071972719321268238)) (node (lf 720660063086346376) (lf 141300197744817) (lf 16712114389) (lf 1153018271025725452)) (node (lf 15637717129) (lf 936862535504150670) (lf 3309861) (lf 140751448358950)) (node (lf 7583703087) (lf 15638241477) (lf 14228488344) (lf 7583703087))) (node (node (lf 2885804043) (lf 138001528610987) (lf 1974385) (lf 1062965521945559082)) (node (lf 12751995030) (lf 117111747322053) (lf 1121531563521933496) (lf 936845489046159374)) (node (lf 102815948431499) (lf 134704470204565) (lf 3277107) (lf 140751448440880)) (node (lf 8929061901273685835922) (lf 15503777959) (lf 16913170584) (lf 8929061901273685835922))))) (node (node (node (node (lf 90117) (lf 12685041829) (lf 197919140266084) (lf 13691617326)) (node (lf 13624270987) (lf 1126003273486450858) (lf 1657386792662171696) (lf 140751649767472)) (node (lf 12953329817) (lf 7822338331541218279556) (lf 16980598971) (lf 936853185627668494)) (node (lf 8633913990596238000266) (lf 1728711) (lf 3244349) (lf 1153025970157371442))) (node (node (lf 1597587) (lf 1098981675520901284) (lf 7449960491) (lf 16913170604)) (node (lf 1006739465) (lf 139101174472877) (lf 141303419347121) (lf 1153011673687425032)) (node (lf 1417381) (lf 1044949476249747652) (lf 1157563659344281792) (lf 846774597218435122)) (node (lf 103915460010125) (lf 942147) (lf 3178861) (lf 1153049060707205182))) (node (node (lf 13221568645) (lf 135801968418983) (lf 132507057873069) (lf 1062965519663857672)) (node (lf 14295408787) (lf 12819325111) (lf 16846348531) (lf 1098992667415445512)) (node (lf 12416589991) (lf 130306155323533) (lf 3293453) (lf 1153019372147982372)) (node (lf 61027123601455) (lf 7852597349) (lf 14228414616) (lf 61027123601455))) (node (node (lf 11208417415) (lf 1531963) (lf 7584211023) (lf 950352990869733412)) (node (lf 12684894349) (lf 141300197695665) (lf 16712130803) (lf 1153025967607234572)) (node (lf 828759099600830600) (lf 132505178595533) (lf 3326247) (lf 1153024870108856362)) (node (lf 132504104607917) (lf 16443547845) (lf 864791194214334518) (lf 132504104607917)))) (node (node (node (lf 155659) (lf 16443138213) (lf 16712016103) (lf 864791195556511798)) (node (lf 147335430619140) (lf 21206900794) (lf 132507192107217) (lf 140751649865788)) (node (lf 352291) (lf 13893181639) (lf 141304224768245) (lf 1153024868632461332)) (node (lf 97318390292621) (lf 1630359) (lf 3195205) (lf 1153024871048380472))) (node (node (lf 1409359877) (lf 34638441930803) (lf 15906726059) (lf 131955623329838)) (node (lf 149536802717708) (lf 16980091053) (lf 132506789224625) (lf 1153018270757289992)) (node (lf 1368103) (lf 13893214411) (lf 1157563659344281792) (lf 114361827065916)) (node (lf 8707709976289488486564) (lf 1990885) (lf 3342701) (lf 1153052359644790852))) (node (node (lf 11074183301) (lf 9076626847213796245654) (lf 132507057823917) (lf 1044951121422778380)) (node (lf 1745045) (lf 35738356260913) (lf 204517015437412) (lf 1152999579327774732)) (node (lf 15637880999) (lf 1062962225558880396) (lf 3178773) (lf 140751448342564)) (node (lf 61026049810471) (lf 7315693637) (lf 13691617315) (lf 61026049810471))) (node (node (lf 145136138895364) (lf 34638576115755) (lf 132507192090831) (lf 950357389318963242)) (node (lf 12617777292) (lf 9445602263833815416992) (lf 16577781943) (lf 1153049057351761932)) (node (lf 1044936280432230536) (lf 131955422773452) (lf 3326251) (lf 1153055656434892842)) (node (lf 11289920815357227327522) (lf 7047274535) (lf 138551351246912) (lf 11289920815357227327522)))) (node (node (node (lf 1138821) (lf 16443220153) (lf 16712016101) (lf 1080966176693944378)) (node (lf 13758472325) (lf 12685107373) (lf 132507192074417) (lf 936825697433911304)) (node (lf 1400995) (lf 114912455614661) (lf 1153060609606975676) (lf 114360216453156)) (node (lf 130303739125925) (lf 2056403) (lf 3318163) (lf 1153029269363392572))) (node (node (lf 2483134469) (lf 105015777091763) (lf 16846250155) (lf 16913465544)) (node (lf 10134659219) (lf 35738356211759) (lf 9445818464107209818288) (lf 936852085713371144)) (node (lf 10847144912192639614982) (lf 13893197963) (lf 3252619) (lf 127557308776552)) (node (lf 26941189349415) (lf 1892515) (lf 3539313) (lf 1153051262549065832))) (node (node (lf 1006706695) (lf 171528109367350) (lf 139104127393965) (lf 950352989393338382)) (node (lf 1237127) (lf 106115691389105) (lf 139104933028053) (lf 1153012773467504652)) (node (lf 15637815461) (lf 114912858300559) (lf 3195173) (lf 1153018272770555942)) (node (lf 61027123585063) (lf 6778560549) (lf 11543969838) (lf 61027123585063))) (node (node (lf 1138699) (lf 138001394393267) (lf 131957436268750) (lf 950367284923760682)) (node (lf 12819112079) (lf 1663171) (lf 141303956283625) (lf 1153011674090078222)) (node (lf 10994736881380318601250) (lf 1728707) (lf 3162419) (lf 1153024870511509552)) (node (lf 12550824083) (lf 16577847527) (lf 16913105048) (lf 12550824083)))) (node (node (node (lf 1597575) (lf 12684927125) (lf 16712016073) (lf 1080969475228827712)) (node (lf 9961593105863866925062) (lf 16980091067) (lf 141303419347177) (lf 936830095480487944)) (node (lf 160535408844834) (lf 128107132035269) (lf 141304224751857) (lf 855777398426681386)) (node (lf 130304007577765) (lf 876645) (lf 3211625) (lf 1153052359107919932))) (node (node (lf 4630814725) (lf 105015642841255) (lf 1639371844329750628) (lf 950352988990685192)) (node (lf 1220629) (lf 4228309039) (lf 7852679219) (lf 936856483759947784)) (node (lf 11879637157) (lf 130305886871749) (lf 3178761) (lf 17181573280)) (node (lf 34637904994343) (lf 1990819) (lf 3309941) (lf 34637904994343))) (node (node (lf 10134560903) (lf 16711622839) (lf 9298240007368015970476) (lf 140751649488910)) (node (lf 828750302635278484) (lf 141300197744801) (lf 139104664461525) (lf 1153019370537369612)) (node (lf 12416589961) (lf 1071971074416656526) (lf 3326245) (lf 1153049059096592422)) (node (lf 7583834161) (lf 15638241445) (lf 16644407448) (lf 7583834161))) (node (node (lf 9597722763) (lf 138001260109995) (lf 62129856946281) (lf 1071972721200316458)) (node (lf 12751995022) (lf 125907840344261) (lf 1153058410315186360) (lf 1153018271159943182)) (node (lf 129205167038635) (lf 134154714497220) (lf 3178809) (lf 1153049059767681072)) (node (lf 12685090995) (lf 9076870068535266164902) (lf 138554572472432) (lf 12685090995))))) (node (node (node (node (lf 90119) (lf 12685041813) (lf 197919610052710) (lf 14228488238)) (node (lf 13624500363) (lf 1548349) (lf 1657386792662138928) (lf 116012436832306)) (node (lf 12953329817) (lf 8412634141899923931268) (lf 16846315707) (lf 1153025967741452302)) (node (lf 1053944578863022218) (lf 2023635) (lf 3277117) (lf 1153029268692303922))) (node (node (lf 7158066364012550996100) (lf 1098981675118133396) (lf 16040960235) (lf 864793387331960878)) (node (lf 3288457229) (lf 1548461) (lf 132507057660081) (lf 936839991085285384)) (node (lf 1351813) (lf 1044945627757707400) (lf 141304157634752) (lf 855781796473192498)) (node (lf 130304812884133) (lf 106994141370981130044981282) (lf 3195245) (lf 1153052359242137662))) (node (node (lf 10000375941) (lf 135802505322663) (lf 139104127639725) (lf 1071972718918615048)) (node (lf 1253525) (lf 105565935583414) (lf 16577880243) (lf 140751448113160)) (node (lf 11879637129) (lf 130305886822541) (lf 3326221) (lf 1153024869706203172)) (node (lf 61026184060943) (lf 7047258181) (lf 14228676760) (lf 61026184060943))) (node (node (lf 13356032135) (lf 34638710399027) (lf 7584210991) (lf 140751649669156)) (node (lf 12684796045) (lf 141300197630113) (lf 16712130791) (lf 8781532961585907662860)) (node (lf 1044936280432230564) (lf 132505178595529) (lf 3162411) (lf 1153025969620500522)) (node (lf 16174817457) (lf 15369543845) (lf 116560716038202) (lf 16174817457)))) (node (node (node (lf 548875) (lf 16443138197) (lf 15638257865) (lf 112162401255478)) (node (lf 11610988683) (lf 21206925373) (lf 132507192107185) (lf 116012436930622)) (node (lf 417827) (lf 15503794375) (lf 141304224768237) (lf 1153049057888632852)) (node (lf 130304007577771) (lf 2023575) (lf 3227973) (lf 1153025970560024632))) (node (node (lf 2483101701) (lf 31339772796967) (lf 16846282987) (lf 7084387493895012302902)) (node (lf 149536802717704) (lf 1564735) (lf 141303419117745) (lf 936846588155150344)) (node (lf 10846928735012479320070) (lf 15772262603) (lf 3187075) (lf 140750106132540)) (node (lf 8707709976289488486540) (lf 1876131) (lf 3162479) (lf 140753059315816))) (node (node (lf 13221666949) (lf 9076653869361651826838) (lf 139104396091565) (lf 1062965519932293132)) (node (lf 14295408773) (lf 35738356228145) (lf 24965455972) (lf 114359947853836)) (node (lf 15637733513) (lf 1062963875027648652) (lf 3277077) (lf 1153049058962374692)) (node (lf 61027123585067) (lf 7315693605) (lf 13691617443) (lf 61027123585067))) (node (node (lf 13490004103) (lf 105016045559987) (lf 1080995317913796814) (lf 950360687853895722)) (node (lf 12617678988) (lf 565315) (lf 1117028513516142774) (lf 1153052355886694412)) (node (lf 1044936280432214152) (lf 131955422773448) (lf 3178801) (lf 1153019372953288752)) (node (lf 11289920813158002606098) (lf 7449927719) (lf 14228717720) (lf 11289920813158002606098)))) (node (node (node (lf 1138823) (lf 12416491669) (lf 136905372803273) (lf 109964049088576)) (node (lf 13758734477) (lf 1548475) (lf 141303419363537) (lf 1152998479547695112)) (node (lf 1466531) (lf 110514274869385) (lf 1153060609606910140) (lf 114360350670886)) (node (lf 130303739125901) (lf 2056395) (lf 3162467) (lf 140751448539196))) (node (node (lf 4630618117) (lf 101717107957927) (lf 15772246187) (lf 16644735180)) (node (lf 12013707411) (lf 4362592303) (lf 9445818464106941382832) (lf 1153024867827154952)) (node (lf 88859811120685952352403462) (lf 8634004080183119200394) (lf 3285391) (lf 129756332032108)) (node (lf 34637904994347) (lf 1990891) (lf 3178869) (lf 1153052362060709992))) (node (node (lf 2617319431) (lf 20938432566) (lf 9298240007368016167116) (lf 1044951121556996110)) (node (lf 1499287) (lf 141300197744825) (lf 16980582645) (lf 936842190377009164)) (node (lf 12416491657) (lf 131405666967695) (lf 3227941) (lf 1153019372282200102)) (node (lf 61026049777679) (lf 15906709733) (lf 100067102097462) (lf 61026049777679))) (node (node (lf 1006739467) (lf 105015911276715) (lf 131957436235982) (lf 116012436766762)) (node (lf 12819030159) (lf 1459221259480481796) (lf 141303956185273) (lf 936839991487938574)) (node (lf 10994736874783047434250) (lf 1990867) (lf 3195187) (lf 1153025970023153712)) (node (lf 16308986035) (lf 16040911015) (lf 131955623657584) (lf 16308986035)))) (node (node (node (lf 1204363) (lf 16443220133) (lf 1925227) (lf 113263389278286)) (node (lf 13892706443) (lf 12953559213) (lf 132507057856721) (lf 114359947821064)) (node (lf 1315106069256880132) (lf 114912455598217) (lf 141304224751809) (lf 114360619106346)) (node (lf 103915728511117) (lf 876647) (lf 3228009) (lf 1153055657642852412))) (node (node (lf 9463472261) (lf 105015642841239) (lf 1639371844329750628) (lf 950363984107126792)) (node (lf 151734014066692) (lf 106115691405495) (lf 16577896691) (lf 1044949471886901256)) (node (lf 12416508069) (lf 130305886871693) (lf 3293449) (lf 1153012775078117412)) (node (lf 26941189316623) (lf 8929278100447367282850) (lf 3252619) (lf 26941189316623))) (node (node (lf 11208302727) (lf 1581241) (lf 9298226494919463764140) (lf 950352989795991572)) (node (lf 828746454143238280) (lf 106115557105825) (lf 16980549861) (lf 936852085981806604)) (node (lf 15637881009) (lf 1071971074416623758) (lf 3162407) (lf 1153052357631524902)) (node (lf 1369155863667154990) (lf 16443613413) (lf 16912842904) (lf 1369155863667154990))) (node (node (lf 11476770955) (lf 855787295844221098) (lf 62129856946225) (lf 1098994318964588586)) (node (lf 12751913102) (lf 125908377215173) (lf 1153058410180968632) (lf 1153019370671587342)) (node (lf 837764100167843978) (lf 117112082825364) (lf 3211577) (lf 1153051258790969392)) (node (lf 12416606373) (lf 1908841) (lf 100067101294638) (lf 12416606373))))) (node (node (node (node (lf 155655) (lf 16443220147) (lf 197919610052708) (lf 131952938975278)) (node (lf 909820592747806859) (lf 173727132655674) (lf 132507192107241) (lf 140751649783858)) (node (lf 303139) (lf 8412670170696942895236) (lf 16846250171) (lf 1071971070053826574)) (node (lf 97318390292645) (lf 1728663) (lf 3350935) (lf 140751448457266))) (node (node (lf 1089541) (lf 1098981675520786580) (lf 16846266603) (lf 927847081589604398)) (node (lf 3288457225) (lf 16980091053) (lf 141303419314385) (lf 936842190108573704)) (node (lf 1876133) (lf 1044949476249747592) (lf 141304157569216) (lf 114361155977266)) (node (lf 130303739076749) (lf 1892581) (lf 3244397) (lf 1153055657777070142))) (node (node (lf 11074117765) (lf 9076653869361651925158) (lf 130307900154029) (lf 140751649439752)) (node (lf 14295441557) (lf 1581121) (lf 16846315699) (lf 1153052355618258952)) (node (lf 15637815463) (lf 936861435992506508) (lf 3162383) (lf 1153025969217847332)) (node (lf 34637770743847) (lf 7047258149) (lf 16913031320) (lf 34637770743847))) (node (node (lf 7305658333200028598407) (lf 34638710399019) (lf 7449731119) (lf 950352991003951142)) (node (lf 103364831641740) (lf 7121298999747529801888) (lf 16712130743) (lf 1071971069919608844)) (node (lf 1044931881714614408) (lf 132505178579145) (lf 3195179) (lf 1153029268155433002)) (node (lf 131954281685164) (lf 1892455) (lf 136351925338170) (lf 131954281685164)))) (node (node (node (lf 77978150488493595035746308) (lf 12685090981) (lf 132506789388489) (lf 136351657066550)) (node (lf 13758472331) (lf 12953559227) (lf 141303419363561) (lf 140751649882174)) (node (lf 1351843) (lf 15503843527) (lf 139105067245805) (lf 1153051256911921172)) (node (lf 103915460059301) (lf 135254024700054) (lf 3293509) (lf 140751448506424))) (node (node (lf 4630585349) (lf 34638441930791) (lf 16040943819) (lf 1135012671427969078)) (node (lf 1204243) (lf 35738356244527) (lf 9445818464107210014896) (lf 1153019370268934152)) (node (lf 10847144912193109418018) (lf 13758980235) (lf 3195139) (lf 114361961283646)) (node (lf 8707709974640019669132) (lf 1925351) (lf 3285391) (lf 140753327751276))) (node (node (lf 13221798021) (lf 1515577) (lf 132507057627309) (lf 1071972719187050508)) (node (lf 1253527) (lf 35738222010417) (lf 139104933028083) (lf 1153011673955860492)) (node (lf 12416589989) (lf 1695823) (lf 3293461) (lf 1153051257985663012)) (node (lf 61026049810447) (lf 7852564549) (lf 131952938975299) (lf 61026049810447))) (node (node (lf 13490135177) (lf 105016045559979) (lf 131957436268774) (lf 950362886877184042)) (node (lf 10805764239) (lf 1614019) (lf 141303956300021) (lf 114359947870222)) (node (lf 58827831894059) (lf 131955422757064) (lf 3211569) (lf 7010609521500759752752)) (node (lf 11289920815357025861650) (lf 16040927463) (lf 14228750488) (lf 11289920815357025861650)))) (node (node (node (lf 1204359) (lf 16443187365) (lf 16712081641) (lf 112163072344128)) (node (lf 918828891447050372) (lf 16980091067) (lf 141303419363505) (lf 936826796945555464)) (node (lf 1351717) (lf 128107132035271) (lf 1139548161054703804) (lf 801734202898137130)) (node (lf 103915728511141) (lf 16778936522) (lf 3260771) (lf 1153049060572987452))) (node (node (lf 2483200005) (lf 135802102669491) (lf 9224444023324234301610) (lf 16913465548)) (node (lf 12013723795) (lf 34638576148527) (lf 9445818463007429755056) (lf 936853185225015304)) (node (lf 15503646887) (lf 114912724082885) (lf 3318163) (lf 130855843659886)) (node (lf 26941189349391) (lf 1925315) (lf 3195253) (lf 1153052362329145452))) (node (node (lf 2617368583) (lf 20938489913) (lf 9298240007368016167084) (lf 1062965520066510862)) (node (lf 101715631349897) (lf 106115691323553) (lf 16712114405) (lf 936845488911941644)) (node (lf 15637880997) (lf 131405532717199) (lf 3260709) (lf 1153024869840420902)) (node (lf 1450033) (lf 16443580645) (lf 105564660236352) (lf 1450033))) (node (node (lf 2885787659) (lf 138001528610995) (lf 131407344877774) (lf 1044951123436044330)) (node (lf 10738647182) (lf 1459221259480481796) (lf 9445854497302812360888) (lf 936842190511226894)) (node (lf 10994736881380117200906) (lf 1728659) (lf 3227955) (lf 1153029268558086192)) (node (lf 16308920467) (lf 16577781927) (lf 16644735128) (lf 16308920467)))) (node (node (node (lf 1335435) (lf 16443023509) (lf 7449976939) (lf 131955086950512)) (node (lf 13892706439) (lf 1581245) (lf 132507057856689) (lf 140748226887688)) (node (lf 1315106069256880132) (lf 128106595131529) (lf 141303956250817) (lf 114361021759536)) (node (lf 130304812916909) (lf 942183) (lf 3309929) (lf 1153029269497610302))) (node (node (lf 10000343173) (lf 135802505322675) (lf 200118431989860) (lf 116012436488200)) (node (lf 18522218500) (lf 12953575611) (lf 16846332147) (lf 1062963870396416008)) (node (lf 11208532105) (lf 130306155323589) (lf 3178765) (lf 1153014974101405732)) (node (lf 61026184060967) (lf 1876069) (lf 3187075) (lf 61026184060967))) (node (node (lf 11208351879) (lf 2039993) (lf 9298240007367613317292) (lf 116009886548010)) (node (lf 10805747853) (lf 141300197728433) (lf 16980549845) (lf 1153024868095590412)) (node (lf 15637815433) (lf 1071970524325265550) (lf 3211559) (lf 1153019372550635562)) (node (lf 12953460909) (lf 15906676933) (lf 100065759117358) (lf 12953460909))) (node (node (lf 13624254603) (lf 1126004373065261234) (lf 62129856913457) (lf 140751649718314)) (node (lf 1319065) (lf 117111478853765) (lf 16980599027) (lf 936852086116024334)) (node (lf 1053944578930204834) (lf 134154714497172) (lf 3277113) (lf 1153052358302613552)) (node (lf 12416606357) (lf 1621357445551800420) (lf 102266124582958) (lf 12416606357))))))
set_option maxRecDepth 524288 in
private def p16621 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x14b42ae82470d4a04240dd822f025e04b41f680570fcd091e14888330246003c354810f0746091c30343a382821af4091800f0d52043c24081d10d7d0a5e02f8181075e04e2148c00f0d5220c40c1852d0aba209c00486b1001e1aa421584310d8212c40e181410d4a042411783ed025d060e091800f0d52043c2b68833030611e40ee824783860e8a0c1c8330b02049c0918009001e1aa408782910c36172414b86bf0f7a120421886bd03060fbc1de81f502820ab435886a5045e091c3054297824e048c087842b0306115c1318297105520ce00786a9106301f4040882e852316042b6800f0d520a4441384310d821ef40e181dc904f048c413482f8d2e20b605286928523049c091810f0856060c22b8263052220ae14486b2902f12dc16d869c902b0b6c36245cf8d8a13a61f7848f08dd091e27482468b2f042411681ea8013165c21880088b2f04f4352810902ae1af400786a90d8211fc091821703fa1b0c35683c30976002421586bf0962173c40a40098012048c131810f02fd002640b8009031d15e62de85828a6b03cc34e418f827a1a940848217042a1b0c34d84bb016207ba004c13d0d4a003c354810f001206f40df86970d82020421881230301002600482170d85002609e86a50aea14c42af810902ae1af41f5813100ae1a5c04080090af214d42cb85730a5a160408783c309760e9420e8181031e20a614586b2904f043c0c0482587d211fc1ff482388660e5a410c0e30d39207e1778309868a0c2217bc2ed079e0bda40ec21d0d850cee19d8396903714b42b981ec903316fc2b9481783fa1ab216ac2d5058916ee1ca83488a6f132c05e85370b75205620f83e908760e942d185bf0b29204e16286b690231a4c359800f0d5200c413386b7014a203e34e80f30d2d20361778308901716bc2dc48098b8215ba403c6c10d2e020423a45ab859e0a1a29cc5390b5520162df855c9007122436245618a661582400c42102e51ffe23c846e8ffb11543fdc4270fe710a41cb47d1884a11ba2e6c6a70d521f640da823b0d6d16de2db81730d2610840d386be8b6f01dc0b8452f884a1afa264c55f0b82159a007c13b001d10b6133826b0a9e1ab21dbc57303cb14b42c0828683a310ac0c0400f8b6e1b0c00787fc832f02c40f4404f838e0744353400f801e1adc2db86c3009e09943fd404f832e003c0f286a70b6e1b0c1db86a5029e1ac400786b7045e16dc361810909921a6c040869702a6082c02b86bd0d5a10b4058804e876f043c142817d0fa2082c13f41d183a607443f343a3830210c436041e5829e1ac400786b70d4a08bc2db86c30212132434d81c704ce054c10586bd0d5a0fac058812f009f1fa40f4403180ee0a1c0b887f10b01003e2db86c30fe6087435986bf001e1a9c21086a50212132434d814f0d62054c10586bd0d5a0fac058822d04d207a42ba85770a6214cc2af8569025e17340bb400f8b6e1b0c3f986a50212132434d8197029e1ac4087804f02a6082c35e86ad016208b40f28073010201f434b869300ae00c4216855f0a6214bc2ba800f074607b20f2c69b0d5a02c41f581090c7e06040be83b70862098c36081e90aea14c42af812f085a07540288697004a03d405c404f821e004c023804f03020d3421881e50d811ff610e86b28fe71b140cb87f28ff7082c35645b78d4a16dc0a986bc8ff31fc429f47f385b21fca2dbc3eb078616dc20147f785de013c1f283048b6f0f0c2db859a8feb09d423a47f38946079a2dbc5310b6e13322a7c2030d6514de29b854e8fe316fc2b244c982a6082410f86bd0d5a1b0c1e184c88fd3157c2e08574899312ec086814f0d6204ec0a986a50d7a08b426485b50a5a15742b9842d0793001c0f6419783361afc0cb86b303321a4c0c386a700ee10843f8869b0fd21ab410586c307921a6c0188077084210fc04585a90a87164c2a147e9806201dc08587e88fe310840858209043e1ab43618269079212ec0bb85650a5a16d426447e984d205dc3f485648fd700d4176808b05ee15042c6c5bd0b191fa629687ea8c3f03cc073460d80ee022a2e6c1cb0d82173424b86c48b9b071c35b80770d2606642e5c1e705ae1a720f2c6030b9a072c0ea86a70d2e0794040817c83cb10c4360842b0d7e107430181e50d4a1fa40e986a90d6e09d435685cb058618322e5c5cb045a1ac40a7815d0d421af41e6847b087a046c30ec5a70c2f16f42aa41e5886210d4301861d0d8210ac35f83af0b9a017c09c82c30d6e070c35481470d7a11ec30f81e5056a185a30ec6c106b6119c30e47ef879a1fb601b81208fd714fc04547e98d4a17340eb86030fb206f40df87e78d2e1b04040845f8862060222dc45b0752117a3f2c10b00ae0724098478f8f1e1e5416487a08fc701541f581308fc30bb401d82f68fbf02141cb47dd810210ac0c247db84d217fa3ecc6a50d5206cc35347d7886211c23eac27503f20ed40c247d3876a05fa3e8c43303011f3e203846c8f9b0a0c217c5070a0a0ef2216c3eb0265101e217842d072d0cc61988397085a0d7a202c407073210123e5c33306bd1f26087811102d11f1e281851688eb10c40c2447388ea0ebc23947c5884210ea3e1c3e9084611a23e0c0d101f91efe222845107791ef636086bf08fa1aa203fc07f072d1eee08581cd04ce05ca3dcc1070239) (q (ReplayFast.packedGroup 6 0xfd40c286c103721a9a0c1c6a9022a1a940c181bd0fb206fc0dd86970d821adc04087f48307060c2df855106110de60fd86b281cb00dc019869b01ca1a4a184c0090d420a4410086c285ab0f7400486a1004e00ec01b80330d761a6c34982ef06f20c22148c10707a2046a0c1c6a50d52045400486a1020e060c0ff81fb04021a6c35986c305220e04353826f04ce1adc16a86c4870300243508107006e04642aa85bd0b4e0f441d0843108560e021d0c6a907421a4c0528697010206121d0c07d03090e0635f86c10f7a0af620f843a8523002435081070d521a6c01b81190aaa16f42c186a504c609bc0f786a6830715942ae811500121a840838229030608cc09683e707320e741f686b70002001402b86c10d2e04740ba85530d4e170421880810ade061413886b305961ffc0ee426f8aca15740b98171073a001409841ef84c609d435b82cb050d07962aa85bd0b060a1a0d2c10702e1063e0c286a6830700243508107045208d409786a482df002401886a082af154400486a1027b00cc018c1070231003e019800b820e0f1c09040098246060c1ce800b027a1ac400486a7001e1aa40c7816f036a00c435b82290b9a1ab414886b3059e055a0c7c00b00121a9c0c184230d820fd421086bf083a1ffc40186068307002c0a086bd027a1ac400786a904de0fa436081830d660b3c0d281e504161adc0f7823b04c600c40c7418384de0e7c00581410d7a0024353810b0406086c356869b01620af40188229030607b42b9852d0b32101215ec00b027a050410e821b0c1213e41c680dd0ba509be13786b304061ab415e803104520a4600486a70216086c10e869b0d8602c425d881b05210af613786b304061ab400581410d7a0024353810b043a1b0c25d83c3052214b42b28595001b05d400683a48523002c0a086bd07861664201426f8016050435e813d0d62003c35482cf034a082c36183c303ca1adc11d8031031e098c0f786c108fe07741ff857103ef16f42ce41ef801608ec018813d0282043c1fa86010c1204e400b81f9076a13143ff84f70a3e181a018c00b00121a9c00786a9021e00c20f2c0090d4e003c35481b5085a063a0d2c00f0d52002c09e86b1059e0a1400486a70d5a09a40c781b502ae1ada0c7c00f0d52002c09e81e50d61055e093800b02820024353800f0d52043c0dc81b70d821a5c1fa805f0272055c30881830c26200c40b418380160024353800f0d5206e436083f502821af4240852f0ffd055e15e85c90f9900c60dc81b70d821a5c1fa802380be04e2005c02303fa1ab4091800b0ad214cc2bb80230012003c3ec818304c6063a005c6a50046055c35e83eb0012003c3ec86a7034a002c13181828017042c0b981710742001400581310fd207ba011c009001e1f6435286a702161ac401180310d5a08b4097855f0a62159c2ba81f70d6609a42cb83a102e507de00486a70216086c34d80b103da12ec40e41a580121a9c08585b7034a09a403b86b303461a4a018c0090d4e042c352800f0fb2008c35880310d6e08bc097855d0a5a160435482cd040610b44154031801e1ac435481f70046002400787d90d4a1a9c10186b300621afc21083c9052d00c6007816b00620fbc212848708dd00c60918023001e1ac401880090fb21a94353810b0d5218fc36084230522080c14b852d0ada077413787bd024a08241058811012e18641a28380852f042c2ae8565026200140ba4291801e1aa40fbc2cf0a9d008e091839f001e00243ec86a50d4e042c01181f70d66080c10d86ad0d360a440588005052d07de011800f073a1ac400487d90d4e042c35482cf03ee05cc21686b70c020b042fe41f7801e1aa435882cf00461594296857b04a5008e087800f02d60f6c35283ed0d820f9c358863f045a1ab41d1802303ee101c1de43c98a5a160414643a38012003c3ec86b102d60e7435283ed0d82043c11686ad04061acc1d18263045207e41da85ce8747003c35481e5859e0024353810b02e607942b242918012003c3ec86a50d4e042c1ce839f07d605d435e85670ad2055c29885330d62157c2bb822d079204b20d2c0090d4e042c2db817504d2108435981a50d7d091e2b485610fc900c609180730012003c3ec86a50d4e042c354824704c605c42b285690a5a14cc2c0857700620e7c1f586bd02ae1ac42cb86ad040616ac359403180e60024353810b001e1f64123826302e2159c298855f0d4a04bc3f2869700f600c4359820f04061ab411686b080631a4c00486a70216003c354803105960712123c00f00121f640c186b10d4a1a9c08582470d2e015c14886b304360874101869b0d861ab405884bb045a0a5e0f687e902590a460c186b100121a9c2ff842d0d6e003c35482cf0c0209be40a869c848f002435385ff085a071629a86b683070024353820f03fa1acc3ed86ac80130024358800f0d52060c16686b7059e1acc1378123021e20c40be4183801e1aa441881830d6e091c35281410246003c354810f074605f40c0842b08621b04258861b0c0e0af40e282970d2d091e0c186b702460024358810f048e08b4356827502fa060c35b80090d62091c11686ad04ea08a4091810f003a1f4c0fc4247801e1aa441881830d6e048c00786a9021e05f40c084310d8206fc30082bd0bf9060e09180090d62003c354810f0306) (ReplayFast.packedGroup 6 0x1ac411d86b706121acc164826703e218920abc11505aa1a9404d805f02421a9c00686b102ae1acc14885550b7a160c144819f852215442df856507ea1b041d281c482af0484353819d0d2601dc00486a10066067c35f8421079a041c08e85510aa616fc2e085650afa05dc0ab86b7056e0abc00682530d61055e09086a7033e1afc21080090d42041c0ce869300ee15940bb826305aa1a9411d813585a20b1204dc2d50d4a04d409086a70d2e026c0e786c107ea0784237409b82421a9c03c82d50d4a04d408a80090d42041c0d286b302ae08ec14885510b7e15942a381750842108c35f86c1091a0fd42388139069e014404d429180121a84083829082af002435081070d6e099c0b885690aca16f42df855502ae046c34983cd03421afa0d2c1210d4e00243508107033e067435f8693079a108401981a502e90b5609086a7001a1ac400486a105aa14d434b833b80ae0724083833b02620e641ce811b03060de219dc1070aba157c2df85c10aa2159c08d839b06f10b5600486a1020e1adc0e3822f06121acc01385bf0aa20a4608d829102320f3436182d50d7d0c2600486a1020e067c0ce86bf06121a4a0b7c5af0b0904d609086a7001a1ac400486a1020e10740b786930342067435f86b3079a0cec352811b0aa216fc2ae8565026a1adc407837980f207240ba429783960fb414b4135845e04d219dc0090d4205bc34981a10d7e0f3409086a7020e046c0ce86b3083a002435081070aa216fc2b2833b02ee098c13b433b8aaa16f42c1800d0d62067435983af022a01e434b805f051304e411d86b70592099c1444277883a0024350810702ee099c19d86b682df107409086a700121a84083803300ee09dc35f819f084a1acc360816f0aa216fc2b2817702ea0e9413181cb0d6e1a9419dc23b079109de0048089024210e415281ae8313106c27c4121831206340c586b30d7e1a4c13b818b0d2600243508107031a1afc1e68033024215542de8541067601cc045433b83161a4c0c686bf022a061420e80090d42041c1e68033024215542de85a7087d0b4e08a823b03f21f541d8801502710a1e08381d3025d09de00486a1020e0f34019800d0d6204842aa85bd0b06098c13a86b705920a1a057c0810301009e2ae8565026900361bc80090d420034349803304021b0c1e880af04c6041c224400d80121a8410086c307a202bc131800d020e009c0ce86b30892002428f86a0804f0024350851f00121a8410086c307a202bc1318107024215542de8583004e1a9c1388828804f15542de85a70aa216fc2b280270d7e002435082010d860f440578263001a041c40084050d6e0b4c0f3827388f21f120c1c7f10aa1009e01380af04c6003408a80090d42041c213827304f6140c13b86b30d4e1adc0ff82010d361b0c01b83d1024215442ac85bf0b2615942c783a50d8212340c181a10d260efc20281708307002435086c307a2115c1ef87e10d75009e006811500121a8431f8027067612c435d869307a600ec1df8182885b164c2c7418380121a84083808b030615021dfc07300ee1a9c0c681d0804f02bc131800d00121a84013819f03421acc3498033077e1af422084f6877f05740064027822a18fc013842b0fbe06021d0c8050aa1009e1df80270d4e02bc131800d03f60a0416981e700121a84083849f091a1af436084f7084615442df856502e6072c1d043bf83f60efc03986a7015e098c00680090d42041c216845b093e123435e86c1084605dc2b485bd0aaa13dc28fc03703fe1a6a27bc00900161a82216c00d015e1a9c1df826309ee1a4c216800d015e0a0416981e689ef18fc03f43bf8d4e0efc04b8692877f002435080af04c60034083803300ee0efc22d849f091a1af436083c709ed0efe00486a1006607ec35980af04c6003431f842d077e1fcc22c43bf815e098c00486a1020e0efc224c121088315542de8583051510b603b80090d4200cc083848d08921104360842d09ef108c0d2817689630cf41cb442d80121a8431f83d3078e1aec35e833b093e1162202c1c70743050c3524309884201dc0ab87f102e90bd603e817c826b071c133817302e20e740028134815f07fc34d82f500121a8408382010d860f4401b81210aae16bc2a6811504b207e405780bc85eb07fc34d82010d8612e400486a1020e0f4401b81210aae16bc2dc84ca85db11ec15e42cb80121a841e88479092e128c36082bd0d7d08d617682f4834b15a40c1c5bd0aaa0482006c6a9030600341318235022a002435081a50272052c1fa86bd0d820f1c23f83090d4e09c413a86b30d6e070c165430980121a8408381b9084607be0b985690b7a155408d41a584c60024350805f0d2e07ec35983090aa215542df85bd0aca160c0f786a7036e01e40d2400d830608d4354811500121a84083818f07420f240c286a7080a0ec425c84c102721b0c028805f02960f4434b86bd00f2046c2a885bf0aca151c2ca8175001a108436086bf100611c41a7809a880b045411a818f03f207ec00b86b30272052c12e83f50d7a1b0423f82cb10250f2608a83af076a04e400b81f8801b108c1f4800c874b108c3dd42cb86120b2c1d1c553101207721d0c235070304541c0418f822a063c1c0c015003a04e41d881f8831f04541c08139002e017c0fc8697076a06dc0c74381875e))) (q (ReplayFast.packedGroup 6 0x13f226cc3df055d1346197834a81b3036430a44cf8892145a1cdc503073511d620983bc81b3175c03785d7018a11d42eb80cf01b111d607f85d688bf135427c43c9884a116210cc3650791084e10c821301d111261ca834a826f04dc27583fa8883010c038443f8836104c15744278536140c213442980b201c213bc277072d109e28a8513072e0f742148458880f097c27c4405883e0f04200843d0612166a1fcc27b072d0d1e0478346802b00f404b801500e10d5e203835705750f261858358877f0aa428b4347865e0d1a1d1c043056d0e6e14d85168703032c270437f81a200921bec3e3055d0dee06880b886f30f641574125824e049440640e587a60392176c3c105d9047e089811e832f04241bc410d821a065a096c109025907b608681ec83d704340f541e9821a07a2098c109026104be084812e82eb042c0ba411b820e046a19ec5c10b150cd62e08552861317042d243078b0e16c2182c5870b410c0e2c3859085ef164c29e42f58b5e15fa16fc5af0a990b662df85ac85ab0fac099c1090265047607f811c85a700e417b40238222008a090c10b024102be08980ae8137044c04d42cb85de0c1a05cc377017104e6088813882fb044c0be42c186e20df215dc2f306690ade1778302855f0bbc1824185822606120bfc11302fd06060898180852f002435641f9822a07e2148c2c303dd05de080817685130dc406584d906fd0a1e195834883cb0dc406581e484ef140427f83bc84e3137c0cf426f8226117a11dc5890a9107461f7846c819b044c0e840c3819a030a0f7c0d501f9067e1b8819e83cb137c1bf41cf818a0aa407441c589ca138c1de40c3818600920e0c29501d906d61b8837e834b0dc41bd419f818e0dfa0bbc2c102ed063e06280e882ef035407c4173819e036a0b8c4cf09a20ef208ec0cf01f1039601d811c813701f422f406587f20fdc1c74027886211ba006c3d508b100260048027001a058c03282910aa216fc2b28027001a045400486a1020e026c35b823b07920e040b881850d2e1a9c09086c10b9e05b204dc00d0012009c354811501ca08a404d8693014a1a5c0b8c02302d9026e0cf809b0d4e009c354806501ca08a40c782910aa216fc2b2800d022a0024350810704ce05c40b6807900461a5a072c00d0d62009c35482cd0522154c2e0857d04a5026e00686b1004e1aa4166809b02e61a5c072807d1059039603280270d52045423a8185085603920b9c065004e1aa408a80810fba11d4072c7bd07460a4204dc065004e1aa408a81c30382201a032c00d0d62009c354826301361adc16680e50d4e09c403286b2823308bc1f6828680470fc401140e5801a1ac401386a901361adc166826300121a8408381b501ca0a442a885530b7e17042b2826f0ade05cc35281dd083a0fd43ff40e581361adc01386a9036a00243508263020e1b0421181730ad216f42aa82908137098c136800d0d621acc01386a9059e01960f28290804f002435080650d2600cc013809b020e039413182750d4e046403b85510b7e15940bb842108461afc0e786c081cb0a442a885bf0aba069435380e50d890696013809b022a0024350810702fa05fc00e8081076a10c40fc82d30d2e1b0411486a503aa015c09640e5804e039414885550b7a169c2a885bf0aca019400486a1020e069416584970d861b0410681210c3e1a5a0d2c02705b20aba072c205004e0b4400486a1020e1a6c36280e50d7e1fbc2a985c10b360abc25482b70d79039600486a100ca1a4c0198115077e07142aa85bd0a82022a032c1150136039417a86a700ca067e41086b280cb069435f82910aa216fc013811500ca07bc3608423052e1a9411d805f033d07be013809b039f12342e54065834a1afc07282910aa216fc2b280270136045400486a1020e1a5c03c833b0d4a08ec13b81210d820fd4246813908e2005c03281f906b20eac19e8458834b108400486a1079a0a442aa85bd0b4e009c04d81ce81cb009c00486a1020e098c13a86a7052215442df856501ca1afc21081a502ed073e21e84790b95039601382750d4e00243508263052215442df8565020e03940b881a580f2203a072c02704ea1a9c29a8697039e039421286c081cb073c0e486c10d4a0fd4246846e809f15e42aa4027834a009c13186b70136045400486a1020e039435381ef0d4a013c13785bf0aa20a420f7c14700121a8435e83c701ca1a9c01381f104c61adc08a80090d42041c120813907ea1b0421181cd03dd090602f806301f9039601386b70136003435882710d660b240f8860b05761802013c6b70136003435881150012009c0b480e50d660b240d2861104ce1a9c0bf817d0792020412080fc81cb1adc01382890d7a002435083c701ca154c2e0859b055e1b1415bc0090d420f1c23c849707fe0fa436042af8136079a08fc42b02fd039600486a1020e039408f4027828e1a9401386b30d8a026c25482df03cd009e08a809b009e0034358822f00121a8408382910aa216fc2ae8027025e1a9c1f686c1086205fa144c2df0d89071600486a1020e081c10286c30d360f443f641a58d3a0b943624157884a06ba090c423039e01e40ba409b822a048435382d50d4a026c02f81570d66077c0e2819f833e04e20abc15702421a9c0ce81a500ee1a4a0e2c15705aa1a9409086a7001a) (q (ReplayFast.packedGroup 6 0x160e338822f057207a20f5c671045e0e141278387025609341c9837506ee0a1414081f90cd609940f481eb000e1fca05dc0bb092f0b9433f40bb8256093c142839306ea0ddc1c28387017603cc140824d0ce207e4164822f0cd6099431640bb87fa0f3408d8551100a10e4127828506ea0e1432980bb00ae075432e82d50cf608a4116866b0b0608343e384f90cfe125c29145b9807a0dcc1bb807b0e4102ee01b80bb049e045c14286531056089c2dc867e905b079c0af867710570f1c2e5867b1053125c33f4827874e0ea4237415788de009c0ab481587da0e82403c02d0061132620f843c8397108c0e584c88e53108c0e5807709931724264817484f309e41cb47258a52149c2798516809f013c3dc46bf80f60d5440a433d8932151a017c02f067912ee1e784ba86af0e441ab4085810a1afa0b1c43102c5088614982208e370f343dc45cd836e01e42e645d1879a16b21d2c387072d060e1e383a5030616b2160c7ad0f5e11ec3d8401b80360b042e240cf85821742010c7290e361c9200dc0cf0042006c050880690430e4c1c7461d8896187240fc4e70a5100e61e180388b2710842c94623814a1c022eec10f022a1d0c087874504d215fa0cfc5dd0c4605ce063819f01fe084c0b9481d819e201a40dc32106dd2026017880886f30d041bc47e587d610042d887e488d30b64234452b895a14aa01cc039046915ae058856a8b6b20142da4817809206d4406400d893e003226cc04309b11526201854900d501fe22d84590a0201fa25dc039016212ea15bc611056d205602f80a090270dfc1c7481181fe073a06dc0ff01b5133e22984ce901f0d542394809878a08d23f9c39f02650e761f6842303961fca0cbc8050fe21f941ce8196900f03fc07b48038f361d8c0e5875689bf135412f84de9003007c05047ff895a079a1d0c02d0b820e843dc47f5879a16821ecc1bf08d1098606483d881b7033c062826101b5091e12381968e331c6c394826504d61c6238dc26504d21c6a2e5c5cb0f710af623e82bc8fd30f4401b87b88ad708b43f445638ac615ac3f9c131000a05d22bec2a1012a15f23f7c0590ab9007600b801d01411fb623f84810f6d1fa640288190b820e7c0f646f18ef211fc3d6436386560d8c37843d981be0f6219ec3c5021208d419e855e8fcf02040c24537843614da14fc10101960a7a082c0c7020a0a7a3f1c057037a04c2358c029078208d221ac4350d6110de196843684b7096c27c46f98d9202a437c430f861e0d623f0c0a30d711f7619780868fb7114c0d74615822a18521adc32b06b51f661bb837503f10e261c480668fab032c0da47d387be20323e2c3cd02351f0608a811304f91ef628c880c8c270aac30947bb895214aa390c05900490aee03f82ba85330a6437dc09501d51bc6227809506910c1e183855a8db31b6435580a30df51b0e0c8807c8a2b0aa428a46c185021afe21a82ba89b7048c06c445189b6114428b41638d620e5a011c163004605b235ec18d08b50bae0ef82ea8b0b161411146bb8196039a358c08503091ab6087811303511a9604182ba86f30c6c1bc46a188f2148234fc03b07a6139411a469b8856115234bc42b030915e634f85790e4101760b2805d02d91a4e0c5807c8c4b0f8c024880c847b08fc11e838e8c3f068422d407d80fa025a270c3dd09c1187622183bc8443088413d81aa853f0a7c07443d981f203ec03d83d88c370f7c29a461986b60d7c185836e80bb017409c4615821e0882309c08d01d518462c3837d033d182e1c380da8c130454088824a8bff1da43c382690f290a5614a80cb01d10f6606980b300490cce21585fe82fb0ccc1ec4107810205f2072c10701c9181e07f80e886af020c1ab417381fe05ca260c2270442130427042c185de032c160429d853a0baa0bfc17f0355180628183968bff063422c45fd852611d609182228817102c23a45d780920f7c40f45d3892e11ca29bc20904fd0a0e08a8113050514ce03e8532821304243f144bb897614da2e7c06700490bde17b8558875f0ebc22c45cd884205d22e5c3a103a9172602a85b68b83015409945bf884605d22a9c3c708fe0fa42a9811a8b7b0fa420045b98a4e135429441d580ae07542dbc3ed026104863f284c9024116c618285628b5f11e423945ad805a1ee2057c42b031a02ba21ec3cd0b42187421e45a587d20f1c2a985a180661ee22cec31d0fed16561cc839d0879164e03b81b302e9134e2128454834b134c0d243d9813a021a18fc31f07b2010c1654591812a03b20bfc17f030a01f40d8458f882613e22c5c04307b20c7c157458988560f840c984588b0f031c160451987be0f8c28c4585844e160e05a81f88b0309a43b2457f821e044c39f457d820203aa2bdc09f013a00922bcc0a70de115de2cf84008aeb0da42b9c4b706aa12ba2b8c111021e059a2b6c3a908e1159e03281388acb1f0407e838b01a60d641998024817302e4012455d80f602822aac77901521ba22a9c4010a9f0c142ad454d88a614522a4c2f70b3d151e1aa836a86ff034c1bf453d8c2e150229ac04d1019042e08580e4851b046c027c04f051914ce0ca80cc82f705ec1de45318a7210f2297c0810049060603e81808a5b104c27e451f886a02140c044f787ba10941de44eb82020362272c7b909c70c0c2ad44df882e) (ReplayFast.packedGroup 6 0x145c2fc81030c1504ce003866301120dc409283410ce90436337865d058e0974336866b026608ac13283b70219038e1b884bb0ce6025409240898112038c00386630246097409f815901da199c33680070cc60e141c3821f041213e4335824b045a183a044c02b011104ce32f81350ce1038e01586690cde001c33180ed042a015e33682cf09b500ae02b863b000e198c071821f0cba00ac09d814f02a6199c336867700aa0fac035853b100a04cc116820b0cd5038e02b80070cc619f4071813b029e054c333866d0cee0f0c33b83eb0c7601540038663080616644028133045a082433540e380ae18ec32e802b000e198c09d81530cce19dc02a83eb0786152202bc00702a2198a003c0070cda038c0ad8056833b0fac3f1413980861f4a08cc3c7022f0fac20040e381c604e4334800702ba19b2071c6770c7600b4018855b060a0f1c33a80e30cf60fa420140e38c7604e43348119000e19b41b9837106ee0e0c1c3849901c6194c0518649033a0dbc048808d064a20340a183ad0b9d038e09c8669093219dc31d802d006215444028119000e19b408b838306aa151c1b6819d064a192419f82b9035e19c40a1866700aa0b5411880e2827319d431d81390152192209cc63b014e194c0de8677033a04e40ecc4910a8d04e633b863b005a00c42a88805000e19b433d814b027106f60168031014e194c2ad83050aa220141e388250cf61afc33383eb02120764200419d86821a7c339414b837e172209cc14b0ccd046633a867f02321ffc02b412f89ea1eea08cc057000e19b4170865e80af015c33440e383f619aa02bc0070cda097c00380570cf619b412e867f0a52125433a405780ae154c33b40578cfe001c33684f500ae199c0b0825d0c7600b4071867b037e17242af83350061038e247852880af001c0a5866c800f001c333805701c604640f5855705ea04ba09ac2db0cfd04be3348135025e194a09ac0a7029a18ea097c66f0cd20b3c02f83f1027208a4128411981c619a402b866f059e045c08c81ab09d6197a08cc65f025e18ec07186690cee0f1c08d855b060a14e409a8119063a19d209ac0e30cd2015c3378677059e045c3398135035213aa09ac0df0cba038c33483c70236156421680070cce04441ba83730aa60b4c33d867d07ea13da097c0e3049e045c034816c8257109423840e381c619fc097824f070a19d4256852908be149a071c4970cbd015e32f80e300ae093c1c283870c9200cc095863b026a19dc005855705ea165c06e80a30ca6197c16e80f30ce2067410384f904ae095415985e0833b19c41278385070e19ac124822b0bbe0ad42f1413580ae04be00381470ccd04ae02b8007028a199a02bc65f01c6015a08cc04306e20b2c1ef8679090202ee2ca83fe811319a432480a90c75015e3348649014a194c15284eb059a03cc338400782320dc400383d3079a0f1c33986790cee175c18f83990c91001e08c828f0cbe07ac08c8007045a19ac1ba822906ee07e4136866f04c6155c0b780570b5619a202bc05703d60814339803b0ca60464003822d0cd60dd4114837703f209b433780890c920b5c41681a10cf202ec0af867680af07ac10286730076194c2e5867b0232001c116866b06ea08a41bb81f904da0224324812b049e045c1c9863b014e19d432f866905ae12640f381a102d21c9433f4007811219240f585511032201408c824f022e094c3378135000e18ec02a85c1025a0fb433d828f0ca606f433482d1033a1c82003c15f0cd207a4097812d073e001c02b81ed0ca619ac08a85b883d306f4149413582560e141c3867707d60b542e0800700ae18ec32985b9022a182433581e902ca098c09a425384a6197a142c3d70701094e0f5855705ea094414281eb040a19cc01d8551100a04641c982c7059e19a433f80f30ca6015c2e582d50cf619dc24984e9084a1c92044c1eb040a19cc01d855705ea0b7c2a888050232045c04485830c5a0a143e382290cbe1fcc12947c78b0604640f58551100a155c16f82050ce600ec316811706ee0dd43e3866b03f2098c0b7828a8fe70b1c167866901e6194c02b85cb105a04cc33d81af07ce12343e847c7845a022414280eb0f8e06a433482cf09d51f1e079865300ae057c16a86768c5b19bc32f80e1017e19722c1c3990231081610286490b06156c18283710cea18b431d831f063a0e8c33b82cb067e0fac1d383a90cf20ffc23c847b08de19ea316c2b90231165e070865e8b07046402183998c760ae605182938ca60a3e079865e840b156c182867500920de433b83eb080507ae0f58371051d04661b881190abe0cd4102828f87a60f3433986790bae04f432442058232157c19a81eb8f7200dc019865d0c9206ee06f865e823319c41178371023220642a881bb05aa04cc33b83990f7200ec0168673063e18ea0ddc371000201543dc800b0c760f4c33b831f0ce50466338822f023204bc0dd86690b06197a08cc1eb0cde19c4117839f023219ac0f68597000e0ae4096411987d619dc33881190cf608bc1c2824f070e04ac126837506ee07e41028207051e0a4c32e867d0fd21564216862d025a06ec33487218926079a316c37100aa18ec18f82d30ce5160e0f5866f05ba19c408c867b045e0e141278387025609341ba8377025e04cc00385830cd607e4149882903cd)))) (q (q (ReplayFast.packedGroup 6 0x1d5c0a4868b0e5a037c1108396821b11e42c584910f261e6c072841f0aa20b6414e814d0ead02fe01480bf037a1e640a987970332011c34980970ec601ec2108701027604343ab41bd805202fc0de87950ee61ad417a81d98f321e5c1e087730902011c03d809703221d8c21081d90eae1afc3cd84af104a0fa40dc836b0b320d3c23441d983660fac20083050ac507362ba836e837b1e643ca87730d6a0bd435a826d0f260f2c0ec879b037a107c23e814b0abe0c2421d41bd82821d5a05fc6b50f3200a43a283cd017e1dcc2e8855b060a029c38081bd0f2e120441281190f361d5c35f8794837b1e540a7c26d00dd02fe3cc8745079a1ad434587950ba201bc2a8855b04da012429c83050f2e1a4c3b180bf062601043cd8499067a0dac38081970eae0fd4198846e817f1e54139836e80df1a7c3c9404188f616f2014c04100de1e4c12a86b50dbe0b3c0378793037a049436f86b500521f5409d814f017d06f636f86b5037a0b3c3a286df039a1ad2166c0a30e0106f60378793008206f412ac31d0f29082e08c854f0fe906f60de8798817f032c05f87570f16082c385854b0ad61e020dec06f0f261b7c02081bd040f049406580ec817f032c05f870a837b1ad416787450d6a1e5418d879701461c0419e879b08f61692037c041040e0b3419986df0ee606f43cc879506421e5c1e2806f0ec601dc0528701073e1e6c015856903ee2092037c3e1085616240c9845d04aa01bc2ed41bd879606f421687eb014a16a43ca80770e020c7c3b14333859a054410342cd840e1b7c020874507a60ccc3cc82cd0ee61e541908797001e156c18280a5075f2094380879b073f122c2a342cd8dbe081c19987990e8a1a2c3ca84a5059a1d8c1b9879b01ca154440287f1073a05143ab4373867a0514380875706db065c2a880e4859b063416686bc86671d141e9803509ca06f218fc32103d21e5c176879a840f1b7c35a8207059f02a43b942078d16081c167819b07c21e5425283038ff61162167c2070d6a1b7c01a8799037a0c0c2a280a301161c0403b87950e5a1d8c19e80f30276061c3cd87910eae074c30141cd839a1e52166c427023d073616d82cd0f2e0a3c2a887f101461c0419e80af0e5a1e6c3b180f308461e440e68174859b12941ea83330ec6028c1b5870106aa051c18f42078d3e1d12020c6df06da1dcc16680410f260e8c0218611014a10a43804041859a0db43b986df059e01040528701040e10a2167c2cf06e61b7c1b687730e8a0f4c1cc855b060a1e5424e848b0f2e20943cd43998e8a0f4c01a87b886e71b7c166836d0f2a0b3c1b9877306d2188c1bcc1590ae50dce16786df06da1d143cc877308f21e541b480a50e020d54264879a859b0db43b982cd0dbd0db61678373059e11e41b687990f2a12643cd841f02a21d1421e86de86db1b7c167836d0f320dce252879486db11e43ca84ab09321e6c20f87970d6a0db43c987f7087a1d121b6c3e907821ac4216857685b701dc03a82db0ec50c7e3cd87290ead0bde3cd81e90e010bd6053870085cb02a436f42e380f61c02170c0a30dbd0b760ce875685b702bc38042d78f2203cc39642d388661f9a168c435072d0b3e1b78794859b02a435a42c7886a208a15cc7f900550ad62198508856711942318626854f048c0f0816680d700b403582f7051d0a761f683d88177135c05d429387e6080a097c2e3025d0a3e016800a84db01241bc407f811a01fa0ddc3e9037509ae052869884b71dd4052870484af13cc3e4421183fe084413e42558a36137a129c4e704b5006e1ac801a84a30a9c23a424f838a13e2125c791059a1e2a116c1e1045909261d883b508e108b62258411096d08ae2408732845308a431c84650c5108a623384630c5508761ca827e842f085c3b982d70f21085e16d82168437078c14e421785ca1dba107c3410361077e0ef829c840f03fc39642058c6a036c2f74203897a13b20fec43108ed07ee2aa86c483db075c05386f8820702743e5402180421c6408182670e2d07ae28f839683d301641aa81a2837b0f2c01a8234837711ec20241a38102028209ac5410c2e002a099c3a7075d04361f5824682071c6439140e38f221e04135876281bb017c2b340bb84be163a02bc6570146190a015c1b90b7d001e00386630056056402b80070cc60dc41c2821d041e13e409186208057015c00386630056083c3364089885a16a42cf80ba805700ac003866300ae093c10d838701ba0e1410e84f90246176a015c63b0112192401580a90cd102260038663049e015c1c283870346086c0a0820301ba199c125866b045a175202bc0570376022202bc1030cde00ac33480070cc6015c32e810d000e198c0fe866b0726085c33e8517033e022400380e30cc5043632e8089000e198c1b885d70ce604340fe82170cd612ec33e410d800e198c081866f005619a41c283870cda0b3c086820b0cd604d409f8667049608b4099862e826b0434081866f005619a433682cf070e03742f581338a2219fa086c66f005619a433682cf01120dc42eb867302060e1c33e83cf0bd204d406e4103800e198c0448371070e0974086820b0cfa04cc33983cf0206069c09a80dd0bb104d6044802b0cd2001c331810f0b72056409f86530cee199c0ce85b50999040e0038663021a082c12e839306e2) (q (ReplayFast.packedGroup 6 0x47c0f58503104e115a00ac035000a016c3ca80150f2e0034002800f0f3200a436f82cd000a00e400740358e8a0034002800f0f3200543cb80290dbe00cc3fa85590a86022c03a870100721e52014c0350e8a016c01a874502761d5c3ca80290ec60d043c9802f03921c0401cc499101d00d601a86b5028a1d5c1f580290ec61084123870100b200e42ae4035851e156421688090f260d043ca4015800a00540a98744802b001400780150eae00d436f83ef09261e6401987f50ab2150c023808b0ec601d43eb870100730d543ca40358f32054c3a280290ec60f3401a8701032e15442e8803c806b00a43b181530e8a05743c5803d0b5a154440280550e5a03cc3c881c7045e04b2014c4310081003e002800d006a003c0a886b500721e5c03e875700521b7c0518701015e200c017806e80fb001409d800e807300140a9800f8e8a00d400680390f2e0f1c007876300521b7c038c0470a7a1682007c7450072003c01a87450f2e14cc06686df00e600cc09a808a80731d1401a8005001a00e43b1879b02be051c35a875710061ca42e486df0abe0d1419a80e50f2500e6002815f007101be3c98045867e1e5201cc035000a02bc38086b505c200d4014800c801f00d43cd80050342063436f876305b6108c02385410a7e185c3f881751006051c0078796806b1e6400280350f2e011401c805b82a21ad201cc0450f36003417685a70b1a168c40280050d1620243c9805b0eae04240ea87951006074c3808337030e00e43c8405b82760012022c0450f35011e019860c808b0bb42d386170e8a07dc23d804502321d5a022c745051e1ad40a280048083062c0c04035800a054c0028799006a00f60af86b4806b1d141e6879b006a00543ab40358b5a154440285c903aa074c16b8700802b051c002c795007a001400a800d06861b7c19f879302b21e5c1e280350ec601dc3f54035802a00d43cd803d001a0d0c36f80710ee500d601e8005002a00341a186df067e1e4c01a83390ee61a2c0228763032605540208279020e188a022c0770572022a002c03d001a0d0c36f833f0f2600142a0861707310016002879b007a00341a186df067e1e4c01a80150ee60294045870100ee07a43b14005807a00341a187450dbe0cfc3c98035002a1dcc022879708fe003c1f485510ab20cd440285430ade02940458701000a1cb40798791038604c40ee87570292092a022c03d001a0d0c36f833f0f2600d400a8773073215442ac88050a8602940458701000a1cb40798791038605342db8756807b1e543cc80470f2e0f043b98481007a005402d86df00de1e6c09f875707d601143b1807183d2188a037c799002a00f402387730f2e120420f83e905da168c40287f105b204fc3ab81bf033a0e7414e81310e021d8c1a780510345016e3cc879700b60f043b98481027e1d5c1f580450ec6064404d405b8f321e5c0dd879a808f00f40ac8014807b00f43ca4045884206cc2988562807b1e643b98745007a1b7c0d88033008a1d5c02387970902003c21e8559083e10842a1879b0ec6022c039826e808b00cc3b983cd002a1c6c2a8855b0fe214e42c98044808f053400a4045814a0af417b8762807b1d14006834100dd005600a86b50ee61e54006834305c9005635a8773002a0b9201cc279020d00563ca8799002a1ad43b9800d06821e4c1e580390f2e1204044880880731dcc3cc80390f3612441f7803c80831dcc12582e901b100f634580a70e020d543e7403986821e4c1e582bd0b46169c402858d029620243ab81410f2d005635a8773001a0054172802986861e5200ac6b50ee60b943ca800d0f321d141e686b5005a1c6c2ac842d068208d43c9400d8052005401c803d001a05443a2400d8f2a003401ec0390082069c09f875707c200f434586c3012e1d8c03d807f0e0211e43ca81590f2e16743c983c50fc9010601c80410f2900061e383eb023216642cd8805066a04c400087b880831d143b9803d008a01f43b180410f36122c1e4845b0a3201ba022c1950ec601043cd848b00b60dba020c0410f2e0f1c022831d104a1e4c2cd8335021501160dc80410f2e11fc1b484d9069e1e4c3e183070215010624e881a80731a2c0208039008e0f843ca81a1094a01fc04b40398f2a1d14020800d834212941b581330fa2187c0068797034201c41ee85190f3a144c3c983950c3201ec04b80450e161fa4271803880e306843458302801b068434587fb001901060208047034e1dcc35a809700f60bd2020c7950d6a1dcc3a280410f2e0a3c1e3855b060a029c1d74041829e1d1200ac029017e00540a887450f321e5401e86930ec60f3421080710f2e043418e879306e603943cd855b060a0102086c0710f2e0dbc24c879b07d200f43498763028a07843ab8097048e0b8a038c4ab1035005601480bf002a1e543b9803d0f3216743c983cb0d861d8c038832103b21e5c38084810fca04fc3ab4071807a1b0c3b187730f320dbc1b483790e0205642e687970ad2158409f82dc802b1d1405f8029002a1e5402dc31d00dd00563ca87990ee61d1401e836f06d20d3c08681cd0e02016c03e80150ec60adc2c381b70c09016e1b783690f3200f43b98745069e0434257846b06a2073434581ab02fe06f43c982b700e209e402d80fc837b1c043cb87730e8a03942a88805033a) (ReplayFast.packedGroup 6 0xc0e185809083e706240e682f2808b00940f9804485ef080c40b405d80ba14aa159c05d05650bd602e881e85e7017429142f180ba149a177c05d0a510bb604a818905d707640d842e986520242173c3950a2907c616181f104fd0b9615c86b704ca0a5a048c091102202440f285ec83cf097c0f34091812218ca162c05d05890b8e05482ba85c3062416ec12303610a7e20b825f02460a7a048c2890c6100ae1ca83be804b0244012400b898e12fc0834003878e20942cc859b0fe20cd40158003001504660918118854b0a943e8835a834b043c089810a817f02fc0d2426f817e09ba16dc0bf0f7909b605f826c841f02fc107418f817e063a128c0bf04a1024e05f809283d702fc0f5419f817e067a111c0bf044504b605f812c843b02fc10e4157817e055a071c0bf01c50b6605f85dc804302fc01041b1817e06c216bc0bf0f810a0e05f828285ab02fc2ff417f817e05fa0d4c0bf03510b3e05f878e835f02fc0d742cd817e1e4a165c0bf0dfd0b1e05f8744829f02fc0a7419d817e067215fc0bf0d150a0605f828084ff02fc13f42bd817e1dc215dc0bf0db90ae605f86b284fb02fc13e42b7817e1e52155c0bf0f3909361c2824d0fb1081e05f8206855302fc3b986230dbd0a9e1978396854b0cac187406386220e3c03183fa854710dc0d541f7817e07da0f1c0bf03c50a8605f87ef00b2068c0a74227819604920fcc385044d03de08380f7098e07e214fc1d902d90a6e14d87b50f6611f43bd429d874a03f210bc4b70966085c082429b8fda1df423d84810efd0a66387871108f61c32147c0a30e1109ee05f872a844f0e0c1ba822684ef02fc36f420f841e073422441f984b207e2139c3d107a61ea2137c10f02260672136c6c1072d08660e3821880531fec258802884d7142c2844261812a0d2a0e4c0bf0ec50096046802481db02fc07641a5834a06a20e1c127039105d609381c2821705d40854235822208d2082c11302090116048804484a309440d4425d810a0fe212ac09f04950946251814e832b01640ca424f813e091a125c0c901820092123c0c10192065211ac07b00be0092082c3ef020908be281829b0501045e1e0811683db07b437c80a30dad08b612f81b909f907261ba81c8844f0fec0d540eb817e1a22049c09301d508962fa81e50bf5001605f8004818f184c063422388a2031a067c0cf018d04b609680c6823f047c0634045808a031a110c2a7018d086e12880c6842f08b4063420f8a9a031a0fbc6fb018d055e0ab80c6837f06fc063417f82fe031a0f5c4cf018d07a614c80c683cf17f406341e38b22031a0d6c1ad018d078622380c683bf1114063419b8336031a0c8c191018d06660cc80c68343068406340918122031a0c9c193018d061e0c380c6831b0634063418b8316031a046c08d018d048e09180c683bb110c06341d983c2031a0d8c1b1018d073e22580c6825304a406341a98352031a0bcc179018d073622980c68217042c06340e9817e03a20e4c1b90387070c27c400d900a0032082c4310355033e06781048277033c09d41c7819e15ea04bc0cf012d0436067810c808b033c02241c5819e204a01ac0cf006900be067802e8387033c0e241bf819e18720dec0cf06fd06ee06782608373033c20541b7819e09da0b8c0cf02e1030e06780c28367033c21741af819e1f320d6c0cf0f7d06ae06783bc804b033c0124087819e0e3c40980ef010d024e0478093019e0dfc07c41a7889a031a0d2c4a5029d038607080df033f1ab4063419d8356031a0cbc3a70ad9065606781130a5d025604a80c682ef017429240cf82ee033a0c4c44f018d06061b180c682f702fc075417781b60bbc0bb81a50b8905de06d85c682a702fc0a941758556031a0a9c1ad018d017602e80c6829f06bc063414b824a189407b40c7829602fc14480c70bb5053605f86ba81cf02fc073414b8bb203fc0e7819e821702543ed40c7818e181a082c11302f5040623d87ac814f1bc43d84089865a0d2202ec10101120174151825d0a3a0baa044c57d0be215f4082820480bb05dc02e857d05120812037c6d90112029c05486ca80bb0a7c08082a104ba052c0f1821b05ce0afc085812300ba01bc1c081088297097429081de82930b1c0c2414181ee02d406c413b82760e2c07e413b8f9600ba09ac82706bd04ce2c0878282631dd435c80a90dc504b619f820e824f045408780d8823f097c09184d504a2042426281888233097c07b410d89aa097c27f85010212102c093824e821702fc1d48129089605fa02ec3b1076a017424d817e821302fc2c2401b80361592083c0bf044903de05f822681b302fc11140cd817e1852037c06f098102fe154806e81730a242f3409b84be135c2964097822614bc07e408984d61a5203fc0a50e1101f61cb838509f101d605486e080df0a940cf405b8e0e028c37340558daa028c37b4045811a037c05c401b85e20bcc00d4041871a0e2201ec5b105a900e603a87ea804f0fbc013403586fe03da017c37f01f900a615d8396802b09ec26381f8801f0c6c165400d8fe20e72002c015001a0114002800f002a00d40cd81510d6a12340a9879702761d5c34580290ec6075c3c9802f038e079c10b872c806b1d143ca8015001e0014006868b067e0d0c3c986df00521d8c023853d01c900a6212848d031a))) (q (ReplayFast.packedGroup 6 0x76000818901fa03e406f80e300a20074376880f0dd100760c4818d0102095400e8473032a1dfc05486c681c7047407e80f901be032c01e80b900a209f414085050a0e083411685f680c30f1c038403d84c600f415f806104ee038c0e4820d04120aac07a82c6807b098c01e86e301d21d941348783041a08243d3874701eb0f4403840e98d1e01860408148807b098c01e808101d201840a440e9810202d404b81ff00be09340a4403d84ca099c3af820d04121dac39f83d103fe00f4164828c80a3045408982d70172038c02880e784ce09943af4051822a044c16b80b90266038a000c0cb01f2037c07e800100a203040e38115075a043c1dc80e105ae14d40a781d90172115407182d901ea0d4c03083970a1e049c0ae8273051a04cc15880b880c31a1c132868e80a303f4127800181f2037c07e80e9021a00041048051032a039c328864701520764341405183b206a2000c0e901f2037c000827d01720b5409180be807b1e3413387608003018407e80f901d2043423c80df048e06540c380af00a2017c08d8499095604c401e814d0da61bac37681d3000100f63a687430e9e1cf408b82310079053609e8551100a05343da87b704161d720a6c5a50eb6074c2db41318dc61d1c3d285a50f45046e3d087af0f0e1b143ac874b079a08c440a83a10f620f9c0fe406181fa03e4074810d0196037c08d827d048e0654030812303621f4c0fd849d0621046e08d8129824606a208dc0b9010206540a48131064a099415f410d803a03f2074c0fd003a03a207ac11502260b5c07a40e986d603a4080c4730f6103a61b587a1056e063c074876904ce0acc05c8211059d03a607e836b01f2037c0ca81fb030e1d2c074818e81eb0b5405c40e98f420adc15982cf02b6057436287ad0202060c3d7818d0ed1039e040825d0291035e0ec8128818f0cb41c88435043a03c417784ef02e605c2055c18b0332042a04fc0b905720a5c31f8269072e10d4353404f853612bc0c7403b87160c32016c271018a0bba00bc2470351000e001873a801b16cc24140038006064438e827b001a0ab413380b9045e0bc2006c02d0e3e000c00b87310322048c389871d0cc209ec397800d0e6e174c178810b018e00ec38a836d0dde0d5c30080b9058a03d404f8319046608fc0748609049500ee00b803a801b048c38980170e62064407285510e3a003438a803b828e0514174402d805a048c38980170e620f4c01d804f04f500b600181db031d000e091819103b20674016873b0912000a016c123032207640ce849b0e75005e0918191002e039c0558295005902ae0ce8345035100b60c781910246005c1fe87130e3a075c0af81470d3a1c54016833b006215442ac800d0a86011c055823b01ad039e091819101ce067400b814f00921cec254843f05dd039e00b8271002e162c34e819102461c7407381a10d9a051c38a87290e6e0fbc0ab40e7802e162c34e819102461c4c13d81a9100e01242ab843f02de202c11e873b05e61444145873906320f442658115097206b200bc19102461c4c39983c701ce1c7c0ce81a907be0d142a9811b0e761cdc2ab848909a6202c00b85710219039e09181910606053c1ef831b029a14d4073410d8e76048c3898733078e077c28880910e72043426584b903550c6e091819103b2042c178873a860707640c881230e760c0c08582f0860707640d08735031e1ccc23d87370e76174c178830301210a56254873a832306440bd422b88f20bc20c8c22b03160254299819106360a54102422b83161c7c299873508f20c7c013822a863b140c0bb431b8e261cd41e687c50ab614e421d841d02fd0c6638e82690e4d0086010831784fa02e2129c253031d0c560c485ba81230c3400b809083030cac18a4173821a0e3a07fc181031d02e607f8173017203fe2f280ff03ee0812112c1d9031f089407f818e862b0c0c1ac421783b2085a0dbc1a5036d09ae25f826a86270124194408f811e1f72139c3c704e502461938090861b0c8c04842ff85fe0242180c36101210bf61b2809085f70c6c04842f9863a024216dc2f901210abe18c809085430c4c048427188320242129c415012108f6206809084471024048421985fa02420f7c2fb0121052e18080908283103c0484125862e024208fc3210121043618680908213140c08640f7872a021414040d78b661212062c41b012102de37187e10e0901b638186e101461ada021c38d09f2144427d4017802e031400b804301ae03a2021c01701da09c40a54017824a010c03682af06fa0e8c11185030196110400b80f680db0c5419981250b16010c0f2880d05b60e9c1d583ad09ba0efc1cd83930212050408f84ed00da056c1c781b1011a009412580b7020d0506021858b024a0ccc18a81e5101a0b6c12c810989ba03641df839307560e6c084823d04a605041ca83ad05de086415081ee8667079409c432f867e1f4a194c34110190c96357876d01521b6a094c1290361000e38f87370e661c740018712863f1cd439b847d0e3d0b2e0e682f08577092c07642b985720b2c05182ba86230c94048412583ca0492187c36701210c2e28182f085c7032c07642bd85720b8c15e4305843e06c41ee83048613128417843078a1a0bc2075c4ef02ed001e003868d04ce03aa182c1b10d3606a212bc257024d) (q (ReplayFast.packedGroup 6 0xa6a006c38f072e09e426182b48003003405c8021022600041c6838b070e032401d400d80420004069824704c6005c010811303760034000838b0036007400a803c803b06c4104802c802b00041c38021022606ec131801b01aa02cc0118163002a061c00e82f9007e010c13287470d3e1e7a021c2c70d3e0b3201fc743004f1a7c3c2401d803a0012011c263001a00041c58387004e008200dc00d00020e2c1c38331002e008408981bb071a006c01e84ad004500f621a835880470084006800107160e1c01180278f960522011c001070e035401081130046058a00dc1130362012c0e2801b02761f7c24a826b05de009c10a84f8802f008408981bb001a00041c5842b0fce063400b803d00de1224250835c807b00fc17e801a802f000401081130376005a016c2a9005a0994026401788561f9c06a80b3071a0e2c1c382d1031a005401e82f1002d00f628680168043008400080c9001a05f40de810f029e067c1dd8115007a010c0ae815f01b2095c288828480870004064800d02fa06f4087814f007a094417882ef04be010a01ec00d0002034c02881bb02fa092a006c05903b201a4000800d01de05ea006c059000e01a41b5800d00020e2c1c3803d02be0544048814f061a0f7c3fe403d81f6001c034836b001a00f40648069001a00041c6838b070e021c08780510152053a01ec06d05720e5407b809f007a02e2034c00d0043037c0dd81150041016600080d300b2037c0dd880101f50166094800d8002034c0d181130376001c042800101aa02cc1c6838b070e0e5c00a800d002e0764089836b056e1e8437487870e12099405180b90d8a00fc01dc1790389005e08982a900de00b4026803f04ca01640e2400d802e00340008007022606ec034827100ea00ec10381b1019604e203ac1130376128416e4069802e00340008007022606ec1c580690942129c1888227036101a608981bb0002034c0f682bb02f20b9405c4017801a00041c38007010a0e5c08981bb06d607b400b8069105e1aa2034c38d070e01a40d8850d0ffa02ec1794069871a05540ac84f905dd005e2858304801b00041c38007010a0e5c05980d5002a061c0ec800d0a160bc2006c2ef071a101c27a80d8800f000406980d501660e1c0038115012603bc12582a7002a023a003c007000a00040038051012603bc0dd800d011e005c016804d04ca01660bc80b8809b096c371402d8dfa1db405286da802f00040038051012603bc0dd800d011e0e1c1538179031a02e400b844905f2007605b82650dfa1b6c05186ae801b01441c381bd009a00fc0378005001a007418b400d82920634224827e800f00041c6838b070e001c07d80df001a0384016804d038a0a9c02c830f062901661658001071a001c07d80df001a00b41c3838b01c201340e282a7011e10cc0d8801707ca0bec10f821502ea0bba016c00701f6037c0008387005a0a9c26883470a1a0c22016c00701f6003407080df000206f402581b103120b2a006c00701f6037c00682cb005900f61338054805b001c07d80df00020e1c016844909a209fc0a4814f021e012c0de402d800e03ec06f800d002e000406a8337053a048c0a7811300470bbc08482f0802f00041c6838b070e0d342dd804d054e09fc0e28149021e053a006c001071a0e2c1c384ad09460c541a682a704fe01340a481c5021e0942003c00101de024c08980208003001c000815b01fa03e4003800102aa016406f801680030004011800c800300b4000402381fa001c02c80f901be04fc0a28016801b048c07e80f901be001c08e816503b2075c06585c30182063c01f8069013206540e3814f087202b411d82290019001e00381d901fa03e4003800101be0384011803d04a2054c10a821f0936069c0b5824102ee092c041807c807b008c06480fd018203e407081c7000e000406f8081048e017c01e84890936073c0c4842b0d2e07e4136403d8362082410a821f0a6e0efc05c8149070a05dc27c84a7057a1a0401e80750c7900f613286848047032407e80f9000e000406580df00460b4c14f831c8047054c250849b062a1f4c1744007800203e406f800701fa008c0918307029d008e1c980810079001e07e800101920304011800705e200041df80b589aa0bba057c25f018a05a2003c19b000e071c054c0a905e6097c12b40a9822a144410d825f05dd001e05782f102160dac14080b90216077c00386a5072d008e00080f901be03f405481230352020434b827f03e207fc01140a98362087c04bc3bf05e100f61858148803b039c099400181920002007c7670d3e1cfa000c0f901be000400e80b501ca003c1438100801f039405a801d01fa03e406f80cb0002038c060803d017203d404b819500be203c17d87a5001e1edc363875d0f6a02a40c383c107d61e243a88231074103d6224827f0412203c3a880e98d3e1eaa072c01d01fa03e406f8001007a02e4071830f069208740fa8216816b03f407c80df019600040718051007a02e400e8461001e02040ec8255045102a60c380b5012e06540ff805f02d1003e0d8804f04120f6c13f85bb001e112200ec0fd00a2032c00080e3010206340c4818f003a02a43ba877901ca074c3a98241049503960c681930e820cbc3bb80e50182091c2a8819500be201435585c90ea502a60ed82550565) (ReplayFast.packedGroup 6 0x2079400240018006036c0008636800b000410240038be6000604a8001044a00fa000c003000e08ac04a8001000a002c16086e90f5a048c0c6874b00c21da2001c5af000a000c0c040018012000404a815d05b90026000802302ba0254000800302c201ba000c01102be0254007800500020a1c00180388003025400080050036003400780110026025400a841309e6070c12b81b90246051c06c84c7006a002200ac0070d41004e006800502461d2c04a801b0dd200cc09e85590a86011c045876900e6004a008c01100070254000c0050006000407640118022001404a86e90ef2001403f4011801e001c115400f801a0044002800f024602540a780290691004604a803e801b005c07f8017002a005c01e82530022001c006801f004e03341c08126801b005c01e82530022001c01781770032003c00e800d030e00ea006c017007a00440068024803b00dc1514019800a007200ac011003200540fe81230339005e04a8007000a00b40188017000208ac0af802a802f00c40168007000a0004115877900fe1ba2000c0f300010026002815f0042005c004402b8dd20a3c36240078082089400281cd008202ac1a4802b09aa001c1734041839a025416e4005812a001201fc2e1031d008623c8020803b00740c7403d8282063a01dc2ed031d00e623c82a4806f033c05c403584c60b42018c1e9017100be14180b8805b070405c402984c610d2013c1b3017100960d780b8803f141405c40198926063a00ac487031d004e1318184801f127c0c7400d83ea02e2003c47905dd00160918005001e078c00c814f03ee000407980070612004a003c30f000e047c17887490d9e1cfc3a68077078a1faa002c1e3000a0c04187800702f6000407880f3001a098421a8275003e061c00a81eb018e083a00ac2f1002a047c037401f801e0c3c003801905e21d2436786f30e9e0f2c01c400d839a0ce40c6800c801f00640078301061e001c178847301d10066187800703d602d4107400d861201bc15780250019003e18081e3061e032c1144005861e0c041d9810f022606940a782e3000a047c095830900320c0400f80a1021e0444187800f0d3e1d343a8873d0de60fa4090857e801f001c11487aa800b043c089814f034a04540038309000a003c01480b905b209a40134029834a0b8c0878113029e0eec0148007061e0c2401684e1001e01441dc83b3060207a4079846d002609cc34f807104521b92016c10f022202ba014c1a5033e00a4097805d09e6049a014c125021e044c180830f000e003c028800507760ee408781110766074401480b903d20a0c1c980f105860e3c05784ec8053044408a82690eaa1abc36d87290f110096328865b014a1a0a010c19704920fbc082812b0041008e27a81f28043048c0a7401d831212ca00dc09503c2022200bc05b00aa005c0e5807900ee1b2200bc6f501461b42008c223031d002e25a8016800f006c0038021003a006c00882f905420bec005800704320bfc16d837101be205c12c81e504020dec01180f301e20e3c14980eb009e07640a1818f06d6019c14c835f004a0e5414180b905b200dc01885510aae201416f80bd01621e243aa81d50df9008e046802306d60764110826f04820092011c2fd05e601440e3802e8043084c3ea401d8512001a00dc0070512001c16d82f902460bec0b681d906d61f240b48011011a0bfc1b882a100360d4c02f8235072e030c068837b1042090c06e401b800e0b6c17c812305f61f240b48011011a0a8410c82ff06e206f40178035038a019406f824505ed00461718007800e004400580d702460be417d800b000e00441f1814b00360bf404680a100be059c0ec800680370eb41d480d7011a00d401780df020e07640ce827502fd0046005812306260baa003c00b05f60a8417c8123031e00441b58341066e04b40fb81ef0042078c00380f301e2006c00e85d3004600a423d864b0caa028c320402980ae1932011c6450cb2028c327401b84f2003423982c5026e06da008c3010022008a009c6f30d46028c367401180220bec17c8123075a052c00983770d22191c33281c70cb6014c0354013904e048c17c82a105f6002c00883e30296004c40e83ad07560e9c081835f006a006c1f181190bed006e06f814f086a0a4400d4013875a071c04e81c5002600b40b48245048600a2016c237047200a6000837a80270eb40e283ab074e026c27640118602002c17d82a105f2048c01183ad07c6052c1778011002600a40e281bd09e2209c178802b06be03740b44029904e040a009c3ad06ee0e440e3813480230bd406a8821012d002e005833f0c36175c076400b80160bf419f83df06e207943fe400b867e0be41b584a509420044197837105f20cfc1b584a509420044197848b05f60a84091800b005202fc04080128053048c17c82a105f60cfc1b584a509161284008832f001601ec009c0a100be059a005c06f0af2004c06f80190052002c0df806307ee0102009c06f011a01bc2bc80df036a15e403780df0052002c00985710389004e06f81dd034e0e341448509008a0ecc16b80cd0472080a008c01100260124050806e804714d418980ec8043048c04a833f029d007632886470146196a00dc179037a03f40e2827503ce13b200bc0a7031d00560c782f108e6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16621 : (runProg 6 (evenMask 217) (s16621,get4 s16621 0) p16621).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1551 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1562 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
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
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h40 h48 h63 h64 h78 h79 h84 h87 h90 h112 h127 h176
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u176 := negOk (f:=f) (i:=176) (fun eq => h176 ((endpointIff z 47 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u20 := (R u84 Z989 84)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u48 (R u45 (R u43 Z2383 43) 45) 48)
  have u111 := (R u109 (R u107 (R u79 Z2421 79) 107) 109)
  have u46 := (R (R (R u48 (R (R (R Z2459 u16 16) u40 40) u47 47) 48) u64 64) u176 176)
  have u44 := (R (R (R u48 (R (R (R Z2460 u16 16) u40 40) u47 47) 48) u64 64) u176 176)
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u79 (R u78 Z648 78) 79) 109)
  have u108 := (R u44 Z2242 44)
  have u42 := (R u48 (R u44 (R u43 Z2243 43) 44) 48)
  have u36 := (R u48 (R u44 (R u43 Z2247 43) 44) 48)
  have u60 := (R u48 (R u44 (R u43 Z2248 43) 44) 48)
  have u12 := (R u48 (R u44 (R u43 Z2249 43) 44) 48)
  have u110 := (R u46 Z2329 46)
  have u38 := (R u48 (R u46 (R u45 Z2331 45) 46) 48)
  have u62 := (R u48 (R u46 (R u45 Z2332 45) 46) 48)
  have good : Claims4 f s16621 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u90 Z1337 90),(R (R Z2651 u20 20) u36 36),(R (R Z5421 u22 22) u87 87)⟩,⟨(R u65 Z232 65),(R Z1516 u77 77),Z2853,(R Z6470 u40 40)⟩,⟨(R u79 (R u78 Z806 78) 79),Z1773,(R u109 Z3139 109),(R Z7144 u64 64)⟩,⟨(R Z1091 u87 87),(R Z2206 u110 110),Z3598,(R Z7704 u64 64)⟩⟩,⟨⟨(R u65 Z30 65),(R u90 Z1354 90),(R u49 Z2688 49),(R (R (R Z5496 u22 22) u42 42) u60 60)⟩,⟨(R (R Z349 u72 72) u87 87),(R u78 Z1559 78),Z2880,(R Z6787 u40 40)⟩,⟨(R (R Z908 u22 22) u26 26),Z1882,(R (R Z3311 u112 112) u127 127),(R (R Z7342 u16 16) u64 64)⟩,⟨Z1137,(R u49 Z2499 49),Z3800,(R (R Z7807 u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z64 65),Z1400,Z2762,Z6010⟩,⟨(R u90 (R u78 Z491 78) 90),(R u79 Z1604 79),(R u113 Z2928 113),(R Z6871 u40 40)⟩,⟨(R u84 Z1019 84),Z1982,Z3375,(R Z7433 u64 64)⟩,⟨Z1156,(R u49 Z2523 49),Z3868,Z1156⟩⟩,⟨⟨(R u65 Z127 65),(R u90 Z1455 90),Z2787,(R (R Z6270 u16 16) u40 40)⟩,⟨(R u78 Z709 78),Z1668,Z2993,(R Z7010 u40 40)⟩,⟨(R u84 Z1035 84),Z2076,Z3501,(R Z7596 u64 64)⟩,⟨(R u84 Z1240 84),(R u113 Z2555 113),(R (R (R Z4976 u12 12) u60 60) u87 87),(R u84 Z1240 84)⟩⟩⟩,⟨⟨⟨(R u1 Z11 1),(R u90 Z1341 90),Z2660,(R (R (R Z5428 u22 22) u60 60) u87 87)⟩,⟨Z247,(R (R (R Z1541 u22 22) u26 26) u62 62),Z2868,(R Z6578 u40 40)⟩,⟨(R u49 (R u1 Z846 1) 49),Z1782,(R Z3153 u127 127),(R (R Z7162 u40 40) u64 64)⟩,⟨Z1123,(R u107 Z2238 107),Z3620,(R Z7731 u64 64)⟩⟩,⟨⟨(R u1 Z36 1),Z1360,(R u113 Z2713 113),(R (R Z5566 u42 42) u87 87)⟩,⟨(R u8 Z365 8),(R u90 (R u78 Z1564 78) 90),Z2884,(R Z6823 u40 40)⟩,⟨(R u90 Z927 90),(R Z1889 u108 108),(R (R Z3315 u112 112) u127 127),(R Z7362 u16 16)⟩,⟨Z1142,(R u113 Z2507 113),Z3816,Z7825⟩⟩,⟨⟨(R u65 Z68 65),Z1409,Z2771,Z6050⟩,⟨(R u90 (R u78 Z502 78) 90),Z1626,(R (R (R Z2968 u26 26) u60 60) u62 62),(R Z6895 u40 40)⟩,⟨(R u84 Z1023 84),(R Z1993 u110 110),Z3399,(R Z7473 u64 64)⟩,⟨Z1160,(R u49 Z2527 49),(R Z4332 u22 22),Z1160⟩⟩,⟨⟨Z141,Z1471,Z2810,Z6402⟩,⟨(R (R u78 (R Z720 u77 77) 78) u110 110),Z1673,(R u107 Z3041 107),(R (R Z7026 u40 40) u64 64)⟩,⟨(R u84 Z1039 84),(R (R Z2097 u72 72) u112 112),Z3521,(R (R Z7622 u40 40) u64 64)⟩,⟨(R Z1275 u26 26),(R u49 Z2576 49),(R (R Z5015 u12 12) u42 42),(R Z1275 u26 26)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u90 Z1345 90),(R u84 Z2667 84),(R Z5454 u22 22)⟩,⟨(R u78 Z290 78),Z1549,Z2872,(R Z6686 u64 64)⟩,⟨(R u113 (R u65 Z872 65) 113),(R u107 Z1830 107),Z3195,(R Z7291 u64 64)⟩,⟨Z1127,(R u109 Z2322 109),Z3641,(R Z7775 u64 64)⟩⟩,⟨⟨(R u1 Z40 1),Z1371,(R u113 Z2720 113),(R (R (R Z5805 u36 36) u42 42) u62 62)⟩,⟨(R u1 Z414 1),(R u63 Z1576 63),Z2889,(R Z6842 u40 40)⟩,⟨(R Z959 u20 20),(R u109 Z1930 109),Z3320,(R (R Z7377 u16 16) u40 40)⟩,⟨Z1147,(R u113 Z2512 113),Z3825,(R (R Z7841 u40 40) u64 64)⟩⟩,⟨⟨Z88,(R (R (R Z1434 u12 12) u20 20) u26 26),Z2778,(R Z6098 u64 64)⟩,⟨(R u107 (R u79 Z551 79) 107),Z1653,Z2983,(R Z6953 u40 40)⟩,⟨(R u84 Z1027 84),Z2025,Z3488,(R Z7487 u64 64)⟩,⟨Z1165,(R u49 Z2531 49),(R (R Z4684 u42 42) u60 60),Z1165⟩⟩,⟨⟨(R Z189 u72 72),Z1497,(R Z2836 u87 87),Z6418⟩,⟨(R u79 Z756 79),(R u113 (R u65 Z1720 65) 113),Z3085,(R (R Z7067 u16 16) u64 64)⟩,⟨(R Z1063 u22 22),(R u109 (R u107 Z2129 107) 109),Z3547,(R Z7654 u40 40)⟩,⟨(R u90 Z1281 90),(R u113 Z2605 113),(R (R (R Z5033 u12 12) u38 38) u60 60),(R u90 Z1281 90)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u90 Z1349 90),(R u84 Z2673 84),(R (R Z5467 u22 22) u42 42)⟩,⟨Z300,(R u78 Z1553 78),Z2876,(R Z6747 u64 64)⟩,⟨(R (R (R Z904 u20 20) u22 22) u26 26),Z1870,(R Z3210 u110 110),(R Z7323 u16 16)⟩,⟨Z1133,(R u49 Z2490 49),Z3793,(R Z7793 u64 64)⟩⟩,⟨⟨(R u1 Z44 1),Z1393,Z2734,(R Z5839 u42 42)⟩,⟨(R Z455 u77 77),(R u63 Z1587 63),Z2893,(R Z6862 u64 64)⟩,⟨(R Z988 u87 87),Z1972,Z3328,(R (R Z7386 u16 16) u40 40)⟩,⟨Z1152,(R u113 Z2517 113),Z3847,Z1152⟩⟩,⟨⟨(R u65 Z115 65),(R u90 (R u84 Z1441 84) 90),Z2783,Z6158⟩,⟨(R Z613 u108 108),Z1660,(R u90 Z2988 90),(R Z6981 u64 64)⟩,⟨(R u84 Z1031 84),(R Z2044 u111 111),Z3495,(R (R Z7556 u40 40) u64 64)⟩,⟨(R u8 Z1211 8),(R u113 Z2551 113),(R (R (R Z4960 u12 12) u22 22) u42 42),(R u8 Z1211 8)⟩⟩,⟨⟨(R u1 Z206 1),Z1507,Z2840,Z6434⟩,⟨(R (R u79 (R Z773 u77 77) 79) u111 111),Z1768,(R Z3102 u108 108),(R Z7112 u40 40)⟩,⟨Z1076,Z2201,Z3559,(R (R Z7677 u40 40) u64 64)⟩,⟨Z1306,(R u113 Z2617 113),(R (R (R Z5045 u12 12) u42 42) u62 62),Z1306⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z4 1),(R u90 Z1338 90),(R (R (R Z2652 u20 20) u36 36) u60 60),(R (R (R Z5423 u22 22) u38 38) u87 87)⟩,⟨(R u65 Z233 65),(R Z1517 u77 77),(R (R Z2864 u40 40) u64 64),(R Z6490 u64 64)⟩,⟨(R u79 Z809 79),Z1779,(R u109 Z3141 109),(R Z7146 u40 40)⟩,⟨Z1093,(R u107 Z2232 107),Z3601,(R Z7711 u64 64)⟩⟩,⟨⟨(R u65 Z32 65),(R u90 Z1355 90),(R u49 Z2694 49),(R (R (R Z5497 u22 22) u42 42) u62 62)⟩,⟨(R u8 Z354 8),Z1560,Z2881,(R Z6792 u64 64)⟩,⟨(R u90 (R u84 Z920 84) 90),(R Z1884 u108 108),(R Z3312 u127 127),(R Z7344 u16 16)⟩,⟨Z1138,(R u49 Z2502 49),Z3810,(R Z7811 u64 64)⟩⟩,⟨⟨(R u65 Z65 65),Z1401,Z2764,Z6014⟩,⟨(R u78 Z492 78),(R u79 Z1610 79),(R u113 Z2930 113),(R Z6872 u40 40)⟩,⟨(R u84 Z1020 84),Z1985,Z3378,(R Z7443 u64 64)⟩,⟨Z1157,(R u49 Z2524 49),(R (R Z4098 u12 12) u42 42),Z1157⟩⟩,⟨⟨(R u65 Z128 65),Z1466,(R u63 Z2795 63),Z6298⟩,⟨(R u78 Z711 78),Z1669,(R u107 Z3028 107),(R Z7015 u64 64)⟩,⟨(R u84 Z1036 84),Z2078,Z3506,(R Z7604 u64 64)⟩,⟨Z1242,(R u113 Z2556 113),(R Z4992 u12 12),Z1242⟩⟩⟩,⟨⟨⟨(R u1 Z12 1),(R u90 Z1342 90),(R u84 Z2663 84),(R Z5444 u22 22)⟩,⟨(R (R (R Z272 u14 14) u22 22) u38 38),(R (R (R (R Z1544 u14 14) u22 22) u26 26) u62 62),Z2869,(R Z6598 u64 64)⟩,⟨(R u49 (R u1 Z849 1) 49),(R u107 Z1815 107),Z3185,(R Z7264 u64 64)⟩,⟨Z1124,(R u107 Z2239 107),Z3633,(R Z7740 u64 64)⟩⟩,⟨⟨(R u1 Z37 1),Z1361,(R u113 Z2714 113),(R (R Z5573 u42 42) u87 87)⟩,⟨(R (R (R u8 Z377 8) u16 16) u40 40),(R u78 Z1565 78),Z2885,(R Z6828 u64 64)⟩,⟨Z936,(R u109 Z1918 109),(R Z3316 u112 112),(R (R Z7364 u16 16) u40 40)⟩,⟨Z1143,(R u113 Z2508 113),Z3817,(R Z7831 u64 64)⟩⟩,⟨⟨(R u65 Z69 65),Z1410,Z2773,Z6082⟩,⟨(R u90 (R u78 Z504 78) 90),Z1627,(R (R (R Z2971 u26 26) u42 42) u62 62),(R Z6900 u64 64)⟩,⟨(R u84 Z1024 84),(R Z1994 u110 110),Z3412,(R (R Z7478 u40 40) u64 64)⟩,⟨Z1161,(R u49 Z2528 49),(R (R Z4337 u22 22) u38 38),Z1161⟩⟩,⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z1477,Z2816,Z6406⟩,⟨(R (R u78 (R Z721 u77 77) 78) u110 110),Z1677,(R u107 Z3045 107),(R Z7030 u64 64)⟩,⟨(R u84 Z1040 84),(R (R Z2099 u72 72) u112 112),Z3525,(R Z7632 u64 64)⟩,⟨(R Z1276 u26 26),(R u49 Z2579 49),(R (R Z5019 u12 12) u62 62),(R Z1276 u26 26)⟩⟩⟩,⟨⟨⟨(R u65 Z20 65),(R u90 Z1346 90),(R u84 Z2669 84),(R Z5460 u22 22)⟩,⟨(R u78 Z291 78),(R u90 Z1550 90),Z2873,(R Z6725 u40 40)⟩,⟨(R u113 (R u65 Z875 65) 113),Z1864,(R Z3207 u110 110),(R (R Z7301 u16 16) u40 40)⟩,⟨Z1128,(R u109 Z2323 109),Z3756,(R Z7781 u64 64)⟩⟩,⟨⟨(R u1 Z41 1),Z1387,(R u113 Z2725 113),(R (R (R Z5814 u36 36) u60 60) u62 62)⟩,⟨(R u65 Z434 65),Z1577,Z2890,(R Z6850 u40 40)⟩,⟨(R Z960 u20 20),(R u109 Z1931 109),Z3322,(R (R Z7383 u16 16) u40 40)⟩,⟨Z1149,(R u113 Z2514 113),Z3832,(R Z7845 u64 64)⟩⟩,⟨⟨(R u1 Z89 1),(R (R (R Z1435 u20 20) u26 26) u60 60),Z2780,Z6118⟩,⟨(R u107 (R u79 Z556 79) 107),Z1656,Z2984,(R Z6958 u64 64)⟩,⟨(R u84 Z1028 84),Z2026,Z3489,(R Z7511 u64 64)⟩,⟨Z1166,(R u49 Z2532 49),(R (R (R Z4952 u12 12) u22 22) u87 87),Z1166⟩⟩,⟨⟨Z194,Z1499,(R (R Z2837 u87 87) u127 127),Z6422⟩,⟨(R u79 Z758 79),(R u113 (R u65 Z1723 65) 113),Z3089,(R Z7081 u64 64)⟩,⟨(R Z1064 u22 22),(R u109 (R u107 Z2139 107) 109),Z3553,(R Z7659 u64 64)⟩,⟨(R u90 Z1286 90),(R u113 Z2612 113),(R (R (R Z5034 u12 12) u38 38) u62 62),(R u90 Z1286 90)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u90 Z1350 90),(R u84 Z2674 84),(R Z5469 u22 22)⟩,⟨(R Z326 u15 15),(R u78 Z1555 78),Z2877,(R Z6758 u40 40)⟩,⟨(R (R (R Z905 u20 20) u22 22) u26 26),Z1875,Z3301,(R Z7324 u16 16)⟩,⟨Z1134,(R u49 Z2491 49),Z3794,(R Z7795 u64 64)⟩⟩,⟨⟨(R u1 Z45 1),Z1397,(R (R Z2756 u22 22) u62 62),Z5978⟩,⟨Z459,(R u63 Z1590 63),(R u49 Z2902 49),(R Z6863 u40 40)⟩,⟨(R u84 Z1016 84),Z1975,Z3351,(R (R (R Z7387 u16 16) u40 40) u64 64)⟩,⟨Z1153,(R u113 Z2519 113),Z3848,Z1153⟩⟩,⟨⟨(R u65 Z116 65),(R u84 Z1448 84),Z2784,(R Z6166 u64 64)⟩,⟨(R Z614 u108 108),Z1661,Z2989,(R Z6991 u64 64)⟩,⟨(R u84 Z1032 84),(R Z2046 u111 111),Z3496,(R Z7560 u64 64)⟩,⟨(R u8 Z1221 8),(R u113 Z2552 113),(R (R (R Z4963 u12 12) u22 22) u60 60),(R u8 Z1221 8)⟩⟩,⟨⟨(R u65 Z221 65),Z1510,Z2841,Z6438⟩,⟨(R (R u79 (R Z774 u77 77) 79) u111 111),Z1769,(R Z3103 u108 108),(R Z7117 u64 64)⟩,⟨Z1077,(R (R Z2202 u108 108) u110 110),Z3581,(R Z7681 u64 64)⟩,⟨(R u90 Z1334 90),Z2626,(R (R Z5052 u12 12) u62 62),(R u90 Z1334 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u90 Z1339 90),(R (R (R Z2653 u20 20) u36 36) u60 60),(R (R (R Z5425 u22 22) u42 42) u87 87)⟩,⟨(R u65 Z239 65),Z1519,(R (R Z2865 u40 40) u64 64),(R Z6510 u40 40)⟩,⟨(R u78 Z815 78),Z1780,(R u109 Z3150 109),(R Z7151 u64 64)⟩,⟨(R Z1094 u87 87),(R u107 Z2233 107),Z3602,(R Z7717 u64 64)⟩⟩,⟨⟨(R u65 Z34 65),(R u90 Z1358 90),(R u113 Z2708 113),(R Z5532 u87 87)⟩,⟨(R u8 Z356 8),(R u90 (R u78 Z1562 78) 90),Z2882,(R Z6800 u40 40)⟩,⟨(R u90 (R u84 Z923 84) 90),(R Z1887 u108 108),(R (R Z3313 u112 112) u127 127),(R Z7345 u16 16)⟩,⟨Z1139,(R u49 Z2505 49),Z3811,(R Z7816 u64 64)⟩⟩,⟨⟨(R u65 Z66 65),Z1404,Z2769,Z6018⟩,⟨(R u90 (R u78 Z497 78) 90),(R (R Z1620 u87 87) u127 127),(R u113 Z2934 113),(R (R Z6873 u40 40) u64 64)⟩,⟨(R u84 Z1021 84),Z1988,Z3380,(R Z7460 u64 64)⟩,⟨Z1158,(R u49 Z2525 49),(R (R Z4100 u12 12) u42 42),Z1158⟩⟩,⟨⟨(R u65 Z130 65),Z1467,(R u63 Z2796 63),(R Z6346 u64 64)⟩,⟨(R u78 Z714 78),Z1671,(R u107 Z3033 107),Z7019⟩,⟨(R u84 Z1037 84),Z2081,Z3517,(R Z7611 u64 64)⟩,⟨(R u84 Z1245 84),(R u113 Z2558 113),(R (R Z5006 u12 12) u42 42),(R u84 Z1245 84)⟩⟩⟩,⟨⟨⟨(R u1 Z14 1),(R u90 Z1343 90),(R u84 Z2664 84),(R (R Z5446 u22 22) u38 38)⟩,⟨(R u78 Z281 78),(R (R (R (R Z1545 u14 14) u22 22) u26 26) u62 62),Z2870,(R Z6606 u40 40)⟩,⟨(R u49 (R u1 Z850 1) 49),(R u107 Z1818 107),Z3186,(R Z7286 u64 64)⟩,⟨Z1125,(R u107 Z2240 107),Z3635,(R Z7747 u64 64)⟩⟩,⟨⟨(R u1 Z38 1),Z1362,(R u113 Z2718 113),Z5653⟩,⟨(R (R (R u8 Z378 8) u16 16) u40 40),Z1572,Z2886,(R Z6833 u40 40)⟩,⟨(R Z957 u20 20),(R u109 Z1924 109),Z3318,(R (R Z7369 u16 16) u64 64)⟩,⟨Z1145,(R u113 Z2510 113),Z3818,(R (R Z7836 u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z70 65),Z1411,Z2775,Z6086⟩,⟨(R u90 Z505 90),Z1630,(R (R (R (R Z2972 u26 26) u42 42) u60 60) u62 62),(R (R Z6926 u16 16) u40 40)⟩,⟨(R u84 Z1025 84),(R Z1995 u110 110),Z3417,(R Z7482 u64 64)⟩,⟨Z1163,(R u49 Z2529 49),(R (R Z4338 u22 22) u38 38),Z1163⟩⟩,⟨⟨(R u84 Z177 84),Z1493,(R Z2834 u127 127),Z6410⟩,⟨(R (R u78 (R Z722 u77 77) 78) u110 110),(R u49 (R u1 Z1688 1) 49),(R Z3047 u127 127),(R Z7035 u64 64)⟩,⟨(R u84 Z1041 84),(R (R Z2100 u72 72) u112 112),Z3545,(R Z7642 u64 64)⟩,⟨(R Z1278 u26 26),(R u49 Z2588 49),(R (R (R Z5023 u12 12) u36 36) u42 42),(R Z1278 u26 26)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u90 Z1347 90),Z2671,(R (R Z5464 u22 22) u36 36)⟩,⟨(R u78 Z293 78),(R u90 (R u78 Z1551 78) 90),Z2874,(R Z6730 u64 64)⟩,⟨(R u113 (R u65 Z876 65) 113),Z1867,(R Z3208 u110 110),(R (R Z7314 u16 16) u40 40)⟩,⟨Z1131,(R u109 Z2325 109),Z3765,(R (R Z7786 u40 40) u64 64)⟩⟩,⟨⟨(R u1 Z42 1),Z1388,(R u113 Z2726 113),(R (R (R Z5825 u38 38) u42 42) u60 60)⟩,⟨(R u65 Z440 65),(R u63 Z1581 63),Z2891,(R Z6855 u64 64)⟩,⟨Z962,Z1939,Z3324,(R (R Z7384 u16 16) u40 40)⟩,⟨Z1150,(R u113 Z2515 113),Z3842,(R Z7847 u64 64)⟩⟩,⟨⟨(R u1 Z91 1),(R (R (R (R Z1437 u12 12) u20 20) u26 26) u60 60),Z2781,Z6150⟩,⟨(R u107 (R u79 Z557 79) 107),Z1658,(R u90 Z2985 90),(R Z6965 u40 40)⟩,⟨(R u84 Z1029 84),Z2032,Z3491,(R Z7521 u64 64)⟩,⟨Z1167,(R u113 Z2549 113),(R (R Z4954 u12 12) u22 22),Z1167⟩⟩,⟨⟨(R u1 Z195 1),Z1503,(R (R Z2838 u87 87) u127 127),(R Z6426 u40 40)⟩,⟨(R u79 Z767 79),(R (R Z1755 u36 36) u42 42),Z3096,(R Z7089 u40 40)⟩,⟨(R Z1065 u22 22),(R u109 (R u107 Z2140 107) 109),Z3555,(R Z7666 u64 64)⟩,⟨(R u90 Z1287 90),(R u113 Z2614 113),(R (R Z5043 u12 12) u42 42),(R u90 Z1287 90)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u90 Z1351 90),Z2681,(R (R Z5481 u22 22) u38 38)⟩,⟨(R u79 Z341 79),(R u90 Z1556 90),Z2878,(R (R Z6773 u16 16) u40 40)⟩,⟨(R (R Z906 u20 20) u22 22),Z1876,Z3303,(R (R Z7326 u16 16) u40 40)⟩,⟨Z1135,(R u49 Z2495 49),Z3795,(R Z7796 u64 64)⟩⟩,⟨⟨(R u65 Z62 65),Z1398,(R (R Z2757 u22 22) u38 38),Z5998⟩,⟨(R (R (R Z484 u14 14) u26 26) u42 42),Z1599,(R u113 Z2921 113),(R Z6869 u40 40)⟩,⟨(R u84 Z1017 84),Z1979,Z3357,(R Z7410 u64 64)⟩,⟨Z1154,(R u113 Z2521 113),Z3854,Z1154⟩⟩,⟨⟨(R u65 Z117 65),(R u90 (R u84 Z1450 84) 90),Z2785,Z6182⟩,⟨(R Z615 u108 108),Z1665,(R u90 Z2990 90),(R Z7003 u40 40)⟩,⟨(R u84 Z1033 84),(R Z2047 u111 111),Z3498,(R Z7565 u64 64)⟩,⟨(R (R Z1223 u20 20) u22 22),(R u113 Z2553 113),(R (R (R Z4964 u12 12) u22 22) u62 62),(R (R Z1223 u20 20) u22 22)⟩⟩,⟨⟨(R u65 Z226 65),(R Z1513 u77 77),Z2844,Z6442⟩,⟨(R (R u79 (R Z776 u77 77) 79) u111 111),Z1771,(R Z3104 u108 108),(R Z7127 u64 64)⟩,⟨(R Z1089 u87 87),(R (R Z2203 u108 108) u110 110),Z3582,(R Z7684 u64 64)⟩,⟨(R u90 Z1335 90),Z2628,(R (R Z5419 u22 22) u87 87),(R u90 Z1335 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u90 Z1340 90),(R (R (R Z2654 u20 20) u36 36) u60 60),(R (R Z5427 u22 22) u87 87)⟩,⟨(R Z244 u77 77),(R (R (R Z1540 u14 14) u22 22) u26 26),Z2867,(R Z6530 u64 64)⟩,⟨(R u49 (R u1 Z840 1) 49),Z1781,(R u109 Z3151 109),(R Z7160 u40 40)⟩,⟨Z1122,(R u107 Z2234 107),Z3613,(R (R Z7722 u40 40) u64 64)⟩⟩,⟨⟨Z35,(R u90 Z1359 90),(R u113 Z2712 113),(R Z5544 u87 87)⟩,⟨(R u8 Z359 8),(R u90 Z1563 90),Z2883,(R Z6812 u40 40)⟩,⟨(R u90 (R u84 Z924 84) 90),(R Z1888 u108 108),(R (R Z3314 u112 112) u127 127),(R (R Z7347 u16 16) u40 40)⟩,⟨Z1140,(R u113 Z2506 113),Z3813,(R Z7817 u64 64)⟩⟩,⟨⟨(R u65 Z67 65),Z1408,Z2770,(R Z6026 u64 64)⟩,⟨(R u78 Z498 78),Z1625,(R u113 Z2937 113),(R Z6882 u64 64)⟩,⟨(R u84 Z1022 84),(R Z1991 u110 110),Z3382,(R Z7467 u64 64)⟩,⟨Z1159,(R u49 Z2526 49),(R (R Z4116 u12 12) u62 62),Z1159⟩⟩,⟨⟨Z139,Z1468,(R u63 Z2807 63),Z6350⟩,⟨(R u78 (R Z718 u77 77) 78),Z1672,(R u107 Z3035 107),(R Z7024 u40 40)⟩,⟨(R u84 Z1038 84),Z2087,Z3519,(R Z7617 u64 64)⟩,⟨(R (R Z1251 u72 72) u87 87),Z2575,(R (R Z5009 u12 12) u60 60),(R (R Z1251 u72 72) u87 87)⟩⟩⟩,⟨⟨⟨(R u1 Z18 1),(R u90 Z1344 90),Z2666,(R (R Z5451 u22 22) u60 60)⟩,⟨(R u78 Z282 78),(R u90 Z1546 90),Z2871,(R Z6626 u64 64)⟩,⟨(R u113 (R u65 Z866 65) 113),(R u107 Z1827 107),Z3189,(R Z7289 u64 64)⟩,⟨Z1126,(R (R (R u107 Z2241 107) u108 108) u111 111),Z3639,(R (R Z7758 u40 40) u64 64)⟩⟩,⟨⟨(R u1 Z39 1),Z1365,(R u113 Z2719 113),(R Z5670 u62 62)⟩,⟨Z406,Z1574,Z2888,(R Z6838 u64 64)⟩,⟨(R Z958 u20 20),(R u109 Z1925 109),Z3319,(R (R Z7371 u16 16) u40 40)⟩,⟨Z1146,(R u113 Z2511 113),Z3823,(R (R Z7839 u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z71 65),Z1413,Z2776,Z6090⟩,⟨(R u107 (R u79 Z545 79) 107),Z1636,Z2973,(R Z6945 u64 64)⟩,⟨(R u84 Z1026 84),Z1996,Z3418,(R Z7485 u64 64)⟩,⟨Z1164,(R u49 Z2530 49),(R Z4355 u22 22),Z1164⟩⟩,⟨⟨(R u84 Z187 84),Z1494,(R (R Z2835 u87 87) u127 127),Z6414⟩,⟨(R u79 Z755 79),(R u113 (R u65 Z1714 65) 113),Z3079,(R (R Z7062 u16 16) u40 40)⟩,⟨Z1057,(R (R Z2101 u72 72) u112 112),Z3546,Z7652⟩,⟨(R Z1279 u26 26),(R u113 Z2602 113),(R (R (R Z5030 u12 12) u38 38) u42 42),(R Z1279 u26 26)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u90 Z1348 90),(R u84 Z2672 84),(R (R Z5465 u22 22) u38 38)⟩,⟨(R Z296 u72 72),(R u90 Z1552 90),Z2875,(R Z6742 u40 40)⟩,⟨Z883,Z1869,(R Z3209 u110 110),(R Z7321 u16 16)⟩,⟨Z1132,(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u111 111),Z3771,(R Z7790 u64 64)⟩⟩,⟨⟨(R u1 Z43 1),Z1390,Z2731,(R (R (R Z5835 u38 38) u60 60) u62 62)⟩,⟨(R u65 Z446 65),Z1583,Z2892,(R Z6857 u40 40)⟩,⟨(R u84 Z971 84),Z1970,Z3326,(R (R Z7385 u16 16) u40 40)⟩,⟨Z1151,(R u113 Z2516 113),Z3843,(R Z7850 u64 64)⟩⟩,⟨⟨(R u1 Z100 1),(R (R (R (R Z1439 u12 12) u20 20) u26 26) u60 60),Z2782,Z6154⟩,⟨Z608,Z1659,(R u90 Z2987 90),(R Z6976 u40 40)⟩,⟨(R u84 Z1030 84),Z2038,Z3493,(R Z7538 u64 64)⟩,⟨Z1201,(R u113 Z2550 113),(R (R Z4956 u12 12) u22 22),Z1201⟩⟩,⟨⟨(R u1 Z200 1),Z1505,(R (R Z2839 u87 87) u127 127),Z6430⟩,⟨(R (R u79 (R Z772 u77 77) 79) u111 111),(R (R Z1756 u38 38) u42 42),Z3100,(R Z7101 u40 40)⟩,⟨(R Z1067 u22 22),(R u109 (R u107 Z2141 107) 109),Z3557,(R Z7672 u64 64)⟩,⟨(R u90 Z1290 90),(R u113 Z2616 113),(R (R (R Z5044 u12 12) u42 42) u60 60),(R u90 Z1290 90)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u90 Z1353 90),(R u49 Z2682 49),(R (R Z5484 u22 22) u38 38)⟩,⟨(R u79 Z344 79),(R u90 (R u78 Z1557 78) 90),Z2879,(R (R Z6778 u16 16) u64 64)⟩,⟨(R (R Z907 u20 20) u26 26),Z1879,Z3308,(R (R Z7337 u16 16) u40 40)⟩,⟨Z1136,(R u49 Z2496 49),Z3799,(R Z7802 u64 64)⟩⟩,⟨⟨(R u65 Z63 65),Z1399,(R (R (R Z2759 u22 22) u38 38) u62 62),(R Z6006 u40 40)⟩,⟨(R (R (R (R Z485 u12 12) u14 14) u26 26) u42 42),(R u79 Z1601 79),(R u113 Z2924 113),(R Z6870 u40 40)⟩,⟨(R u84 Z1018 84),Z1981,Z3372,(R Z7422 u64 64)⟩,⟨Z1155,Z2522,Z3866,Z1155⟩⟩,⟨⟨(R u65 Z126 65),(R u90 (R u84 Z1454 84) 90),Z2786,(R Z6242 u16 16)⟩,⟨(R u78 Z708 78),Z1666,(R u90 Z2991 90),(R Z7008 u64 64)⟩,⟨(R u84 Z1034 84),(R Z2048 u111 111),Z3500,(R Z7587 u64 64)⟩,⟨(R u84 Z1238 84),(R u113 Z2554 113),(R (R Z4967 u12 12) u87 87),(R u84 Z1238 84)⟩⟩,⟨⟨(R u65 Z227 65),(R Z1515 u77 77),Z2847,(R Z6446 u64 64)⟩,⟨(R u79 (R u78 Z804 78) 79),Z1772,(R u109 Z3137 109),(R Z7139 u40 40)⟩,⟨(R Z1090 u87 87),(R (R Z2204 u108 108) u110 110),Z3585,(R Z7686 u64 64)⟩,⟨(R u90 Z1336 90),(R (R Z2650 u20 20) u60 60),(R (R Z5420 u22 22) u87 87),(R u90 Z1336 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16621 ok16621)
