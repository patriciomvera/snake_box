import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s25190 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 12389920552984) (lf 3589) (lf 3589)) (node (lf 14642600491) (lf 28479367244) (lf 14642600491) (lf 14642600491)) (node (lf 11758050531118094) (lf 11700577260552) (lf 11758050531118094) (lf 11758050531118094)) (lf 34290392767)) (node (node (lf 71179) (lf 22573764636) (lf 71179) (lf 71179)) (node (lf 12531150963858) (lf 15350786721804) (lf 12531150963858) (lf 12531150963858)) (node (lf 42571) (lf 6626088460504078) (lf 42571) (lf 42571)) (lf 197939)) (node (node (lf 48049811) (lf 17063668138014) (lf 48049811) (lf 48049811)) (node (lf 16255315509) (lf 31999213678) (lf 16255315509) (lf 16255315509)) (node (lf 62245573) (lf 12942120613930) (lf 62245573) (lf 62245573)) (lf 213345)) (node (node (lf 24337795717) (lf 25817022516) (lf 24337795717) (lf 24337795717)) (node (lf 17062194719) (lf 31730751536) (lf 17062194719) (lf 17062194719)) (node (lf 30729779) (lf 6626916315456550) (lf 30729779) (lf 30729779)) (lf 51167260))) (node (node (node (lf 83603) (lf 6415395885439000) (lf 83603) (lf 83603)) (node (lf 14645746189) (lf 34146942036) (lf 14645746189) (lf 14645746189)) (node (lf 6128983214411523092) (lf 11703822603276) (lf 6128983214411523092) (lf 6128983214411523092)) (lf 206083)) (node (node (lf 9434640312965636) (lf 47737884) (lf 9434640312965636) (lf 9434640312965636)) (node (lf 8202250789) (lf 29967806478) (lf 8202250789) (lf 8202250789)) (node (lf 25475613) (lf 8386956345506830) (lf 25475613) (lf 25475613)) (lf 210235)) (node (node (lf 7610840062175368) (lf 24471694376) (lf 7610840062175368) (lf 7610840062175368)) (node (lf 16255308313) (lf 16246159497252) (lf 16255308313) (lf 16255308313)) (node (lf 119401) (lf 23932727346) (lf 119401) (lf 119401)) (lf 200045)) (node (node (lf 12529537205382) (lf 17066889344054) (lf 12529537205382) (lf 12529537205382)) (node (lf 17071665) (lf 31197024312) (lf 17071665) (lf 17071665)) (node (lf 33484548789) (lf 16790399770666) (lf 33484548789) (lf 33484548789)) (lf 26216534056))) (node (node (node (lf 43324037) (lf 24467500056) (lf 43324037) (lf 43324037)) (node (lf 12867111) (lf 15347295998984) (lf 12867111) (lf 12867111)) (node (lf 6165082517612825622) (lf 6907838048785420) (lf 6165082517612825622) (lf 6165082517612825622)) (lf 205077)) (node (node (lf 72329) (lf 33317503004) (lf 72329) (lf 72329)) (node (lf 32930883221) (lf 15346762271764) (lf 32930883221) (lf 32930883221)) (node (lf 58983) (lf 6274520420209684) (lf 58983) (lf 58983)) (lf 202053)) (node (node (lf 10069198377858070) (lf 22573783080) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 8202775085) (lf 14526159816742) (lf 8202775085) (lf 8202775085)) (node (lf 120427) (lf 11429457447972) (lf 120427) (lf 120427)) (lf 215971)) (node (node (lf 7663276581) (lf 14594320924730) (lf 7663276581) (lf 7663276581)) (node (lf 104131) (lf 16247776925758) (lf 104131) (lf 104131)) (node (lf 65400551) (lf 12943168136240) (lf 65400551) (lf 65400551)) (lf 47793718))) (node (node (node (lf 43855495) (lf 14588955371544) (lf 43855495) (lf 43855495)) (node (lf 29117967) (lf 16385201724424) (lf 29117967) (lf 29117967)) (node (lf 31765077) (lf 6697968765270028) (lf 31765077) (lf 31765077)) (lf 220447)) (node (node (lf 24333593221) (lf 8949358694788126) (lf 24333593221) (lf 24333593221)) (node (lf 5588619561984091174) (lf 16383594257428) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 117349) (lf 22053675044) (lf 117349) (lf 117349)) (lf 212309)) (node (node (lf 20003) (lf 45118508) (lf 20003) (lf 20003)) (node (lf 8740697631) (lf 14526160865322) (lf 8740697631) (lf 8740697631)) (node (lf 12814616116631596) (lf 12941289091108) (lf 12814616116631596) (lf 12814616116631596)) (lf 13426107645976)) (node (node (lf 15965644998792) (lf 50368576) (lf 15965644998792) (lf 15965644998792)) (node (lf 9816541705) (lf 16799286225004) (lf 9816541705) (lf 9816541705)) (node (lf 17144231350488) (lf 16791473516594) (lf 17144231350488) (lf 17144231350488)) (lf 99916)))) (node (node (node (node (lf 4650039322884967428) (lf 20426274840) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 8199099917) (lf 17488066179148) (lf 8199099917) (lf 8199099917)) (node (lf 108115) (lf 15961199501320) (lf 108115) (lf 108115)) (lf 17556546632894)) (node (node (lf 37558923) (lf 12530044393500) (lf 37558923) (lf 37558923)) (node (lf 16654588003474) (lf 14519711049742) (lf 16654588003474) (lf 16654588003474)) (node (lf 63003) (lf 8385581955961870) (lf 63003) (lf 63003)) (lf 208179)) (node (node (lf 6414433838244998) (lf 34132786206) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 7664849433) (lf 14522669618212) (lf 7664849433) (lf 7664849433)) (node (lf 60132005) (lf 16240655521834) (lf 60132005) (lf 60132005)) (lf 220075)) (node (node (lf 6345029317903492) (lf 47225908) (lf 6345029317903492) (lf 6345029317903492)) (node (lf 34276212383) (lf 32807643184) (lf 34276212383) (lf 34276212383)) (node (lf 65922739) (lf 6909078489036838) (lf 65922739) (lf 65922739)) (lf 13422887981086))) (node (node (node (lf 3412485) (lf 8737564460603416) (lf 3412485) (lf 3412485)) (node (lf 25412589197) (lf 34156379256) (lf 25412589197) (lf 25412589197)) (node (lf 32939281045) (lf 11288797267980) (lf 32939281045) (lf 32939281045)) (lf 222127)) (node (node (lf 73231) (lf 25788710940) (lf 73231) (lf 73231)) (node (lf 15718443557) (lf 15349981936654) (lf 15718443557) (lf 15718443557)) (node (lf 113364) (lf 12253580518420) (lf 113364) (lf 113364)) (lf 220475)) (node (node (lf 14864921995400) (lf 17477328729128) (lf 14864921995400) (lf 14864921995400)) (node (lf 5624718865319612440) (lf 16795915315236) (lf 5624718865319612440) (lf 5624718865319612440)) (node (lf 12673603213496360) (lf 16791485081650) (lf 12673603213496360) (lf 12673603213496360)) (lf 209261)) (node (node (lf 15829951136902) (lf 47747126) (lf 15829951136902) (lf 15829951136902)) (node (lf 17068593) (lf 32804497464) (lf 17068593) (lf 17068593)) (node (lf 17075377121460) (lf 16240641863722) (lf 17075377121460) (lf 17075377121460)) (lf 17480963652648))) (node (node (node (lf 51714693) (lf 39875608) (lf 51714693) (lf 51714693)) (node (lf 16540199) (lf 28355620872) (lf 16540199) (lf 16540199)) (node (lf 126681) (lf 8596687921632268) (lf 126681) (lf 126681)) (lf 214297)) (node (node (lf 13380115) (lf 66649116) (lf 13380115) (lf 13380115)) (node (lf 32930876053) (lf 29969375252) (lf 32930876053) (lf 32930876053)) (node (lf 6381115388755739682) (lf 19878928404) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 211273)) (node (node (lf 25677872783) (lf 17477328739368) (lf 25677872783) (lf 25677872783)) (node (lf 8740166173) (lf 16247770634278) (lf 8740166173) (lf 8740166173)) (node (lf 62773995) (lf 11704335356964) (lf 62773995) (lf 62773995)) (lf 213919)) (node (node (lf 14107824677) (lf 36922) (lf 14107824677) (lf 14107824677)) (node (lf 13578310213) (lf 16246167885892) (lf 13578310213) (lf 13578310213)) (node (lf 66973415) (lf 31703724080) (lf 66973415) (lf 66973415)) (lf 83514))) (node (node (node (lf 9808646663) (lf 17475181264920) (lf 9808646663) (lf 9808646663)) (node (lf 17064489) (lf 29972568076) (lf 17064489) (lf 17064489)) (node (lf 25473561) (lf 8386818638116876) (lf 25473561) (lf 25473561)) (lf 204069)) (node (node (lf 14588969297028) (lf 41448478) (lf 14588969297028) (lf 14588969297028)) (node (lf 24608853655) (lf 28363538470) (lf 24608853655) (lf 24608853655)) (node (lf 27576869) (lf 15964972306468) (lf 27576869) (lf 27576869)) (lf 221525)) (node (node (lf 85667) (lf 17065547175980) (lf 85667) (lf 85667)) (node (lf 17062723127) (lf 16383600024618) (lf 17062723127) (lf 17062723127)) (node (lf 62245549) (lf 8175715625236516) (lf 62245549) (lf 62245549)) (lf 42807320)) (node (node (lf 15489579) (lf 50371648) (lf 15489579) (lf 15489579)) (node (lf 11546531175368712) (lf 6624300948789256) (lf 11546531175368712) (lf 11546531175368712)) (node (lf 33484820696) (lf 13081949796408) (lf 33484820696) (lf 33484820696)) (lf 55658068)))) (node (node (node (node (lf 83589) (lf 21246262296) (lf 83589) (lf 83589)) (node (lf 6588484109) (lf 49230) (lf 6588484109) (lf 6588484109)) (node (lf 108227) (lf 8175711867140104) (lf 108227) (lf 108227)) (lf 33342017)) (node (node (lf 53288587) (lf 17065547159580) (lf 53288587) (lf 53288587)) (node (lf 7664330261) (lf 15346492262414) (lf 7664330261) (lf 7664330261)) (node (lf 128735) (lf 6626913094231054) (lf 128735) (lf 128735)) (lf 214327)) (node (node (lf 9855475836790792) (lf 12392079583272) (lf 9855475836790792) (lf 9855475836790792)) (node (lf 8739121689) (lf 28362960932) (lf 8739121689) (lf 8739121689)) (node (lf 29150759) (lf 41971760) (lf 29150759) (lf 29150759)) (lf 202083)) (node (node (lf 8034429470852228) (lf 47235124) (lf 8034429470852228) (lf 8034429470852228)) (node (lf 34141732510) (lf 16246163167282) (lf 34141732510) (lf 34141732510)) (node (lf 13096848487663668) (lf 8386959566732326) (lf 13096848487663668) (lf 13096848487663668)) (lf 14594742986782))) (node (node (node (lf 5511685) (lf 12389926856728) (lf 5511685) (lf 5511685)) (node (lf 31859235493) (lf 15343537888264) (lf 31859235493) (lf 31859235493)) (node (lf 8599858840176788) (lf 5992769489751052) (lf 8599858840176788) (lf 8599858840176788)) (lf 206089)) (node (node (lf 21243958406) (lf 25204764) (lf 21243958406) (lf 21243958406)) (node (lf 15719492117) (lf 16246153730062) (lf 15719492117) (lf 15719492117)) (node (lf 48671) (lf 16789066016788) (lf 48671) (lf 48671)) (lf 211265)) (node (node (lf 41760403) (lf 13216713310248) (lf 41760403) (lf 41760403)) (node (lf 5660817894048293930) (lf 29974093862) (lf 5660817894048293930) (lf 5660817894048293930)) (node (lf 65393383) (lf 31985818680) (lf 65393383) (lf 65393383)) (lf 200053)) (node (node (lf 5513169417) (lf 28501911606) (lf 5513169417) (lf 5513169417)) (node (lf 25953925280) (lf 15972898492476) (lf 25953925280) (lf 25953925280)) (node (lf 126583) (lf 8316453919946794) (lf 126583) (lf 126583)) (lf 13424772803636))) (node (node (node (lf 69127) (lf 25809682456) (lf 69127) (lf 69127)) (node (lf 29130289) (lf 14525346642952) (lf 29130289) (lf 29130289)) (node (lf 108183) (lf 13075507339276) (lf 108183) (lf 108183)) (lf 215325)) (node (node (lf 7121154581) (lf 22590017566) (lf 7121154581) (lf 7121154581)) (node (lf 16791892478100) (lf 29969379348) (lf 16791892478100) (lf 16791892478100)) (node (lf 117443) (lf 6697282644239380) (lf 117443) (lf 117443)) (lf 221513)) (node (node (lf 7824008820894862) (lf 17477328748584) (lf 7824008820894862) (lf 7824008820894862)) (node (lf 11122667827517468) (lf 28364529706) (lf 11122667827517468) (lf 11122667827517468)) (node (lf 65920747) (lf 22026412068) (lf 65920747) (lf 65920747)) (lf 215423)) (node (node (lf 14105727497) (lf 55617594) (lf 14105727497) (lf 14105727497)) (node (lf 30657317570) (lf 16248990390376) (lf 30657317570) (lf 30657317570)) (node (lf 127609) (lf 15968178829360) (lf 127609) (lf 127609)) (lf 17068653080640))) (node (node (node (lf 9293627408781830) (lf 21231582236) (lf 9293627408781830) (lf 9293627408781830)) (node (lf 7933290003) (lf 15347297047564) (lf 7933290003) (lf 7933290003)) (node (lf 65385173) (lf 11428945218574) (lf 65385173) (lf 65385173)) (lf 202023)) (node (node (lf 77335) (lf 25811255326) (lf 77335) (lf 77335)) (node (lf 16930540709030) (lf 58540080) (lf 16930540709030) (lf 16930540709030)) (node (lf 30722629) (lf 22322110502) (lf 30722629) (lf 30722629)) (lf 217431)) (node (node (lf 5262036981152760836) (lf 8740315924047916) (lf 5262036981152760836) (lf 5262036981152760836)) (node (lf 16545335) (lf 28366627888) (lf 16545335) (lf 16545335)) (node (lf 66969323) (lf 8316590553594916) (lf 66969323) (lf 66969323)) (lf 26216517660)) (node (node (lf 31452124834) (lf 50380864) (lf 31452124834) (lf 31452124834)) (node (lf 20748875) (lf 12253577372680) (lf 20748875) (lf 20748875)) (node (lf 66975475) (lf 16380497262648) (lf 66975475) (lf 66975475)) (lf 65095288)))) (node (node (node (node (lf 83591) (lf 11565293129752) (lf 83591) (lf 83591)) (node (lf 14642600461) (lf 66649166) (lf 14642600461) (lf 14642600461)) (node (lf 15727897157) (lf 5991532539160588) (lf 15727897157) (lf 15727897157)) (lf 201987)) (node (node (lf 72205) (lf 17066620905500) (lf 72205) (lf 72205)) (node (lf 15719492147) (lf 15347297571854) (lf 15719492147) (lf 15719492147)) (node (lf 128667) (lf 6909075267811342) (lf 128667) (lf 128667)) (lf 202041)) (node (node (lf 9857679021582344) (lf 6767928951204904) (lf 9857679021582344) (lf 9857679021582344)) (node (lf 16255314457) (lf 14526159292452) (lf 16255314457) (lf 16255314457)) (node (lf 62770855) (lf 31180509232) (lf 62770855) (lf 62770855)) (lf 202089)) (node (node (lf 24606232199) (lf 13218583966774) (lf 24606232199) (lf 24606232199)) (node (lf 8740698681) (lf 29979867192) (lf 8740698681) (lf 8740698681)) (node (lf 33484564149) (lf 13079533871146) (lf 33484564149) (lf 33484564149)) (lf 51199006))) (node (node (node (lf 18098693) (lf 24199063576) (lf 18098693) (lf 18098693)) (node (lf 16243074880676) (lf 15346490689544) (lf 16243074880676) (lf 16243074880676)) (node (lf 42567) (lf 6274519346467852) (lf 42567) (lf 42567)) (lf 206093)) (node (node (lf 42278537) (lf 25205788) (lf 42278537) (lf 42278537)) (node (lf 25414690453) (lf 16797520160782) (lf 25414690453) (lf 25414690453)) (node (lf 52837) (lf 8596276678510612) (lf 52837) (lf 52837)) (lf 220481)) (node (node (lf 9998691925767188) (lf 22573781032) (lf 9998691925767188) (lf 9998691925767188)) (node (lf 96829) (lf 14525086070822) (lf 96829) (lf 96829)) (node (lf 61196969) (lf 16243071440956) (lf 61196969) (lf 61196969)) (lf 209269)) (node (node (lf 14105727527) (lf 33333768246) (lf 14105727527) (lf 14105727527)) (node (lf 99907) (lf 16385215355964) (lf 99907) (lf 99907)) (node (lf 33353271) (lf 8316591358901290) (lf 33353271) (lf 33353271)) (lf 17480966798388))) (node (node (node (lf 37556871) (lf 20426299416) (lf 37556871) (lf 37556871)) (node (lf 29120039) (lf 15972884860936) (lf 29120039) (lf 29120039)) (node (lf 126615) (lf 16374054805516) (lf 126615) (lf 126615)) (lf 213279)) (node (node (lf 4973805503337735172) (lf 24200636446) (lf 4973805503337735172) (lf 4973805503337735172)) (node (lf 7664854567) (lf 14526155098132) (lf 7664854567) (lf 7664854567)) (node (lf 124651) (lf 6909076073117716) (lf 124651) (lf 124651)) (lf 216399)) (node (node (lf 50676383) (lf 12530045447212) (lf 50676383) (lf 50676383)) (node (lf 49637548) (lf 29975146538) (lf 49637548) (lf 49637548)) (node (lf 61707947) (lf 16239836553252) (lf 61707947) (lf 61707947)) (lf 13421544225816)) (node (node (lf 31317118601) (lf 65073210) (lf 31317118601) (lf 31317118601)) (node (lf 15696546595972) (lf 16798746208360) (lf 15696546595972) (lf 15696546595972)) (node (lf 16271069753) (lf 16243326221360) (lf 16271069753) (lf 16271069753)) (lf 83528))) (node (node (node (lf 44372613) (lf 22563803164) (lf 44372613) (lf 44372613)) (node (lf 5516420955041973266) (lf 14525079255052) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 47691) (lf 16376747580430) (lf 47691) (lf 47691)) (lf 204075)) (node (node (lf 41759383) (lf 41457694) (lf 41759383) (lf 41759383)) (node (lf 8668436843023510) (lf 29979918396) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 64344805) (lf 16377557605414) (lf 64344805) (lf 64344805)) (lf 212315)) (node (node (lf 5263726381305709572) (lf 34136456236) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 33324603) (lf 28369254448) (lf 33324603) (lf 33324603)) (node (lf 122605) (lf 12941557522470) (lf 122605) (lf 122605)) (lf 42759196)) (node (node (lf 88621) (lf 49224) (lf 88621) (lf 88621)) (node (lf 14649952781) (lf 11425699351560) (lf 14649952781) (lf 14649952781)) (node (lf 6885977045520137278) (lf 8317006091683900) (lf 6885977045520137278) (lf 6885977045520137278)) (lf 66668158))))) (node (node (node (node (node (lf 5639) (lf 20416313368) (lf 5639) (lf 5639)) (node (lf 8199099941) (lf 55617612) (lf 8199099941) (lf 8199099941)) (node (lf 11759152057324558) (lf 6626362533106696) (lf 11759152057324558) (lf 11759152057324558)) (lf 17557085609182)) (node (node (lf 3938827) (lf 17065010286620) (lf 3938827) (lf 3938827)) (node (lf 16654588274338) (lf 15972885909516) (lf 16654588274338) (lf 16654588274338)) (node (lf 63059) (lf 8385307078052878) (lf 63059) (lf 63059)) (lf 202035)) (node (node (lf 41758343) (lf 41467934) (lf 41758343) (lf 41758343)) (node (lf 8739122729) (lf 32002359406) (lf 8739122729) (lf 8739122729)) (node (lf 62245541) (lf 13079559568426) (lf 62245541) (lf 62245541)) (lf 215393)) (node (node (lf 30783394469) (lf 47222836) (lf 30783394469) (lf 30783394469)) (node (lf 33324575) (lf 31733897264) (lf 33324575) (lf 33324575)) (node (lf 65923827) (lf 12941557526566) (lf 65923827) (lf 65923827)) (lf 83484))) (node (node (node (lf 99987) (lf 11840171038744) (lf 99987) (lf 99987)) (node (lf 25412589221) (lf 65073248) (lf 25412589221) (lf 25412589221)) (node (lf 32941388501) (lf 21511561228) (lf 32941388501) (lf 32941388501)) (lf 207763)) (node (node (lf 45423243) (lf 25786610716) (lf 45423243) (lf 45423243)) (node (lf 8202250773) (lf 14525079779342) (lf 8202250773) (lf 8202250773)) (node (lf 24422989) (lf 11291507836948) (lf 24422989) (lf 24422989)) (lf 212283)) (node (node (lf 14864921996436) (lf 13216704918568) (lf 14864921996436) (lf 14864921996436)) (node (lf 5622748059043647512) (lf 16247770109988) (lf 5622748059043647512) (lf 5622748059043647512)) (node (lf 16267907625) (lf 12943194355762) (lf 16267907625) (lf 16267907625)) (lf 203117)) (node (node (lf 15829951401634) (lf 47739958) (lf 15829951401634) (lf 15829951401634)) (node (lf 8740172337) (lf 31730751544) (lf 8740172337) (lf 8740172337)) (node (lf 32943483573) (lf 6626916852327466) (lf 32943483573) (lf 32943483573)) (lf 26216546344))) (node (node (node (lf 51712645) (lf 13214557434904) (lf 51712645) (lf 51712645)) (node (lf 16540203) (lf 28355616776) (lf 16540203) (lf 16540203)) (node (lf 111315) (lf 8174475453420556) (lf 111315) (lf 111315)) (lf 206101)) (node (node (lf 82573) (lf 49180) (lf 82573) (lf 82573)) (node (lf 25414683285) (lf 14522665423892) (lf 25414683285) (lf 25414683285)) (node (lf 58987) (lf 11702189970452) (lf 58987) (lf 58987)) (lf 204101)) (node (node (lf 10069198377858062) (lf 44079144) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 8202775069) (lf 15971282112550) (lf 8202775069) (lf 8202775069)) (node (lf 29153899) (lf 11429459545124) (lf 29153899) (lf 29153899)) (lf 221561)) (node (node (lf 6587435529) (lf 17068231524410) (lf 6587435529) (lf 6587435529)) (node (lf 100933) (lf 16383605267518) (lf 100933) (lf 100933)) (node (lf 65400503) (lf 25248690224) (lf 65400503) (lf 65400503)) (lf 51211318))) (node (node (node (lf 52252295) (lf 8740313239693336) (lf 52252295) (lf 52252295)) (node (lf 29130255) (lf 16795907975176) (lf 29130255) (lf 29130255)) (node (lf 23374361) (lf 6909074999375884) (lf 23374361) (lf 23374361)) (lf 198949)) (node (node (lf 28628560517) (lf 13215362741278) (lf 28628560517) (lf 28628560517)) (node (lf 5588619561984091158) (lf 16795911120916) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 28627557) (lf 12254120535076) (lf 28627557) (lf 28627557)) (lf 214357)) (node (node (lf 22051) (lf 25814925356) (lf 22051) (lf 22051)) (node (lf 17062723131) (lf 15350794586154) (lf 17062723131) (lf 17062723131)) (node (lf 25028547090476) (lf 15964957601828) (lf 25028547090476) (lf 25028547090476)) (lf 14594741413912)) (node (node (lf 31182900360) (lf 14594320930880) (lf 31182900360) (lf 31182900360)) (node (lf 11964549641) (lf 16799551514734) (lf 11964549641) (lf 11964549641)) (node (lf 33484826856) (lf 6697973865543730) (lf 33484826856) (lf 33484826856)) (lf 83534)))) (node (node (node (node (lf 69253) (lf 39860248) (lf 69253) (lf 69253)) (node (lf 14645746219) (lf 66649164) (lf 14645746219) (lf 14645746219)) (node (lf 43603) (lf 12937530994696) (lf 43603) (lf 43603)) (lf 8989227831901374)) (node (node (lf 44898955) (lf 23100676124) (lf 44898955) (lf 44898955)) (node (lf 92725) (lf 15344344770574) (lf 92725) (lf 92725)) (node (lf 6237280849675981850) (lf 19073622030) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 219445)) (node (node (lf 78361) (lf 23129511976) (lf 78361) (lf 78361)) (node (lf 16255315497) (lf 15347303339044) (lf 16255315497) (lf 16255315497)) (node (lf 118375) (lf 16378094476330) (lf 118375) (lf 118375)) (lf 221537)) (node (node (lf 8034429471640226) (lf 8740316997789748) (lf 8034429471640226) (lf 8034429471640226)) (node (lf 34275683999) (lf 28366630962) (lf 34275683999) (lf 34275683999)) (node (lf 8813030826419378) (lf 8175715893671974) (lf 8813030826419378) (lf 8813030826419378)) (lf 13424498599966))) (node (node (node (lf 5509637) (lf 23125317656) (lf 5509637) (lf 5509637)) (node (lf 31859235499) (lf 28364553770) (lf 31859235499) (lf 31859235499)) (node (lf 8600134121530564) (lf 6625950753114124) (lf 8600134121530564) (lf 8600134121530564)) (lf 220423)) (node (node (lf 20725263) (lf 25795002396) (lf 20725263) (lf 20725263)) (node (lf 15718443541) (lf 15350787246094) (lf 15718443541) (lf 15718443541)) (node (lf 49759) (lf 21513662484) (lf 49759) (lf 49759)) (lf 205117)) (node (node (lf 8141339) (lf 13216707018792) (lf 8141339) (lf 8141339)) (node (lf 8202774059) (lf 14522670142502) (lf 8202774059) (lf 8202774059)) (node (lf 6489412817325690920) (lf 25274906680) (lf 6489412817325690920) (lf 6489412817325690920)) (lf 205711)) (node (node (lf 86569) (lf 47749174) (lf 86569) (lf 86569)) (node (lf 11263474171670576) (lf 15349993995324) (lf 11263474171670576) (lf 11263474171670576)) (node (lf 8742593090398388) (lf 6697972791801898) (lf 8742593090398388) (lf 8742593090398388)) (lf 17065547171372))) (node (node (node (lf 43330181) (lf 7472301445513240) (lf 43330181) (lf 43330181)) (node (lf 12865039) (lf 29966233608) (lf 12865039) (lf 12865039)) (node (lf 111255) (lf 12250870472716) (lf 111255) (lf 111255)) (lf 220441)) (node (node (lf 40708755) (lf 11566093717534) (lf 40708755) (lf 40708755)) (node (lf 12943601780884) (lf 14523739169812) (lf 12943601780884) (lf 12943601780884)) (node (lf 118501) (lf 12939141603348) (lf 118501) (lf 118501)) (lf 213321)) (node (node (lf 7821947101064334) (lf 8740315387177000) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 8201198109) (lf 16383598976038) (lf 8201198109) (lf 8201198109)) (node (lf 65919723) (lf 6626366291203108) (lf 65919723) (lf 65919723)) (lf 210303)) (node (node (lf 14103628297) (lf 38970) (lf 14103628297) (lf 14103628297)) (node (lf 5840188786643076100) (lf 16247778498628) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 66973367) (lf 32779563056) (lf 66973367) (lf 66973367)) (lf 99898))) (node (node (node (lf 9808654857) (lf 33325903896) (lf 9808654857) (lf 9808654857)) (node (lf 20899323729960) (lf 15346491738124) (lf 20899323729960) (lf 20899323729960)) (node (lf 31765065) (lf 8597924872222732) (lf 31765065) (lf 31765065)) (lf 207141)) (node (node (lf 14592728181394) (lf 17475986551838) (lf 14592728181394) (lf 14592728181394)) (node (lf 25683644055) (lf 29974151206) (lf 25683644055) (lf 25683644055)) (node (lf 30726757) (lf 16239850215460) (lf 30726757) (lf 30726757)) (lf 210263)) (node (node (lf 87715) (lf 45127724) (lf 87715) (lf 87715)) (node (lf 17071647) (lf 16385210637354) (lf 17071647) (lf 17071647)) (node (lf 31871060140) (lf 8316453114640420) (lf 31871060140) (lf 31871060140)) (lf 51195928)) (node (node (lf 5372024290913567754) (lf 14594324080704) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 5912387942937561096) (lf 6624438387743752) (lf 5912387942937561096) (lf 5912387942937561096)) (node (lf 33484296408) (lf 13494268229688) (lf 33484296408) (lf 33484296408)) (lf 55674452)))) (node (node (node (node (lf 99973) (lf 6344752262828056) (lf 99973) (lf 99973)) (node (lf 14642600485) (lf 34124382286) (lf 14642600485) (lf 14642600485)) (node (lf 124627) (lf 8316449356544008) (lf 124627) (lf 124627)) (lf 31769153)) (node (node (lf 44906123) (lf 45111324) (lf 44906123) (lf 44906123)) (node (lf 15718443571) (lf 14522126978062) (lf 15718443571) (lf 15718443571)) (node (lf 108235) (lf 8386131711779854) (lf 108235) (lf 108235)) (lf 219447)) (node (node (lf 9857674860046344) (lf 8738116363905064) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 16257413685) (lf 29973573668) (lf 16257413685) (lf 16257413685)) (node (lf 62771943) (lf 25274906672) (lf 62771943) (lf 62771943)) (lf 207203)) (node (node (lf 85543) (lf 17478939361332) (lf 85543) (lf 85543)) (node (lf 17480567057566) (lf 16383602121778) (lf 17480567057566) (lf 17480567057566)) (node (lf 6705586425683814452) (lf 12254897004586) (lf 6705586425683814452) (lf 6705586425683814452)) (lf 21918957598))) (node (node (node (lf 9705989) (lf 12389927381016) (lf 9705989) (lf 9705989)) (node (lf 31855037069) (lf 14519709476872) (lf 31855037069) (lf 31855037069)) (node (lf 45639) (lf 11426236222476) (lf 45639) (lf 45639)) (lf 208137)) (node (node (lf 37558921) (lf 33317492764) (lf 37558921) (lf 37558921)) (node (lf 15717386773) (lf 16383592684558) (lf 15717386773) (lf 15717386773)) (node (lf 130783) (lf 6274108103346196) (lf 130783) (lf 130783)) (lf 213313)) (node (node (lf 41760395) (lf 8738940997632040) (lf 41760395) (lf 41760395)) (node (lf 5660817894048293914) (lf 14523743888422) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 61197993) (lf 32791128120) (lf 61197993) (lf 61197993)) (lf 202101)) (node (node (lf 14103629349) (lf 17066889363510) (lf 14103629349) (lf 14103629349)) (node (lf 25953925280) (lf 16246165788732) (lf 25953925280) (lf 25953925280)) (node (lf 33354359) (lf 8386822664648746) (lf 33354359) (lf 33354359)) (lf 26219679796))) (node (node (node (lf 3936775) (lf 20426297368) (lf 3936775) (lf 3936775)) (node (lf 29123087) (lf 15349980363784) (lf 29123087) (lf 29123087)) (node (lf 114375) (lf 13487825772556) (lf 114375) (lf 114375)) (lf 218397)) (node (node (lf 11416121877) (lf 8948396622106654) (lf 11416121877) (lf 11416121877)) (node (lf 16792832788628) (lf 14525081352212) (lf 16792832788628) (lf 16792832788628)) (node (lf 120551) (lf 8597238751192084) (lf 120551) (lf 120551)) (lf 215373)) (node (node (lf 7824008685366414) (lf 33330098216) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 25953659565) (lf 29975142442) (lf 25953659565) (lf 25953659565)) (node (lf 62772939) (lf 12941289087012) (lf 62772939) (lf 62772939)) (lf 217471)) (node (node (lf 14107824649) (lf 33317503034) (lf 14107824649) (lf 14107824649)) (node (lf 28505900164) (lf 16248993536104) (lf 28505900164) (lf 28505900164)) (node (lf 31779433) (lf 16243057784880) (lf 31779433) (lf 31779433)) (lf 50415168))) (node (node (node (lf 9293627408781828) (lf 41434140) (lf 9293627408781828) (lf 9293627408781828)) (node (lf 5514450355327091730) (lf 29967278092) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 56994457) (lf 21512085518) (lf 56994457) (lf 56994457)) (lf 204071)) (node (node (lf 8139287) (lf 8950045889560606) (lf 8139287) (lf 8139287)) (node (lf 16930540709014) (lf 41985592) (lf 16930540709014) (lf 16930540709014)) (node (lf 30722597) (lf 22322114598) (lf 30722597) (lf 30722597)) (lf 218455)) (node (node (lf 5263726381306497570) (lf 28499290156) (lf 5263726381306497570) (lf 5263726381306497570)) (node (lf 8471211551) (lf 29977240624) (lf 8471211551) (lf 8471211551)) (node (lf 66969319) (lf 11704603792422) (lf 66969319) (lf 66969319)) (lf 26219669532)) (node (node (lf 16103487915146) (lf 33336389696) (lf 16103487915146) (lf 16103487915146)) (node (lf 28089931) (lf 12940772145160) (lf 28089931) (lf 28089931)) (node (lf 66975467) (lf 16792815695928) (lf 66975467) (lf 66975467)) (lf 65111672)))) (node (node (node (node (lf 99975) (lf 7470652178059288) (lf 99975) (lf 99975)) (node (lf 8199096845) (lf 55623764) (lf 8199096845) (lf 8199096845)) (node (lf 15725791765) (lf 10189285632012) (lf 15725791765) (lf 15725791765)) (lf 203659)) (node (node (lf 10346576397) (lf 47212572) (lf 10346576397) (lf 10346576397)) (node (lf 7126927893) (lf 29967802382) (lf 7126927893) (lf 7126927893)) (node (lf 8811378329097370) (lf 8175712672446478) (lf 8811378329097370) (lf 8811378329097370)) (lf 205113)) (node (node (lf 21649238665) (lf 12529513294888) (lf 21649238665) (lf 21649238665)) (node (lf 8739115545) (lf 15964957615652) (lf 8739115545) (lf 8739115545)) (node (lf 64868007) (lf 31717382192) (lf 64868007) (lf 64868007)) (lf 204137)) (node (node (lf 31052354215) (lf 24446530614) (lf 31052354215) (lf 31052354215)) (node (lf 8740698673) (lf 29980392504) (lf 8740698673) (lf 8740698673)) (node (lf 32947153589) (lf 13491852304426) (lf 32947153589) (lf 32947153589)) (lf 17480961031198))) (node (node (node (lf 18106885) (lf 12527361092632) (lf 18106885) (lf 18106885)) (node (lf 16241060825228) (lf 14522125405192) (lf 16241060825228) (lf 16241060825228)) (node (lf 48711) (lf 11701116228620) (lf 48711) (lf 48711)) (lf 208141)) (node (node (lf 73353) (lf 39964) (lf 73353) (lf 73353)) (node (lf 32932981427) (lf 28361959444) (lf 32932981427) (lf 32932981427)) (node (lf 54885) (lf 5992770563492884) (lf 54885) (lf 54885)) (lf 222127)) (node (node (lf 9998691925767180) (lf 17065010303016) (lf 9998691925767180) (lf 9998691925767180)) (node (lf 8740173365) (lf 15349719791654) (lf 8740173365) (lf 8740173365)) (node (lf 33481411241) (lf 16380510395452) (lf 33481411241) (lf 33481411241)) (lf 203659)) (node (node (lf 7661178377) (lf 34139077686) (lf 7661178377) (lf 7661178377)) (node (lf 35395) (lf 16795921606716) (lf 35395) (lf 35395)) (node (lf 31247927) (lf 8386960103603242) (lf 31247927) (lf 31247927)) (lf 24470385718))) (node (node (node (lf 43848327) (lf 39884824) (lf 43848327) (lf 43848327)) (node (lf 16537103) (lf 16246152157192) (lf 16537103) (lf 16537103)) (node (lf 8670640303869078) (lf 16786373238796) (lf 8670640303869078) (lf 8670640303869078)) (lf 215327)) (node (node (lf 4974933052512019460) (lf 12528166399006) (lf 4974933052512019460) (lf 4974933052512019460)) (node (lf 15986880051) (lf 15971277393940) (lf 15986880051) (lf 15986880051)) (node (lf 120515) (lf 8316450967156756) (lf 120515) (lf 120515)) (lf 218447)) (node (node (lf 50676377) (lf 8738254339730476) (lf 50676377) (lf 50676377)) (node (lf 97855) (lf 14525087119402) (lf 97855) (lf 97855)) (node (lf 8812479994762410) (lf 12254093272100) (lf 8812479994762410) (lf 8812479994762410)) (lf 11565290770456)) (node (node (lf 31317117577) (lf 66649146) (lf 31317117577) (lf 31317117577)) (node (lf 101959) (lf 16386966215788) (lf 101959) (lf 101959)) (node (lf 31773241) (lf 12943168139314) (lf 31773241) (lf 31773241)) (lf 99912))) (node (node (node (lf 22722974341) (lf 13216704909340) (lf 22722974341) (lf 22722974341)) (node (lf 24609384083) (lf 15349712975884) (lf 24609384083) (lf 24609384083)) (node (lf 63069) (lf 6625951021549582) (lf 63069) (lf 63069)) (lf 201009)) (node (node (lf 40185479) (lf 21231606814) (lf 40185479) (lf 40185479)) (node (lf 8739122741) (lf 29980442686) (lf 8739122741) (lf 8739122741)) (node (lf 61196997) (lf 22858981418) (lf 61196997) (lf 61196997)) (lf 215387)) (node (node (lf 24338846373) (lf 12531129150516) (lf 24338846373) (lf 24338846373)) (node (lf 17062196767) (lf 29979867184) (lf 17062196767) (lf 17062196767)) (node (lf 122601) (lf 15965226033190) (lf 122601) (lf 122601)) (lf 51147804)) (node (node (lf 6588487205) (lf 65073224) (lf 6588487205) (lf 6588487205)) (node (lf 11687544079550476) (lf 11425701448712) (lf 11687544079550476) (lf 11687544079550476)) (node (lf 34291445487) (lf 8387374836385852) (lf 34291445487) (lf 34291445487)) (lf 66684542))))) (node (node (node (node (node (lf 9735) (lf 13214557419544) (lf 9735) (lf 9735)) (node (lf 6051088909) (lf 49228) (lf 6051088909) (lf 6051088909)) (node (lf 11759152057322510) (lf 18268315656) (lf 11759152057322510) (lf 11759152057322510)) (lf 17557085600958)) (node (node (lf 7084555) (lf 44060700) (lf 7084555) (lf 7084555)) (node (lf 8527149196461202) (lf 16385202773004) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 63051) (lf 6626363338413070) (lf 63051) (lf 63051)) (lf 205107)) (node (node (lf 48053911) (lf 17475986571294) (lf 48053911) (lf 48053911)) (node (lf 8739122713) (lf 14522132745252) (lf 8739122713) (lf 8739122713)) (node (lf 64342725) (lf 13491876431914) (lf 64342725) (lf 64342725)) (lf 217441)) (node (node (lf 24338844293) (lf 47224884) (lf 24338844293) (lf 24338844293)) (node (lf 25954184863) (lf 31999188016) (lf 25954184863) (lf 25954184863)) (node (lf 64349875) (lf 15965226037286) (lf 64349875) (lf 64349875)) (lf 99868))) (node (node (node (lf 6836920372497540) (lf 7470927055968280) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 23264578189) (lf 17488066179168) (lf 23264578189) (lf 23264578189)) (node (lf 32940337813) (lf 16239308101644) (lf 32940337813) (lf 32940337813)) (lf 209815)) (node (node (lf 45423237) (lf 25195548) (lf 45423237) (lf 45423237)) (node (lf 15719494197) (lf 15349713500174) (lf 15719494197) (lf 15719494197)) (node (lf 24422941) (lf 11703824700436) (lf 24422941) (lf 24422941)) (lf 215355)) (node (node (lf 14863981684872) (lf 22573773864) (lf 14863981684872) (lf 14863981684872)) (node (lf 5624718865320142888) (lf 16383598451748) (lf 5624718865320142888) (lf 5624718865320142888)) (node (lf 12674634408839240) (lf 13080633310258) (lf 12674634408839240) (lf 12674634408839240)) (lf 204141)) (node (node (lf 15828072088710) (lf 17479207777334) (lf 15828072088710) (lf 15828072088710)) (node (lf 17070649) (lf 31999188024) (lf 17070649) (lf 17070649)) (node (lf 17075377129684) (lf 12942094397482) (lf 17075377129684) (lf 17075377129684)) (lf 44123688))) (node (node (node (lf 39131781) (lf 20419998744) (lf 39131781) (lf 39131781)) (node (lf 12867087) (lf 29966229512) (lf 12867087) (lf 12867087)) (node (lf 114393) (lf 8315212942824460) (lf 114393) (lf 114393)) (lf 211225)) (node (node (lf 82569) (lf 34124382236) (lf 82569) (lf 82569)) (node (lf 32932981413) (lf 15347299144724) (lf 32932981413) (lf 32932981413)) (node (lf 54851) (lf 6696732888421396) (lf 54851) (lf 54851)) (lf 206149)) (node (node (lf 10069198377856014) (lf 22573784104) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 8202770973) (lf 15972892725286) (lf 8202770973) (lf 8202770973)) (node (lf 28628523) (lf 6626091413294116) (lf 28628523) (lf 28628523)) (lf 199555)) (node (node (lf 14105727525) (lf 50364474) (lf 14105727525) (lf 14105727525)) (node (lf 11428729413) (lf 16385215880254) (lf 11428729413) (lf 11428729413)) (node (lf 66973427) (lf 26324529200) (lf 66973427) (lf 66973427)) (lf 17480967322678))) (node (node (node (lf 6977933276680327) (lf 28494047256) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 12868137) (lf 15343538936844) (lf 12868137) (lf 12868137)) (node (lf 25473609) (lf 8175712404011020) (lf 25473609) (lf 25473609)) (lf 199973)) (node (node (lf 28635902613) (lf 21231596574) (lf 28635902613) (lf 28635902613)) (node (lf 5588619561984085014) (lf 16797521733652) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 30724709) (lf 22053679140) (lf 30724709) (lf 30724709)) (lf 217429)) (node (node (lf 26147) (lf 45125676) (lf 26147) (lf 26147)) (node (lf 17071671) (lf 15971283161130) (lf 17071671) (lf 17071671)) (node (lf 25028545517612) (lf 16789594468388) (lf 25028545517612) (lf 25028545517612)) (lf 21917384728)) (node (node (lf 31182899336) (lf 17068231530560) (lf 31182899336) (lf 31182899336)) (node (lf 14112033289) (lf 5990982246471688) (lf 14112033289) (lf 14112033289)) (node (lf 33484826840) (lf 8386823738390578) (lf 33484826840) (lf 33484826840)) (lf 99918)))) (node (node (node (node (lf 71301) (lf 10878093638680) (lf 71301) (lf 71301)) (node (lf 14641550861) (lf 28479367246) (lf 14641550861) (lf 14641550861)) (node (lf 58963) (lf 15961199505416) (lf 58963) (lf 58963)) (lf 33354337)) (node (node (lf 40705675) (lf 23105394716) (lf 40705675) (lf 40705675)) (node (lf 8202250803) (lf 29972569102) (lf 8202250803) (lf 8202250803)) (node (lf 113355) (lf 12938336296974) (lf 113355) (lf 113355)) (lf 210231)) (node (node (lf 7656975881) (lf 12392073291816) (lf 7656975881) (lf 7656975881)) (node (lf 16255315481) (lf 29973569572) (lf 16255315481) (lf 16255315481)) (node (lf 29151847) (lf 16790411339818) (lf 29151847) (lf 29151847)) (lf 197987)) (node (node (lf 8033879178167428) (lf 28501387316) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 25819966622) (lf 14526162962482) (lf 25819966622) (lf 25819966622)) (node (lf 125557) (lf 8316453383075878) (lf 125557) (lf 125557)) (lf 21918938142))) (node (node (node (lf 9703941) (lf 6415945641256984) (lf 9703941) (lf 9703941)) (node (lf 31855040141) (lf 15343269451784) (lf 31855040141) (lf 31855040141)) (node (lf 7755433910044820) (lf 6696319497816076) (lf 7755433910044820) (lf 7755433910044820)) (lf 198921)) (node (node (lf 41754251) (lf 50364444) (lf 41754251) (lf 41754251)) (node (lf 8201194005) (lf 15971275821070) (lf 8201194005) (lf 8201194005)) (node (lf 48719) (lf 12940775290900) (lf 48719) (lf 48719)) (lf 207165)) (node (node (lf 15481371) (lf 13216708067368) (lf 15481371) (lf 15481371)) (node (lf 8471209515) (lf 15347303863334) (lf 8471209515) (lf 8471209515)) (node (lf 12674634408824872) (lf 25543343160) (lf 12674634408824872) (lf 12674634408824872)) (lf 218023)) (node (node (lf 6587436581) (lf 24452832310) (lf 6587436581) (lf 6587436581)) (node (lf 25954187937) (lf 14526165583932) (lf 25954187937) (lf 25954187937)) (node (lf 16868812368052) (lf 6909079025907754) (lf 16868812368052) (lf 16868812368052)) (lf 45172268))) (node (node (node (lf 51718789) (lf 13214565826584) (lf 51718789) (lf 51718789)) (node (lf 29123111) (lf 14525078206472) (lf 29123111) (lf 29123111)) (node (lf 108231) (lf 18805186572) (lf 108231) (lf 108231)) (lf 211229)) (node (node (lf 47000211) (lf 11566098436126) (lf 47000211) (lf 47000211)) (node (lf 16792832795812) (lf 15348372890644) (lf 16792832795812) (lf 16792832795812)) (node (lf 120549) (lf 12251945788436) (lf 120549) (lf 120549)) (lf 214345)) (node (node (lf 7824008820896918) (lf 28498241576) (lf 7824008820896918) (lf 7824008820896918)) (node (lf 5694805928496355356) (lf 16385209588774) (lf 5694805928496355356) (lf 5694805928496355356)) (node (lf 62248651) (lf 6696735035905060) (lf 62248651) (lf 62248651)) (lf 211867)) (node (node (lf 7663276553) (lf 39994) (lf 7663276553) (lf 7663276553)) (node (lf 5840189336398889988) (lf 16383606840388) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 64868023) (lf 13081949796400) (lf 64868023) (lf 64868023)) (lf 25812582464))) (node (node (node (lf 9291426234108932) (lf 34131213336) (lf 9291426234108932) (lf 9291426234108932)) (node (lf 91699) (lf 15346760174604) (lf 91699) (lf 91699)) (node (lf 23368217) (lf 8316587332369420) (lf 23368217) (lf 23368217)) (lf 208165)) (node (node (lf 14592727393412) (lf 7472302250819614) (lf 14592727393412) (lf 14592727393412)) (node (lf 33201942183) (lf 28364587050) (lf 33201942183) (lf 33201942183)) (node (lf 28625477) (lf 16789606033444) (lf 28625477) (lf 28625477)) (lf 213335)) (node (node (lf 91811) (lf 45128748) (lf 91811) (lf 91811)) (node (lf 33325631) (lf 16795916888106) (lf 33325631) (lf 33325631)) (node (lf 122479) (lf 8386821859342372) (lf 122479) (lf 122479)) (lf 26213891100)) (node (node (lf 31586604683) (lf 28504533056) (lf 31586604683) (lf 31586604683)) (node (lf 11547632701049864) (lf 11703821554696) (lf 11547632701049864) (lf 11547632701049864)) (node (lf 128635) (lf 15968178829368) (lf 128635) (lf 128635)) (lf 83552)))) (node (node (node (node (lf 71303) (lf 6766964731039768) (lf 71303) (lf 71303)) (node (lf 8200149517) (lf 65073230) (lf 8200149517) (lf 8200149517)) (node (lf 108179) (lf 8386818101245960) (lf 108179) (lf 108179)) (lf 197891)) (node (node (lf 53302923) (lf 12531118139420) (lf 53302923) (lf 53302923)) (node (lf 8201201189) (lf 15346760698894) (lf 8201201189) (lf 8201201189)) (node (lf 128723) (lf 12938336301070) (lf 128723) (lf 128723)) (lf 198969)) (node (node (lf 9857679021583380) (lf 24203257896) (lf 9857679021583380) (lf 9857679021583380)) (node (lf 7664325145) (lf 15349719267364) (lf 7664325145) (lf 7664325145)) (node (lf 61197991) (lf 25543343152) (lf 61197991) (lf 61197991)) (lf 199017)) (node (node (lf 14438951) (lf 33333243956) (lf 14438951) (lf 14438951)) (node (lf 34141465758) (lf 16795918985266) (lf 34141465758) (lf 34141465758)) (node (lf 13096641922902068) (lf 22831718442) (lf 13096641922902068) (lf 13096641922902068)) (lf 26213924894))) (node (node (node (lf 18094597) (lf 7471476811786264) (lf 18094597) (lf 18094597)) (node (lf 31859235469) (lf 28361953288) (lf 31859235469) (lf 31859235469)) (node (lf 61017) (lf 6626088192068620) (lf 61017) (lf 61017)) (lf 199949)) (node (node (lf 42278541) (lf 38940) (lf 42278541) (lf 42278541)) (node (lf 5552520258781471764) (lf 16385203297294) (lf 5552520258781471764) (lf 5552520258781471764)) (node (lf 114335) (lf 11289873106964) (lf 114335) (lf 114335)) (lf 215361)) (node (node (lf 21247108234) (lf 25813876776) (lf 21247108234) (lf 21247108234)) (node (lf 5660817894048289818) (lf 28363485222) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 33481412265) (lf 13081975487548) (lf 33481412265) (lf 33481412265)) (lf 205173)) (node (node (lf 7663276583) (lf 47759414) (lf 7663276583) (lf 7663276583)) (node (lf 50691232) (lf 16247776401468) (lf 50691232) (lf 50691232)) (node (lf 31780407) (lf 8597928898754602) (lf 31780407) (lf 31780407)) (lf 47269428))) (node (node (node (lf 10228231) (lf 39882776) (lf 10228231) (lf 10228231)) (node (lf 16537127) (lf 14526151952392) (lf 16537127) (lf 16537127)) (node (lf 126687) (lf 15961736372236) (lf 126687) (lf 126687)) (lf 220445)) (node (node (lf 11422413333) (lf 23126890526) (lf 11422413333) (lf 11422413333)) (node (lf 93751) (lf 15349715073044) (lf 93751) (lf 93751)) (node (lf 124647) (lf 12939141607444) (lf 124647) (lf 124647)) (lf 216397)) (node (node (lf 42286745) (lf 34135407656) (lf 42286745) (lf 42286745)) (node (lf 50428596) (lf 14523744937002) (lf 50428596) (lf 50428596)) (node (lf 62772907) (lf 13078728564772) (lf 62772907) (lf 62772907)) (lf 219519)) (node (node (lf 22726658697) (lf 49210) (lf 22726658697) (lf 22726658697)) (node (lf 30653383812) (lf 16386429344872) (lf 30653383812) (lf 30653383812)) (node (lf 31779417) (lf 16380497262640) (lf 31779417) (lf 31779417)) (lf 51216448))) (node (node (node (lf 40178311) (lf 12392068042780) (lf 40178311) (lf 40178311)) (node (lf 5516420955310679586) (lf 15348370793484) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 65385113) (lf 21512089614) (lf 65385113) (lf 65385113)) (lf 197931)) (node (node (lf 14430743) (lf 41455646) (lf 14430743) (lf 14430743)) (node (lf 16929599868054) (lf 55394360) (lf 16929599868054) (lf 16929599868054)) (node (lf 26511909) (lf 12941583743014) (lf 26511909) (lf 26511909)) (lf 221527)) (node (node (lf 5263725831013024772) (lf 45137964) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 17062196791) (lf 55341104) (lf 17062196791) (lf 17062196791)) (node (lf 34154075366) (lf 6626366559638566) (lf 34154075366) (lf 34154075366)) (lf 24470383644)) (node (node (lf 16103487915146) (lf 34141699136) (lf 16103487915146) (lf 16103487915146)) (node (lf 20747787) (lf 13490527963144) (lf 20747787) (lf 20747787)) (node (lf 34157225194) (lf 8316593774820412) (lf 34157225194) (lf 34157225194)) (lf 17488075881592)))) (node (node (node (node (lf 75403) (lf 11565298372632) (lf 75403) (lf 75403)) (node (lf 14645746213) (lf 17483234328660) (lf 14645746213) (lf 14645746213)) (node (lf 6128983214411523140) (lf 6624851241478156) (lf 6128983214411523140) (lf 6128983214411523140)) (lf 204035)) (node (node (lf 9432439138292740) (lf 24447577116) (lf 9432439138292740) (lf 9432439138292740)) (node (lf 15717393957) (lf 14523737596942) (lf 15717393957) (lf 15717393957)) (node (lf 25475669) (lf 8316450161850382) (lf 25475669) (lf 25475669)) (lf 207161)) (node (node (lf 29165431433) (lf 7471616398224424) (lf 29165431433) (lf 29165431433)) (node (lf 16257413673) (lf 15971281588260) (lf 16257413673) (lf 16257413673)) (node (lf 60657319) (lf 31985818672) (lf 60657319) (lf 60657319)) (lf 207209)) (node (node (lf 31048683143) (lf 24448103478) (lf 31048683143) (lf 31048683143)) (node (lf 8740696625) (lf 28371355704) (lf 8740696625) (lf 8740696625)) (node (lf 33484557013) (lf 15965762904106) (lf 33484557013) (lf 33484557013)) (lf 12392097146920))) (node (node (node (lf 37032581) (lf 7471614250740760) (lf 37032581) (lf 37032581)) (node (lf 16243074880652) (lf 15346759126024) (lf 16243074880652) (lf 16243074880652)) (node (lf 36375) (lf 6626363069977612) (lf 36375) (lf 36375)) (lf 198933)) (node (node (lf 82575) (lf 28479367196) (lf 82575) (lf 82575)) (node (lf 24340417173) (lf 14521860114452) (lf 24340417173) (lf 24340417173)) (node (lf 58981) (lf 6274245542300692) (lf 58981) (lf 58981)) (lf 198981)) (node (node (lf 81439) (lf 44077096) (lf 81439) (lf 81439)) (node (lf 8740173357) (lf 14525354507302) (lf 8740173357) (lf 8740173357)) (node (lf 65393321) (lf 16792827258940) (lf 65393321) (lf 65393321)) (lf 211321)) (node (node (lf 14107824679) (lf 25788710970) (lf 14107824679) (lf 14107824679)) (node (lf 101059) (lf 15350799829054) (lf 101059) (lf 101059)) (node (lf 65400563) (lf 8598066337709098) (lf 65400563) (lf 65400563)) (lf 14594749278262))) (node (node (node (lf 43851399) (lf 20426300440) (lf 43851399) (lf 43851399)) (node (lf 29120015) (lf 16247762769928) (lf 29120015) (lf 29120015)) (node (lf 25473621) (lf 12938067865612) (lf 25473621) (lf 25473621)) (lf 217375)) (node (node (lf 24333593235) (lf 12528176360478) (lf 24333593235) (lf 24333593235)) (node (lf 15986353703) (lf 16246155302932) (lf 15986353703) (lf 15986353703)) (node (lf 124611) (lf 8597925945964564) (lf 124611) (lf 124611)) (lf 221519)) (node (node (lf 25812090008) (lf 24472742956) (lf 25812090008) (lf 25812090008)) (node (lf 8740697655) (lf 15349720840234) (lf 8740697655) (lf 8740697655)) (node (lf 121453) (lf 6626916047021092) (lf 121453) (lf 121453)) (lf 13424765463576)) (node (node (lf 22726396040) (lf 25795006528) (lf 22726396040) (lf 22726396040)) (node (lf 20746823) (lf 16386969361516) (lf 20746823) (lf 20746823)) (node (lf 6777679273082794040) (lf 13080607617074) (lf 6777679273082794040) (lf 6777679273082794040)) (lf 34142485576))) (node (node (node (lf 44380809) (lf 22568521756) (lf 44380809) (lf 44380809)) (node (lf 32662973107) (lf 14525347691532) (lf 32662973107) (lf 32662973107)) (node (lf 47643) (lf 11426504657934) (lf 47643) (lf 47643)) (lf 203057)) (node (node (lf 48050839) (lf 14589760677918) (lf 48050839) (lf 48050839)) (node (lf 7664855593) (lf 31197053032) (lf 7664855593) (lf 7664855593)) (node (lf 61196965) (lf 12254925841450) (lf 61196965) (lf 61196965)) (lf 207763)) (node (node (lf 23264053893) (lf 24474840116) (lf 23264053893) (lf 23264053893)) (node (lf 16543263) (lf 29980392496) (lf 16543263) (lf 16543263)) (node (lf 121577) (lf 16377544466470) (lf 121577) (lf 121577)) (lf 28505319452)) (node (node (lf 8200149547) (lf 17488066179144) (lf 8200149547) (lf 8200149547)) (node (lf 14918915655) (lf 6626087655197704) (lf 14918915655) (lf 14918915655)) (node (lf 34291445439) (lf 8319479992864828) (lf 34291445439) (lf 34291445439)) (lf 11565283686424))))) (node (node (node (node (node (lf 9739) (lf 14588952197144) (lf 9739) (lf 9739)) (node (lf 14641550885) (lf 65073228) (lf 14641550885) (lf 14641550885)) (node (lf 6020685853350202382) (lf 12937530990600) (lf 6020685853350202382) (lf 6020685853350202382)) (lf 17557083503806)) (node (node (lf 11278859) (lf 17477328719900) (lf 11278859) (lf 11278859)) (node (lf 16654319568018) (lf 16797519636492) (lf 16654319568018) (lf 16654319568018)) (node (lf 38427) (lf 6696732083115022) (lf 38427) (lf 38427)) (lf 207155)) (node (node (lf 48049799) (lf 33327476766) (lf 48049799) (lf 48049799)) (node (lf 16257413687) (lf 15346766466084) (lf 16257413687) (lf 16257413687)) (node (lf 64342693) (lf 15965777612842) (lf 64342693) (lf 64342693)) (lf 218465)) (node (node (lf 30783396517) (lf 24184396852) (lf 30783396517) (lf 30783396517)) (node (lf 34276212407) (lf 32002333744) (lf 34276212407) (lf 34276212407)) (node (lf 64874163) (lf 6697972254930982) (lf 64874163) (lf 64874163)) (lf 34142485532))) (node (node (node (lf 68101) (lf 11840176281624) (lf 68101) (lf 68101)) (node (lf 31855040165) (lf 66649184) (lf 31855040165) (lf 31855040165)) (node (lf 32941386389) (lf 5992632050796556) (lf 32941386389) (lf 32941386389)) (lf 220075)) (node (node (lf 23122482308) (lf 29724) (lf 23122482308) (lf 23122482308)) (node (lf 7664323093) (lf 14525348215822) (lf 7664323093) (lf 7664323093)) (node (lf 24418845) (lf 21513658388) (lf 24418845) (lf 24418845)) (lf 219451)) (node (node (lf 14864921996424) (lf 44069928) (lf 14864921996424) (lf 14864921996424)) (node (lf 5624718383880622104) (lf 16385209064484) (lf 5624718383880622104) (lf 5624718383880622104)) (node (lf 12674634408839208) (lf 16379168218162) (lf 12674634408839208) (lf 12674634408839208)) (lf 207213)) (node (node (lf 8104935117636742) (lf 25817546806) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 17070641) (lf 32002333752) (lf 17070641) (lf 17070641)) (node (lf 17075377129652) (lf 13079533875242) (lf 17075377129652) (lf 17075377129652)) (lf 51204136))) (node (node (node (lf 43326085) (lf 20426290200) (lf 43326085) (lf 43326085)) (node (lf 29123115) (lf 14523736024072) (lf 29123115) (lf 29123115)) (node (lf 111303) (lf 8385581687526412) (lf 111303) (lf 111303)) (lf 213273)) (node (node (lf 21512132744) (lf 65073180) (lf 21512132744) (lf 21512132744)) (node (lf 32932981397) (lf 28358762516) (lf 32932981397) (lf 32932981397)) (node (lf 58947) (lf 12251944214548) (lf 58947) (lf 58947)) (lf 209221)) (node (node (lf 5155429569463331854) (lf 44080168) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 8740170269) (lf 16246160021542) (lf 8740170269) (lf 8740170269)) (node (lf 29152811) (lf 8174203796737060) (lf 29152811) (lf 29152811)) (lf 201607)) (node (node (lf 7661177353) (lf 17480549957690) (lf 7661177353) (lf 7661177353)) (node (lf 13576213061) (lf 15971289976900) (lf 13576213061) (lf 13576213061)) (node (lf 64874167) (lf 31165804592) (lf 64874167) (lf 64874167)) (lf 28505319482))) (node (node (node (lf 70153) (lf 39895064) (lf 70153) (lf 70153)) (node (lf 17064493) (lf 15344344246284) (lf 17064493) (lf 17064493)) (node (lf 31769177) (lf 8316449893414924) (lf 31769177) (lf 31769177)) (lf 202021)) (node (node (lf 12389946041476) (lf 17063668118558) (lf 12389946041476) (lf 12389946041476)) (node (lf 25683650215) (lf 29973626916) (lf 25683650215) (lf 25683650215)) (node (lf 27576901) (lf 12941315307556) (lf 27576901) (lf 27576901)) (lf 218453)) (node (node (lf 84643) (lf 14591636576300) (lf 84643) (lf 84643)) (node (lf 8740695583) (lf 16246161070122) (lf 8740695583) (lf 8740695583)) (node (lf 62248621) (lf 6909078220601380) (lf 62248621) (lf 62248621)) (lf 26212352024)) (node (node (lf 87595) (lf 50370624) (lf 87595) (lf 87595)) (node (lf 11547632701049924) (lf 9638992943112) (lf 11547632701049924) (lf 11547632701049924)) (node (lf 17144231350488) (lf 8597929972496434) (lf 17144231350488) (lf 17144231350488)) (lf 28505325652)))) (node (node (node (node (lf 75397) (lf 10878103600152) (lf 75397) (lf 75397)) (node (lf 8200149541) (lf 55617614) (lf 8200149541) (lf 8200149541)) (node (lf 109267) (lf 6909074462504968) (lf 109267) (lf 109267)) (lf 33354305)) (node (node (lf 44899979) (lf 23110637596) (lf 44899979) (lf 44899979)) (node (lf 7664330277) (lf 14521858541582) (lf 7664330277) (lf 7664330277)) (node (lf 128733) (lf 16374323240974) (lf 128733) (lf 128733)) (lf 213303)) (node (node (lf 7656974857) (lf 7471478959269928) (lf 7656974857) (lf 7656974857)) (node (lf 8739121705) (lf 14523743364132) (lf 8739121705) (lf 8739121705)) (node (lf 27577895) (lf 23932724272) (lf 27577895) (lf 27577895)) (lf 200035)) (node (node (lf 8034428933981316) (lf 17066620928052) (lf 8034428933981316) (lf 8034428933981316)) (node (lf 34141732534) (lf 15971285258290) (lf 34141732534) (lf 34141732534)) (node (lf 16271059509) (lf 8386822127777830) (lf 16271059509) (lf 16271059509)) (lf 26213912606))) (node (node (node (lf 18092549) (lf 12389925808152) (lf 18092549) (lf 18092549)) (node (lf 25412586125) (lf 14518904167432) (lf 25412586125) (lf 25412586125)) (node (lf 8600134121530516) (lf 8314800625960972) (lf 8600134121530516) (lf 8600134121530516)) (lf 201993)) (node (node (lf 41754247) (lf 36892) (lf 41754247) (lf 41754247)) (node (lf 15719492133) (lf 15972886433806) (lf 15719492133) (lf 15719492133)) (node (lf 65119) (lf 13078214245396) (lf 65119) (lf 65119)) (lf 209815)) (node (node (lf 15482395) (lf 7472303592996904) (lf 15482395) (lf 15482395)) (node (lf 5658706694147429402) (lf 28363481126) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 12674634408300584) (lf 31180509240) (lf 12674634408300584) (lf 12674634408300584)) (lf 199029)) (node (node (lf 7661178405) (lf 47750198) (lf 7661178405) (lf 7661178405)) (node (lf 50691260) (lf 15971287879740) (lf 50691260) (lf 50691260)) (node (lf 17075373451444) (lf 8175716430542890) (lf 17075373451444) (lf 17075373451444)) (lf 51206188))) (node (node (node (lf 51726981) (lf 8738938850148376) (lf 51726981) (lf 51726981)) (node (lf 16540175) (lf 15349711927304) (lf 16540175) (lf 16540175)) (node (lf 126675) (lf 12938067861516) (lf 126675) (lf 126675)) (lf 212253)) (node (node (lf 76309) (lf 11566103679006) (lf 76309) (lf 76309)) (node (lf 16792832795796) (lf 28358766612) (lf 16792832795796) (lf 16792832795796)) (node (lf 124645) (lf 6626913899537428) (lf 124645) (lf 124645)) (lf 216393)) (node (node (lf 7824008820896910) (lf 44089384) (lf 7824008820896910) (lf 7824008820896910)) (node (lf 11122667829094444) (lf 16795915839526) (lf 11122667829094444) (lf 11122667829094444)) (node (lf 62248619) (lf 8315216164049956) (lf 62248619) (lf 62248619)) (lf 213375)) (node (node (lf 14107828777) (lf 28479367226) (lf 14107828777) (lf 14107828777)) (node (lf 5840189336935760900) (lf 16795923703876) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 8953906156129462) (lf 13494268229680) (lf 8953906156129462) (lf 8953906156129462)) (lf 26222837824))) (node (node (node (lf 9293627404848132) (lf 14589757504540) (lf 9293627404848132) (lf 9293627404848132)) (node (lf 7933291059) (lf 14522663326732) (lf 7933291059) (lf 7933291059)) (node (lf 31765017) (lf 6273007786403854) (lf 31765017) (lf 31765017)) (lf 197927)) (node (node (lf 14592728181380) (lf 13215371132958) (lf 14592728181380) (lf 14592728181380)) (node (lf 13081309170838) (lf 29975199786) (lf 13081309170838) (lf 13081309170838)) (node (lf 28625445) (lf 11704633152550) (lf 28625445) (lf 28625445)) (lf 214359)) (node (node (lf 84517) (lf 14591639726124) (lf 84517) (lf 84517)) (node (lf 17062723103) (lf 16797527500842) (lf 17062723103) (lf 17062723103)) (node (lf 33349199) (lf 8597928093448228) (lf 33349199) (lf 33349199)) (lf 22591328284)) (node (node (lf 23130358922) (lf 17068231540800) (lf 23130358922) (lf 23130358922)) (node (lf 11547632701048840) (lf 21510512648) (lf 11547632701048840) (lf 11547632701048840)) (node (lf 33355323) (lf 16243057784888) (lf 33355323) (lf 33355323)) (lf 99936)))) (node (node (node (node (lf 75399) (lf 11565292081176) (lf 75399) (lf 75399)) (node (lf 14645748269) (lf 17488066179150) (lf 14645748269) (lf 14645748269)) (node (lf 109141) (lf 6624438924614668) (lf 109141) (lf 109141)) (lf 199555)) (node (node (lf 7118946179815563) (lf 13218315528220) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 8201201173) (lf 14522663851022) (lf 8201201173) (lf 8201201173)) (node (lf 108187) (lf 6697969033705486) (lf 108187) (lf 108187)) (lf 201017)) (node (node (lf 9857679021583368) (lf 12529508576296) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 16255314473) (lf 15349987703844) (lf 16255314473) (lf 16255314473)) (node (lf 62770887) (lf 26348652592) (lf 62770887) (lf 62770887)) (lf 201065)) (node (node (lf 5299825683971458054) (lf 34138553396) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 98881) (lf 28369254456) (lf 98881) (lf 98881)) (node (lf 33484564181) (lf 12942094393386) (lf 33484564181) (lf 33484564181)) (lf 42810398))) (node (node (node (lf 9710085) (lf 12389932099608) (lf 9710085) (lf 9710085)) (node (lf 12942525941900) (lf 14521856968712) (lf 12942525941900) (lf 12942525941900)) (node (lf 45591) (lf 11701114131468) (lf 45591) (lf 45591)) (lf 203021)) (node (node (lf 73357) (lf 34124371996) (lf 73357) (lf 73357)) (node (lf 25414690469) (lf 16795909548046) (lf 25414690469) (lf 25414690469)) (node (lf 24202299619416) (lf 6625951826855956) (lf 24202299619416) (lf 24202299619416)) (lf 219457)) (node (node (lf 8194894349) (lf 22568538152) (lf 8194894349) (lf 8194894349)) (node (lf 5660817893911712794) (lf 29974097958) (lf 5660817893911712794) (lf 5660817893911712794)) (node (lf 65393381) (lf 15968193531964) (lf 65393381) (lf 65393381)) (lf 207221)) (node (node (lf 6587436553) (lf 17479207796790) (lf 6587436553) (lf 6587436553)) (node (lf 50690208) (lf 16383604743228) (lf 50690208) (lf 50690208)) (node (lf 31254071) (lf 8175853869497386) (lf 31254071) (lf 31254071)) (lf 51210292))) (node (node (node (lf 4722237929827078151) (lf 14588952221720) (lf 4722237929827078151) (lf 4722237929827078151)) (node (lf 11292175) (lf 15971274248200) (lf 11292175) (lf 11292175)) (node (lf 114327) (lf 16236615327756) (lf 114327) (lf 114327)) (lf 210207)) (node (node (lf 11422415381) (lf 12390737405982) (lf 11422415381) (lf 11422415381)) (node (lf 8470687283) (lf 14525349788692) (lf 8470687283) (lf 8470687283)) (node (lf 118467) (lf 16787446984724) (lf 118467) (lf 118467)) (lf 210255)) (node (node (lf 25946308249) (lf 24204306476) (lf 25946308249) (lf 25946308249)) (node (lf 50428588) (lf 28364533802) (lf 50428588) (lf 50428588)) (node (lf 65918635) (lf 15964957597732) (lf 65918635) (lf 65918635)) (lf 26212317208)) (node (node (lf 31317118629) (lf 34124382266) (lf 31317118629) (lf 31317118629)) (node (lf 15696546595972) (lf 16386432490600) (lf 15696546595972) (lf 15696546595972)) (node (lf 31779385) (lf 16792815695920) (lf 31779385) (lf 31779385)) (lf 17480969944128))) (node (node (node (lf 40178309) (lf 12529507520540) (lf 40178309) (lf 40178309)) (node (lf 5516420680164066322) (lf 29967282188) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 47699) (lf 12940773718030) (lf 47699) (lf 47699)) (lf 203051)) (node (node (lf 14433815) (lf 21231605790) (lf 14433815) (lf 14433815)) (node (lf 16930540702870) (lf 58540088) (lf 16930540702870) (lf 16930540702870)) (node (lf 62247653) (lf 13079022697510) (lf 62247653) (lf 62247653)) (lf 210267)) (node (node (lf 5263726380768838660) (lf 33331146796) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 16545311) (lf 58486832) (lf 16545311) (lf 16545311)) (node (lf 62773993) (lf 22294847526) (lf 62773993) (lf 62773993)) (lf 26220194844)) (node (node (lf 31451858058) (lf 55617608) (lf 31451858058) (lf 31451858058)) (node (lf 31460263050) (lf 6625950216243208) (lf 31460263050) (lf 31460263050)) (node (lf 130687) (lf 8176268602279996) (lf 130687) (lf 130687)) (lf 17488084270200)))) (node (node (node (node (lf 99979) (lf 22588444696) (lf 99979) (lf 99979)) (node (lf 14641547789) (lf 33341632596) (lf 14641547789) (lf 14641547789)) (node (lf 6128138514200037396) (lf 11291505739788) (lf 6128138514200037396) (lf 6128138514200037396)) (lf 205711)) (node (node (lf 9434640309031940) (lf 14592978742300) (lf 9434640309031940) (lf 9434640309031940)) (node (lf 15717393941) (lf 28357193742) (lf 15717393941) (lf 15717393941)) (node (lf 25475661) (lf 8386818906552334) (lf 25475661) (lf 25475661)) (lf 208185)) (node (node (lf 11015690987656) (lf 12529518537768) (lf 11015690987656) (lf 11015690987656)) (node (lf 16257413657) (lf 15972892200996) (lf 16257413657) (lf 16257413657)) (node (lf 8671741968485542) (lf 32791128112) (lf 8671741968485542) (lf 8671741968485542)) (lf 209257)) (node (node (lf 31052353159) (lf 24452822070) (lf 31052353159) (lf 31052353159)) (node (lf 17071673) (lf 31193878584) (lf 17071673) (lf 17071673)) (node (lf 33484556981) (lf 16240641859626) (lf 33484556981) (lf 33484556981)) (lf 13426111840296))) (node (node (node (lf 39129733) (lf 12527371054104) (lf 39129733) (lf 39129733)) (node (lf 16243074877580) (lf 14522662278152) (lf 16243074877580) (lf 16243074877580)) (node (lf 60951) (lf 6696731814679564) (lf 60951) (lf 60951)) (lf 199957)) (node (node (lf 42277513) (lf 55617564) (lf 42277513) (lf 42277513)) (node (lf 32930883237) (lf 14522128550932) (lf 32930883237) (lf 32930883237)) (node (lf 54887) (lf 11702187873300) (lf 54887) (lf 54887)) (lf 200005)) (node (node (lf 10069194215795726) (lf 14591099705384) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 8740173341) (lf 15349988228134) (lf 8740173341) (lf 8740173341)) (node (lf 17073763371176) (lf 16380778830910) (lf 17073763371176) (lf 17073763371176)) (lf 214393)) (node (node (lf 14103629321) (lf 25789759546) (lf 14103629321) (lf 14103629321)) (node (lf 102083) (lf 16246166313022) (lf 102083) (lf 102083)) (node (lf 66974455) (lf 23905461296) (lf 66974455) (lf 66974455)) (lf 26220216374))) (node (node (node (lf 52240007) (lf 39885848) (lf 52240007) (lf 52240007)) (node (lf 29130279) (lf 16383591111688) (lf 29130279) (lf 29130279)) (node (lf 23374409) (lf 16236615331852) (lf 23374409) (lf 23374409)) (lf 218399)) (node (node (lf 28628560531) (lf 24469072926) (lf 28628560531) (lf 28628560531)) (node (lf 5586648824694721558) (lf 16247765915668) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 8530729332999330) (lf 11704364717092) (lf 8530729332999330) (lf 8530729332999330)) (lf 211285)) (node (node (lf 18979) (lf 23110644780) (lf 18979) (lf 18979)) (node (lf 17071675) (lf 15349989276714) (lf 17071675) (lf 17071675)) (node (lf 25028547102764) (lf 8597240898675748) (lf 25028547102764) (lf 25028547102764)) (lf 13216056901656)) (node (node (lf 31182900388) (lf 17068231528512) (lf 31182900388) (lf 31182900388)) (node (lf 30922343558) (lf 16799283079276) (lf 30922343558) (lf 30922343558)) (node (lf 33484559065) (lf 16379155083314) (lf 33484559065) (lf 33484559065)) (lf 83532))) (node (node (node (lf 11565309168772) (lf 14591099686940) (lf 11565309168772) (lf 11565309168772)) (node (lf 32662447763) (lf 15349981412364) (lf 32662447763) (lf 32662447763)) (node (lf 63071) (lf 11426506755086) (lf 63071) (lf 63071)) (lf 204081)) (node (node (lf 41758355) (lf 28495620126) (lf 41758355) (lf 41758355)) (node (lf 7664855577) (lf 31733923948) (lf 7664855577) (lf 7664855577)) (node (lf 64346853) (lf 22858985514) (lf 64346853) (lf 64346853)) (lf 211297)) (node (node (lf 30781297317) (lf 47215668) (lf 30781297317) (lf 30781297317)) (node (lf 33324599) (lf 31197024304) (lf 33324599) (lf 33324599)) (node (lf 62511336) (lf 12254361707558) (lf 62511336) (lf 62511336)) (lf 42778652)) (node (node (lf 6588487181) (lf 66649160) (lf 6588487181) (lf 6588487181)) (node (lf 11759152057324614) (lf 8174200038640648) (lf 11759152057324614) (lf 11759152057324614)) (node (lf 34291441343) (lf 8389848737566780) (lf 34291441343) (lf 34291441343)) (lf 11840162641944))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x758c0d618d9e9132fccbe75887557a5de861d55db7134895a76d4cab35d8ca97a4c94a06982227689da932bccae1348e9a791cd621d55db70559db5754c6067914d0739d8d05351dd523515e8f2e18bd17a2cbde1ba9de973fc96a1c59cfd20fc81620f5d4f0699d4d7a1cc9e3595db776d8755750c94a7505e8323a8bc979fc1ae7505e7b2df8bc979dc1ae09c5e631669e621675e7332d8d221724c430048dfa3105e6f27b89bd79ac1e608a5c0b25887027025e67205819e2105e630258319726c9621be9c09373ce123734daf3a68dad08cc2d6726422308c886e0885e5f1bf9e312f0cbc27719d39796cd1a3585e5724488f609c5e5321b886a1725e4f20588c206b8b1e2528841792c7ba1f65e4713486ca1d55afb22588b22f258fb6b998fa12e9af9790c9662df8c0978fc4d26e15def2319ded78dc1f225a82aa0a5824e091815a78d5e3b1349a215fcdaf60e997f178dc1ba7855e330ca85c978bc1a609c485f207885d78adda208a5e2709686860688271178c1ae2528b1e75045df17788b21785e2325281a60799d4d787c1fa786c8e60915e1703b80ea0125e131719e0f1999e0b3479e073a48d45780c8161e28839346ce9a3464dd73a68dd62205dff2e28b9226f5dfb13685c577dc52a6724d7335d8d7177ccea636cce5a36c5def0698229704cb6a1809c1177ac4de094485f072885d779cb862f25de327e831525bc8ca25b4cc335d8cc1777da5669e85526735ddb32d85c6348ce823485dd73818c933a08c91399ce763995dd325987120a689323025d6f255825e25b8dfe3a681e61bb9d6d75cdd7232b5dcf23489560979d9e0a05dcb2f98be226f5dc72098be22c55dc3255896d76fc4ba6ea5dbb207885d76dcd6e74b828576cc13209d48572078855383ce123835daf066850176ac25a19f8271769c272768cc9e3235d1b09581e67468281767dc2608a5d9b0799d5d74eca6e74e5d971c585e5764cb322cf89bd763c1a6750c8167505d8b1c48761761c4de6f15d832b89d7f2b989bd75ec8ea0915d7717f85c575cce9a37f5d6f32b828174dc8ea74d5d6b099815a0a55d4f23188167535d673839d633848d6d3a5ce9a3a55d5f25886c20978281756c7de370cdc23a48d9574fc8ea74f5d5715d85e5754ce923a75d4f210822a752cdc23a48c8d751cdc23a48cb1750c842371cdc63a08ca209c5d3f0ab81f20915d3b2df896629889be2f98ae23015d3707e824574cc81e2ce8aa626f5d2f3848cbd74acdb609c4c9f3a48c9d749ccae3a68d61748c1fa2e585e5747c2567059d1b09c9d1732b8e9a3265d132df9d0f2d09d0b2388bc9741c8d225b42eb01d82e9740c63e237822d716c1167164a3728e8a3622d5cff2e58c0973ec9ca2e98a4d312c2d228e8c4973dc08a0535cf33258cc50faca9e045845a0fa5c5f7178cc9729ca2a7295cef2ed8a4d73ac12624d5ce715d8bc572ec2da72e5ce307482161945cdf23a824971dca322aa9c760d45cdb2c38bc9735c7f22b05ccf0b69ccd734ca0a2d34d573958d55733c19a1609c6d732c2be2748bb60b9864a3328e8e34b5cc70a48719711c2da173851271189aa00a83511e7c7761fc879d362cdfa3625cc31dd88361e65cbf0b689a626c835200b851172ec02a00e835226a851172dc2be279855e0b95cb32a18abd72bc10604e5cab02688520764e732b389bd312c0c60d34bd73128e712f1cbc62248bd538cce7638c5ca702e835131ace8e31a4c2b30a8011728c0ba0f989a60d45c9f0b085b213a5c9b2a783e5725ce623a38e2d724c77627888361e75c8f0b380961618321340c3f22b54c973a28d01314cc523254e6f3118e6d1ecc77a1ec4e6b03188b5361cbae2c84d7b3618c3f3958e6930bc1922c082ca35e8d8630b8c3e3408c8239a84ee2c9861a06d5c8b0b3808e1178311721c0ba0d25c8331a9c5f3a38cf5394c3420d1802a26983ed338c2ce7174cdf3128e5130dce8a337409f0b3809e284831d28bcc3633840bf1df80be28b87bd2a6ca962a6893571fc2ce2838b0a0c8801e1425c7b005801a0d289a60f944e706484e5342cc3e3424c871de809e28487a91ebc77a0278a121eb4c473118c8533ace8a33a5c3b0b2837a16c9c3a00284ed71dc02a0f95c733938c7337e8c71360ce763605c6f2c2850d71ac2ce0278a120c65c6720d9049333ce763335c63277806e0bc5c5f2838b0a143801e0c84e2330d8e222645c5b2aa83e5715c7f24f25c533a68cad713c11e2a783ed712ca322a48ae9367ce5a36754fb53e94fe22d5c4714489b20fb5c43099804970fc746146864570eca1e0cb4aa72a98aa224d5c373808a5f3a48dc1296ca5e25c8a5936dcc9e3a48e011fdc7e21fd4c4f3138db570ccb1214357f35fc980a0de981170bcaaa0fb5c2b08b9c2732b8e9a3225c2323a824d707ccbe3848ea9094c25a1a1866508fc252225823d706c1fe09882a5705c9620959c0d704c4de1715c0f1b39c0b07b8281701c19a1425c030af82e9) (ReplayFast.packedGroup 6 0x7a84de1ba8b727a29e0a171495725592e57eac6b21d7504f0689fbd329cca635341df75c9f9d075c1de00781d5255d1264b18956415904e4ba9faa06992ca0ac91aa7f882560799fca1ad8b1a0a08bc632d8a7a7f45fe3069894a46a82560799fca1d78b1a19c8bc609c8a7a3289fd34858c9203582257b6cb7e3029eda3044957413912625292c67f492ea4bc89562e5870e30292c22f6825a4b69dc2252881637f8de21f892d57f7cc923819dc17f4d2ea4b191264139fd17f6dd3a2f15fd728a83517f4c2b246a894a4ae92c27f3df367c25fcb09581a625288423968dbe19c9c527b5ded61d75d470a09d462104e1f0478e1d7f1caaa0f95fc37bc88097efc5fe08a5fbb3468c897eddd823015faf7eb92e97ecca0e2d25faf4bc9fab30692ed7e9c15609f5fa31ad875d7e7c93a7705f9b2e19e7a1c38bd23028c122cf9f972899dc97e4cc0a3049e7a2f48be62f89f8f28989f226f5f8b7728c057e1c25e1bb82857e0c08e0c85f7f27f9f7b2a489bd7bfc70e7728c094b7c25e7bf504f413904a23492dd413c8c622e904d7ddcd8e3365f7328087a97d9cc063028ada1ad9f662025c0b0959c097dbc2560a05f6b1ef88b536ac9461fd8daa20e5f6736e8cc20a15f0f7c3827d7d8dc520a15f5f28287a17d6dd6a3a05f5709582717d4c7e23785f4f02487a57d2c8b20915f4728287b1732c7ba7325f4323a9f3f29e8bd17cec0ba0d45f3775c9dc17ccc0fa08f5f2f2df8c057cac0fa0935f2729d89bd7c8c8b20934e0b36c8e097c7c1f20935f177c588417c6c83e7c5ca5e7c4ce027705f0f21e88017c2c6e60979ee1775ddd67285f0707a861a77b5f031c58299756c78a2519d5a20f5eff1bd9e997beca7a2f15d0774188411f4cd9a1f45d970828b967655ef70cd8b9a28f4c172e587163055ef336c8cb9799cb1a7995eef2e384fa2184d9f2208d9e1f64dc32a189c62948ac237c8e2d1f7c7de37088392a9caa61e05eeb07a861a08b5ee71ee8801379ca4e3798e2d3a3c20e3a35ecf079825609f5ebb16283c9372ddf21ff4dab36a8dc97a9c9461e29ea620f5e7f3368d5e2934b5f2c8864a2f58d3d2d4cb5e2678b51797dc02717dc5e1355d8f1f8880175bca320d45d4b3339c01718c94e0699dee1e29c6137acc4237a5d332e58c09746c9f61ea5d077528225732c7e21ff5cb315e83ae17a5ca32509e8d71ec85602687a971dcb422f15c63752883d3a6c32e31b4e931849d053a3c2020124e8b2cb9d313a0c8e67ae4e7f23a9ea939dc94a79f4e632589d19396c94a7634c2f1498c2d395c3927324e532dc9e5d390c8d275b4e3f1589ecd25bc95625b42eb27a82e9389c2d63944e1f0b59ca1386c9c672c479f276879d384c2d671d44e70b284e537ec2d671e4d770af9c610a1c9620a144ef0b284ed13ac2ca13a44f30b284f10f5c2c60f547971dd87951e6c7761e642e70af82e50bcc2be0bc48032568801210c816210483b20588390a3c9620a3427f258827d0a2c9620a24bf32578bf1203c95a203480b25688091ffc95a1ff480725688050bbc2be0bb42e30af82e102bcd7602b4d5335d8d5130ece1230e4ca73848ca50cbce760cb4c5f39d8c5d34cce7634c4de73a38de537dce8e3984d7f3a38d7d31fce8e31f4ccb3a38cc937cce8e3904dab3968da9315ce823154def3a08e7d377ce923774de33a68de1350ce9a3504d5f3578e3d363cd5e3634c6337e8c6134dce5634d4c833958c81264ce8a2644c2b3a28c29264ce1a2644deb3898991379ce1e264491737d8915378cdee2454ddf37c8915220cde22204ddb37a8881315cdde2204c3b379888130ccdda22040af31580ad004cc3a004432f30c80110b0c2c20cb5ee307b828325882817a3c8d27705c0f2589c0d76bc8ea7a35ca70b69dad724c0727245c870b49ca571fc2d27215c5b0b59c59713c2d67135c6f0b69c6d338c57e3385c3315f9c7d70bc2da70c4b170b59c2d0c8c2ce0c8431f0b3831d1e8c77a1e848632098b150c5c2ce0c5431b0b383190c4c2ce0c4434f0b4834d0d4c2d20d443df0b583dd0d2c2d20d243470b483450d0c2d20d0485b20788591fbc81e21847831e087ed1e9c77a1e947ab1de87a91efc77e1ef43ef0b583ed0f8c2d60f843e70b583e5305c9663054c072598c05303c966303450f0b6850d144c2da144450b0b68509140c2da14045070b68505701c2da7015edf07e9c210a8c96a0a8429725a82950a6c96a0a6429f25a829d302c9663024c132598c11771cb8a77143eb0b583e9706c96a7065edb2f98be22b99d3a7648bc50a9c96a0a95ed71ad9e99741c1ea234895608b9dd67415dcf0799dcd7b4c1ea1725ecf15585666b05ecb2df9ec72f28bd27b0cb2e74e5ebf7818cb17aec24609381be7855d6b25a9d697adc20a1795eb32df8bd17abc1fa0925eab2df8bca2f48b3274e5ea737087cd7a8c15a05780497a7c1ca7875e9b25881e60a05e9325281a676a5de30b39de170ac0d670a4d9b3a08d99)) (q (ReplayFast.packedGroup 6 0x5a997c25be84b612a95365439661229d45a1a994ba229896625a8722532848612784925b146db259896a1b686d61af91d5532c96a5af848a1209552543967d229c8a622a896622b896a22294e2121872253e54bb11494ba540950952ec96625aa0e21c894da12494fd516c3f258194ce516851683b805a0b88cc630d8cca33d94ea52e80ce259896a5328aaa8388aea8358a160f084d61cb950654a872616aa0365d5c0aa0b056df2598c1e54ccc26513552b1d39755541c96625a86da1b591a5532c3f258194ce516851683b805a0b88cca33da0f65dc54bb11c846e25a94ba044816202e816a5758482577545b533960653a896a516847211b94ba0448166058948202e848251e54bb25994ba71294ca54c848254a54cb122a0c152ed6d61229569516d4ce58194ba116950a516896625a9c4a5368496532811e54154bb533960683b94ea0fc851611f811652e8cca33d96de83ca0f713587465d360f30458b1572dc96a54156df25a9772527a0e259d8496552950702c816152ec2e652e89de5da54cf83b960653395065b754bb0af82ea0b882e672d806e27489de52e603759d874659b47371cd873a5cc550714595060fc849a12984d680d954a1d1954180dc16a82b95d55b7d6065b794cd7f4c9d2286a0360b957a72868a515b7c96a123849a12996c75969532543c0ba0448161541c2be0fc8cfa33382ea0b882e6016806e27089d227989de52e845a12396c656296de2149fd152ed4ba5e954cf581a0ee0fc94f614594ce83e550312684a6536a0ae53254cf533a0f60b854cf279950e274950627a9502016806e516a0f253360fb53d85160b9a0f73328cf61d384d55f0c96625a8721581d4ea25a94e658184725a98af25c384ba54d811205880ba12c9661581d4e683b94ea0fc845a581579702d8049581c5165c189de0b98cda337a07a2afca822af55bf83883bd465c96625a9196581925152ed4ba56f97c25e5a0f3214a08583bd4ea535818657360eb1299521838c966833caaa83360d72598aaa2898ae953ac2f683482f653a844a83882ce306928e3d392a62b7a0d62aa9509838c96a467928a25992a22b7815654294ca832c11e2c556071c0922d53ad4ea062960553ad60622b896a22294ea1a9858683954eb83294e20bd94f6838857a53a865649360e353b945a22b888a83894cd839c24a0ae60e3092a0df087903d836cdfe7e760d722a888a2f48bca2989d91834c9664aa5f9f22e9f9d833ca322ba60cb0619605831c5b249060c3125965982fd6a611294e5581c2f6534844a57795e21239606578848a120951a575a0bb28c9c7d82dc0660b860af25aa0ad82cc96a121849e5b5956a82bc11e02e816158fd63e5d096ee0e2962582ac8ea2f460a7151854e6b7563f58f96fe0e4961958fc3820e7963d170cba65bf45bf170887e16f60a323a80fd827c11e0f9609b0199c01825cc861ea80860f2497325c897e2b060933638c65823c5fe782608b22c8c063028a321758351821c9f602187b1046c1960468049820c86621e9dc275c8281071c8e603b81c6090607f6279aa610f9ba581ec3e20fb811611f5c9f2c09c9d81dc0867465beb112808e05358db005802e07458c36309bea6dc84126365beb105844261f58c36fa9b5610698c13e3ca060c64f7b3de8f8e7c28f217c5c8ba7c560732ed98b981bcbb66d2606b0ab8299077c8ba07760671a18e7509fdf3609f606310c9b717c4cc9e7c460570f4a055817caaa0f860571329a91345c25e34586e6815605b07aa01b234a0196f0dbc28169abe1559965816c55215399a56f0dbc266685666ad43172818315815cd1e781865d7ceca327ce605320188f323c9dc1813c902315604b23782292c4c5062c48b0e30260471208669810c48a1299a1580fc6fe372cade1ee87e23728bf1081c1fe0815ea30f49b2d710dbfa1f29bf1081dea207f82a20a78206710603b77f8c1180dca523578cd91fdc78a1ee893a1fd5f072349f063248e067e760331099a9907fc26207f82997dddf761e5602f0c985c980ac6e607b8d160978d2674b828d793c9d2797456b79381ae1a184de15a602742084de424602329480de807cc6238e5d4b13589de7528cf9806c1a22509e2b78a9e25805c7e22015fff3459ffe7c2601313786e67838d15803c8922259dd136ac7123024da71a193451fdc7f636a8da6366a00b2e987cd367c95a1ee8d9d753c94a07a9d4d801c2567a64d1707b8d15800c78224d5fff74b8d257f0c1567f0828d345c6e6704456b34585697fed3b630693a96d0db427ff9ffa6cb843661b5fff0fd842210798797fec406102989d6d0db426a998521049a916d0db42613842a6a55ff70fd84261079b617fcc4061039ba56d0c3fe0fe985562ddbae62d84126d05fef0259feb28383217f9c7061bc91b57f8c6fa1b886fe4755d9f0799d9e7a65fd302687b17f2c93a21050a722e88c622f90a57efc96a2598729373c1ea08a483f1e2883d345cdce3455e0b) (ReplayFast.packedGroup 6 0x5be4d572598d565b794523089445355c9664fa93e230693e51b6c96625a86da47991a51a8ca320d145c35bd91b61cb83da0fc851654d8cfe516970e4d296fe12e96a682f844e5c18e1a2718e463928e6635586a209b959215e85925b9971217091c14d2d45a5c383da33f91b654d934a1cb83560fc851628a834a02d948a12ea0be041805251c86a204e8d5b31c8d5951cd45a5c396ee0f68cfe22a8966222826e56485925c48bca2eb9452518cade50a545b46d95364d283da0d5896a8388a325a983461d785ce5b986564e68156474538f12794c14d2d1b60f695365bb96620de96fe13084ae5c3a0d65a951b70f6815246596625bb837646d5293575836a57b51d702e8341465c356465953671f8a2a5bf96ee0e991b7522817257851970d5919646d955e28a834a02d95420e6946146dc39e55051970d59c7e28a919605c95fa0e795ed465d1b646594b146dc3a20e69741469c6da259896a47187064e351970e783a252547370d596fa5cd836a0e6839e1cd967d34cccfe0f645af28a85ad33fd63e4658d3233f96ed465d63e0d5961a589836a0e6960e127947134cc3560d683820e1966e127949533fc35e0e3835658f96621279489229c0b60d247370d1834228a80b652c44c702d834112ad7325bd84aa0da967512ac3565bd97320e6839e5279762127c0b6114ca2a0d243db11483da131919612791a625a928e05591a1127c49e0f6876e05c873612a8d5633f845212784c6465872e0fc88aa222910a09b88a613595911cdc3da12791961cb83f25bd949e1358cfa1cd8d3246d4737131873546dd73214588aa2228ba22f28652164821e56a44ab131910a46584c622a888a12a88a71648bca1cde0d21a7d2a6306929d12ac45209b84c622a888a56884aa2f2873657244ab114826e46584aa127872e0fc851622a88ae15f88a61a786567ef958a82b85e9469d54a46985921cc9515469d54222a888a55c8bca1cd5197127872e11483f246591a6135851633e8cce82d817a57351a705e95e1465c3da114813211f84c612783f214591962bc872e593970e717a0b5465c3f204c847e46591a62b7928d469c96625a91a60559291465d52282d8cda3578afa5578af255a91d655044c712783da11481320fc85160bd847e11b84c646d9195475c9d22869ced465d1d682d8cca33d872e1359195494c0a6037519752e9195475d61a83a964d46de0ae0479cb60ee51972be83c9443c0a603644ab12a849d229c57e16495991cdcbae4a9473309b910912dc5b243b44ab0f6875d127c3da5f0849e49487365bd87325bb449f49a88a612a83da114813225a847e11b849e0ae910e13180fa00d803e01183ba0589c4612d449f578896625a872271395f61279519443ca9e0b6896a0ae80fa0ee83ca27b8a2a26f84fa72e83ed12dc4b644344c72bb95bd12dc4b612884c512dc4b65be510f55a978a127970d229c8a649a88a64f888a625993ea2298c1a4f988aa2229f3d229c3da44388a646d9195470cb022c851b725a91c21b786d21b191b5470c96625a91d64d286c247051d7259896a1ae86ce47552530f6919754a96f9443c8aa22b97c217951031d2874e5bb48a7259896a1c945af0d2803626f44ab0bd926a0f682f612a85ae19f87ab5cc87525bd45af2599102308910d12ac2f6259924a30892510f6c8aa25988ae25a86a616b83da0bd856e161926a5f085e612a91961b086c646944ab25988ae25a888a1c895f60ae817209243db0f686a6259896a12a83da58684861288492585964e838960d16bc3da1ea95221a985ad1eac6a60bd858a4a7926a22288aa3098bca4a945af586896625a849e12ac72258b43db1ea83da0fc84520b786a604c847612a88a651644ab033851682d8cc632588ae25a888a5a984aa16ba0e657847ab0f685160fc845282d8cc630d86a61ea896625a87225be9fe2131970e2aa8aea8388a165d59661131c4c612f953682b96611eac5160fc845282d8cca33d86a6259896a1c884d61b684b65e28b16838811e59f849655444b7129849a554a0ae59f43db11482de1a9813212d8aba53284761ea83da0408106259896a1c89cb62c5955212895691eac7aa5f094a61288b1653047ab259896a04794621c8849e52943db11481320b784b62ae86a601985160fca0b63358c7211d94ca1ea813e1fc94e225a89661a9872212783da5de54e304795560f6e0760f647ab145a0b63328cf6259896a05d87222c584d61b6955212997890f6c96600683da1ea89962ba8afd479c6ee1bc91e5533c0b628c834912dc4b6532d48a52ec18a57845af145858e15c96ee5c496e619685ae2c084e912dc4520b786a604c88a6516847612d97ba259896a1c8a0e25e084925a444b7259896a12884b5516c96625a845651696d612887225af545b259896a1c89c4a5af849259648a711488a612181320b783ce11d848e259978a1209c4a59f48a71a997c112dc7225e044ab5f096f9114c8a653988a651686a625a8452))) (q (q (ReplayFast.packedGroup 6 0x68d5ddb1369dd97c6c2da0b485f17c5c2560689d9d757dc527575e3307b86fa78c4a0328089fe2155e7307b86fa726832a79c5f0302281d17bcdda279a5eeb1c68c097b9c1568055ea71c387697a1caba53b841a10c9b29785debe19a5d7302c8049756de8609d5d4707981ee4205d0345f915e1e291696f9d3926f9939573cc3ca0ee81f67f540f703d81c208f5cef253813609d5c7304f9c722b048632cd88613ffc4da168497b13c897a0bc4ffb3ff82f63fe5cd31ee87cd1f4c7d23815cb71a3914d727df623585c4b2169cd276e5c4732a8db9230c8c22c7825606b868e7505c2718e862648a483b1e288c225188396fac89e3015be71e293a15f0cb9630157bb3778cb1583c7e258357af1b786ce4db578b16989fe55457835bc89355dec99a2b483ee11d5773035822d5dac08e5ae57636f9855a6b24b9f26b89ba2e796455d3c3ba72183c95d0c6164bd4b8f17b85de2e3850d1e9c7a61e88c8602189f60f24c572bc8c05245cc562455737025831d5ccc2c60b2866d5afc0965af5713066850d5c3c3420d180c228d412b04a83ed5c1db8614b9b7d5bfca060c756fb224889617956f7225889217a96260cc56ef1c39d315b9c5ce1444643190906e18b9039080c5de17b820214356df2e58c115b5c88a24d56c72a783e15afca060c856bb283831d4ebc7061bb93ad190c63219092215acc4ca68843330cc80495a9c6ee479569b1c3875d2d3ca0e2d356930b385955a2c3d219a567f7bc880159dc6c207991e67099d0159bca6629c9dc9598dab256f9b3d596c2f60ee564f0f9899a0c856471df882222d4147051814a012563f26689a629f562f22188a2091562b2249f49589c2da0b485e9586c89e209850e17a56170ffa061583c8162518ddd3baceee3ba8049039c1ca7cc40e30388002039560707e9f2957fc5a61658b0a14455fb3cb8f32012483f251883d16bc2d216b55f70e29fd1345c4de34555f3097a011413c1ea41355ef22f9d59578c8be7a9554b2379549577c6a61d755d71499c9d573c93a7c555cb155a0a556fc3f67fc55ab7f98bee7f855a32379ee9566c9427d555232599521198ca0a198559307ca069562c0c282255830459be90bac20a7c042bf0af82e91e7c06a1e7557306a88d224e884236f9c527a6556b22e893a7c6555f1649fed555cb922e29dca7608c0d2a9c7ba1ff412324d81222a9555316985962c28b49552cb6a1868bb9550c2aa07c824e75a9e1554dc7e27b9552b3ea8c263f95523208877e23a8b7e22d551b6f798ba1fc9bd5545cc1a3dc550f23488c63f3550b1a9876d541cb7e82a55036f099ae147997153fca7a0f154fb81e847152cc94a52c54f725988221df94d72e594d53fbdb9e3ebd9321229b593e8cfa23098c223fb4fa33e88c1a3eb54ef62698be100987553ac25e07754e70968e59538c8e221654db23a88221df8b86535c1fa22d54d307c9d79532c6860968271530dca236d9e2552ec1aa0688ef9077c1de0a054b306b825675151c31a391c1529c1aa666549f08285ed51ec2f60f251c306b894a747485323a9e79198c8521ec465f19889121974a6b29a9f25396c8c639651b72898aa226f4d570479fc522ac18a0f245c30248a021ec44070f687364b185c235588aa5bd961a101843a5a983ea5c148ab0f687364b185c235588aa58a83fa10b96160fa964522ac3da1cd92c61708d5610783f651e83ea5ae45c352794a617091c246d45c316488aa22285c1529c3da1cd92c657895f252983fa10b95de0fa95fd527c3da1cd92c6527831a023809602091b6529d5e257c842a534549f22a888a28385c151cc3de0f8801a51c469f1a792a9525cab626f548b73c84f1520c9a60f9547b5da96f610996293e3c08e3e354732668319516c1160f7538f27e808e0c6534b0ee92154a4ca2a0d14e4b2c084f1355cd5653994f610794d5355cd56586842a58a4d5710884365bd4cff2f58cd922bd2ea30892f11cdce4a1cd8cfe4a4872e22a88ae25a888a0ae91c2355529325991034a78c224aa4d57440824933fc7361cb896a35582ba33f83da22b888a16191960924d571cb88aa2228bd235551e70979e99470c96a03e82b91fdc8d61fd519727e919546dc8ae25a888a83951970ed916f020831912ac3b212a4e673998cd5440c58e1704e6731880d9392d5e21d495ed34ccc1a45b47ab7fe93b11cdd1021ea46db17385a1170cbca35544ab28a80b60d343db0f6896625a84aa1a987221b688aa22b8cfe1cd856e17944ab12a85c20f6835634c873612884921218e4a59b969a596839e8359689392c4a21a8a0b134cdfbe12ac5c20f684aa34c9195386dd727284d330d584a61228d328388a325ac834a0e680b65204d330d5974e386839a4e344ab0f685c234c88ae22a85ea15e8e4a15f929212a88aa259888a2f28e6609b91a746391923069185399ce6659b94ee0db817e5254e670da839a536817e51e4e4b568836a5604e1b5eb839e5d345c317097c217086da) (ReplayFast.packedGroup 6 0x871808e67d842e680a1ca68689d620da1de3638c6667f821e30b80e267e87ca15b9a0e27e9f81877c0560fca1d666f8aba68da1c602399f610b9a028729a1a2759cc21f29a0e27e832267f851615b821e39b99f9876caba68d818287161d7109840e67d4e4b0648e49874c0867dc50af1fc883642b61cf2ec99fd610e1ce61083f660f61cf10883fe66f61cb1629fe968dda3610c841a67d5a3768483fe68d61c7611984a1009841708c0fa708568b19e9689870c2ea24c9cfd305c2ea24c8c1586fc0fa06361bb1ee880986dc92a7cb4bc32df8bc1597d6ea5b885b259761b31a484ce1d561af1bc8e097f4c94a7f461ab2b78bf1869dc527db61a323a9e3557bcbc67a08a4257b619f1c18285866c0fa09241ab06a9d9d865c6f22b78bde2fc5ed70959ed55cdca0e5cd604f0b682d2177496332e8db232d89621ee8156813880d57bd62a7c8819e03395ed535c9665355a976a599c16b5c41a6a45a9767d840a6114ddb2e19d0d32accaa37659af843a05e3014ddf73288ca24f8ddd56fd9ae7fd95be6cb59af6a99ad61009a955d8c8c6079825606ba10a767854a52c4e3f66b8e3e5d861931e287dd863e0aa27c8851757c86e7578c9979dc94a79d618b2bd9add79ac05627287ca20d879a79a8a55861cb86179618374d9ede01f81d985fc99628a8b5a2f35b0f0ca9b0d7f0c7ba7f0617b1bb96a67af8e0902cc7120ab81f256480b20a85ee32e181fa7a0a0aa7d085ee1798a620d2802e71b4e0b096868a5a24ddf3829dc121cccb232e8dde36c88722035e2b7049fba4135bcf11e858611d40c703183496b7dd3a2f89f2d08ac1ea18682296afc1a21889e2932fc5f632f9ee16aec8a222182491f4c8ca1ee87d277059e727b8bc5669df5237f599f2df8c11522c976261948a0bc58eb120848e12299e6698a0ba63a596328a9c7d525c822209892624a9495158c5626569a7a1559a55158c562655854a658456315185626994d7b27d87b12c9c8367308d7a2c9497b33b8cce3418979659ca8a0f54c4b312834e03088b5638c32a638552b54a8fdd159c25679c452b6598566667855e14a99a5659d9666af9ade14f9ab96afc52e1589abd659d96665b853265c599f159999e14e99b9159c56615685366f3605381490d585dc19206d61732c084ed85bc9e6159806e0bb616b27482ed824c5b282461670d782ed858c9320a94dcf1828dcd550c1f2093954205d82620a5567f05586d60a1a08259f615f117938d39bc19220d8b0206d8e6e2ca41b306481b1856c2b61da4ef70b382d20ee4eef3bd8eee1b98ed9855c94e502427f09588ce250827d854c8ce2509f125665a5f0f283be02d8351674da5e674609330d8c965d5898213b479727387ca038a0921e556ff5bf847a0c45dd30ab81f22df9dd102cddd2224824e09180b201f8119853c082852c9fa0c7614704783dd850df3203e9c8e0ee613f20a881e076613b306932d84dd73e2eb97b184cc2ae84b4b0b2c2850584bc70a1da428f09781ee1b9828d5cdc5925cd612b029a08b01480dd81fc11e0fb487b81fa0891f6c86e21e87d9217c8e6217612707b94e9848c4de17e9afd847c5fa0ca84de6bf47631c287617e4c70e2e588e27e4564f00a834926cc56e11189b2143803a593611b018826e04e61171fc810604f5ac702d83aa03f5aa36a89ac60dc9a85674d9c2672839e674596b65a853e6b2607f845a07e1078422633607f84598ae10da07d845c43a10f8426627608b845a08a614844281f608b10ba089845dab2617842a6b55a5f845838a0e09a5d845da320e49a21844ca367da610f2ab83e1842c1a23985f53256893e7d45e3320788262d65df32da861678c47fb21c87fa37749132e583ee2ab8c050a2c28a0a1887a21f890e244880e77c8bf126cc01e00684460f989b2143610701489c61fc87ca1e56103140850600b89aa0d459af66a99ae1579969819c25a8195e3778d826255060ff2df9f4183ec1a676760f70ad96057ecdfb216760f327c91b583bc20e17960eb0698e61839c1fa2e196257fec5f61d55fcb4f68c225105cbf00a83ed219ccba7fe8db221988092acc8ba7f2483f22f883d04acab204a5cbb1739cba72f83ed80fcb7280f47df22f87dd718c8c67185eff2e59efd741c8c674160d715f8b0a2d660d31ee88f1830ca6e2f34807055880582fd3c230893fd82cc62217f934d82bd3e6829cc22514608b10c9855142c82a2098509394c6123944e930358e9181aca6e2f148fb23388f97ecdfb2165606326889ba2d556930b696917c3cdae71489122429f0d814cc1a4365e6b35f8e2d23ec63279a48f332e9c5236c8dfe23c8801201cc063028ada1ad9ffa0a188fa2439dc2382880580dc93e77060174d1a0132e5870e3045ffb32e9c5236c8dfe8145ff31ee825e7f05fef1be82567b85fe719c95997f8ddc67605f232249f217f4c1a62105fc71a29ced555d5563025f6301689de0bb5f5702581d97d2c146063466302686617c9c43e)) (q (ReplayFast.packedGroup 6 0xac876d394c5fa39452eb03e92e70ee9fd60f25053182860e41452db0d79b8d4b5c1ea1379d754b2c1ca1fb52c32e19f3d4aec7165b752af0b482ce0ef51ab2529e2d449d9fa1d28e6d415d58a3ffce6a8444f5f1879e3d3d6c2563964e536ad835a6df4dbb095959a7458281351cb722f79e8a3518bf1330c3b212748af07e9cce17a476307e88a6093428f0a388ae4b187627eb92f24b292da0ad876a1ad92d63d78f5a23a954246a8ade0559cca36e8cc20a24b072e08a622f447630a392ea41588ae4b19fae7b892f24ab87624ae8b0646a8ffe3949efa1db8b1a2d0912619c92e653992c1394c6fe07a92161848e523479e061db86724b091262f7825a68898ea19a4fff0ac92c52c1c7624ae8b7207a8f5a4b187022c1876e2558b422f19efa4498a6e4859c0a79886127764b071c0867244992c225082567028e6e3988bde32c92e60679e062388b421fb86667be9c6a3ff476323492c62e19d0e4b292e6255876275591aa2c19f95755c0ce03592167be8a7a7ae876d1d8cb8674389564b1870a08287627559ea57e5c1e60898c8a71492de4b05f8376882257b8c28e4ba90567eb9ee248592ca035862a449894206882223248e0625b5f2b07a8e517b8d0562349efa29e8b1a4499ee24ae8b862f488e24b9a0664b05ee377599e17a9d2c62e1870a7429ea57b1c70a1d75e0f17fa05977dda4277d9a552e6c9aa2e69d4f14385e54bbc2b21da4a571bda109217c2b61db456b2c7860215a428f4ba885e0a392c629592ee3d68f5e8628bc54bbd2ea217828e4b18a563d68f5e86292ea217828e4b18a562dfa0aa4158b1a5738b0706991250a3c72e20b9d4e4ae828e78390562558b0646a871280392c279e86e24bb861a6964b0720b9d4e2c192b9783c82e75392ba3d68f5e02c91aa2c1cb064b05d4f1c394eb1cb876a85689550a3d2ba20b9e0e2c68f5a3d792c20a38b3e4bb8b0646a80b241591261869d4d2c1c1ee1b994e90a3d2c24ae882e24e9e0e22e9ec64bb8b4a2da8b062e28daa30192da46a8ada05581ee0a389624b25ec74b08f5a3d79eda39f87127ca9055783d2ae2d48b7e4b092ca7b192ba2c286e27838b5a2c18daa7cb92da46a8ada07b9ff1783d2c21378b7e1cba18e41589567835ec71cb870e7b89ea72558769217cf5e3d692e67b192c67a99c9e2178b461ac9699217dea67b192c61c39faa7b192c67a9870e2e592e6302893224792c24ba9126250885e415902e7cace4246a5ea77b192c64ba92e64ae9ea646a9f2a3d68f5e02c905674492ee18687124b086e20ac9a597b1d2e63d68f5e2958b7e2389ec57cad2ae4ae91262508f5a3d780b24159ecb2349fde6785ea74b992ba7a988e63d68f5e7b291264ba92ee7bfc8ce7265ea74b092ea415912679ace1a7c25e0f17f9a41726c9420959f367265d871829d6707a9d277a49da277b5cc30ad9f29727c70e5b78ae67bf5c9700d80460849645722c8e22f45c076c2838a6bb5aff16a832a17e84de67f9afd68fc86e7705a370ad9ea568ccb7e6679f963025a1f2df9ade82a5a1b1d59d267055a0f6bc9a0b64684ae6cb59ff25986a286d970d67ec256231a0f9678c8d241359bf78385bd652dd2e7c245672da8565639c68617857df727875532bccae0a1502f0ac82e939bc94a83a4b132c48df71ae9d85363dda23734d7f0959d9d359c7567599f9d2c9de763268c9e3468d4235985be19784821d54a574ba8c264bb486b21a9e11294cb3a2cb9d81292c0a61f280de8078a59174c52685c4313875831210099c217483121008c8668b45d30c4840287585d2670479b37d8d85174c5d20c4840268c879a2c9831210684022aea1c60fc89fa723805e276808e7e0a1ca145856e688994e68f9a1e0878e6d1e6c5d20c484021e697de0fc919668c479b875831210099c1174c5d21f28312106840261181825f745d32c98312106840287583f217499c2611808e722a1ca145858668f994e6888bb229245d30c4a1d6174805e106840267097de0ea8d8e12b99e1174cb260c4841a100a1d60fc879a2608a1e6709846678808e0eaa1ca68897de68f8d7e14585561499f826539a1e267819a70185d207681ce239824d1e6c3562c989da0c4841a100a1d60fc8a526709846363808e5f7a1ca6889a3e2ec9e6a295994e38b85861e64a530c484ae2948e3a31883560c4840287599c267883aa49497dd294c3562944d8f61181666394a532768a512c9c31210084166894a4b01c89da3198b26362898238e8a4935fcbb227683a62c89c962964c6701c9cc1284c192824479b35f87990c4e1da5f6a1d666f8aba0fc9a3667da1c610b808e6808a128579c6a0c49a0e68285861f283a265299fe08f821e40b4a130fca1d666f8aba68da1c602399f610b9a028729a1a275a1da5f683563199c8e16189fa2849a0e68287ca1e68d8a38ea1ce296479b01787ca1e6882e076803a73d4c6787599be87697da6528c663219a09319c0560d583f287599be2ae9a36) (ReplayFast.packedGroup 6 0x1df8b9e23980720d382b63f7877e01189ba144802600d8c1a3ee403700d89ae0d482b614d9f324ba8586217453726b89a229f8c1a3e28f520ca86162919b09009c02601189a2076a0627cc831e14d95151dfda361df8712856477f0ad89ba01185121df8f861e48f161378602690479325088ce7f3477f0ad89ae2688036542876e0d4a14229f8026268831a6748f4d1dec7121da45bb1c4959114ec7e21ee8dfe3858dae35c9cca20084a61d5434f01c9529058c71673f820a858407316e8ff60d38072009804600f80361de81623ab8f023be853a3ba81ea1fa94e23b68eee077453b0d3816201c8eae3c09aca67e8e423b6416301c834e1de89ba011853a058850e1f941630d38fca01c877a14e870e67e825a00980460749aca00f8036058875e19c86a653a877e1f786ee3ca87923c8485b36d9ca11f7c9b600f83ee1f78f2206983d266247df39b8e423f3477f26d803e0fb8eb21bb81560f4990d1dec026011877a74481cd14ec25a01c834e6b2802601181d21df853a3b187ea3ae8eb207b86e6077453b01c834e6b2802601181d21df853a06987ea3868f7914ec072009804607489ba144853a654834e0ac89b6009807201181d200f803666383ee058998212298dd14ecfd601c834e6b2853a0098046074877e54389b600f885a0fb88ae3d886e207a87de36e8f161c482b265747df19587dd22bc04626e851209688ae19587de3e148af00989a27508b1a1688bc616786a629e8319216c9ae00d83511dfcece3f381a61df8f7e26d803e26b80360fb83521b887de1958e623ca87eb1c492ed1f7d97616c99851dfc04626e851226d803e26b80361f7453b01c834e00989ba011851614381ce1de87e61fa94ba14e877e3df47eb145804626e850e00981ce1de87e626d803e26b80363ae8ec63ab84de06b87df0fb83526639982120997914ec34e145804626e850e01c8026073877a1f994ba14e87dd1f9cb7e26e89a21c39ab617947df01189ba145850e009803e00d8eea1dfc5fe13799991decb7e259877a238885a2478c0a36a870e725453b6b294c114dc5366f0852614e996916ec77e16e8fa91e4c1a674a9f9d1dcc87e2fc45bb2fb89ae26d8aea00f83ee3f28ade1bc803616e81621e487721f79942644875a64f991e195848264985ce64147df0558f311e4c9b600f83ee26b80360d4872a6509b2212b9b751dccade26d803e0fb98f28109a3916ecade1bc82b216e870a69f45bb0ac8ade26e804626b803614483523e19a6269385b267c44e361f9aaa6a683fe616434f1df8fa901cc77e3ea807275582b626b87623e140af7cd9f6d01cc77e3ea82b61da8fde1df8faa0ad877a01c80ae755834e5408fd50d3c026268831e0d38f723b98f6677488ca7268f150d3c76e19c85aa26b80360d3804626e851213784e23d48e5284844e313786b601189ba16a851223a9dd254881e213885ba6bf8ee116ecdba671854e69044e301189ba16a85126bf8f1102bcfb61df8faa02b85aa0ad89ae00d876e19c9d560d38b723f287ba2f78bee1ad8fca26d803e26b83ee2ba8ade8658e9e3a99e0636c866a202815212284ae63e407301c80af0968f0901ccfde1ad877e3ea807202b80ce20b82b6009804613881da3ed876e16395ee3f044e322e88160ad8fca75e962a078a0aa0778a4222b94d102bc2b623a9f1e09381e20778026011803e00d95f901cc77e3ea80723fd882e00980460ad823e0768852163876d01ccfca1df8faa16a8fde6b282b600f89ae00d80fa0d380723d08fba7748f1e0588156638407320b80ae0ad876e0338a421ad802601198a201c8d920788d425489d7a3c381da1a9828e3d18e0902bc2b6009804682a8bc61db962a16381d901cc7ba16a89ae00d80fa0d380ce22e88160ad87726288d9e3648d963688b6236b8a5e7a08b1a1db8ab21f7867201c879202b890a2f68aa62b69f2e3d140af3508b762db895a378973219a86661f987ea13885b616e8dea6bb848a02b48af2dc8d9d1d8c8ea2e19d361d888ae7795d5723a9f4222c9cc16b2daca3f754d30ad94d23c75acb2508f09538c25e0968ed91dfc77e3f74f472f78ff51dfdaca3cc9aca3d186c20978c22538877e3fd54e307781e25488ff51dfd522078877e20888ea5358b7e1b0872e1de9eea3f5891e5388f0a067867e36e4f473d18ed56b2cc223fd8f463b5964707c95213d1cfde6b28f463c281e230896467a49abf3278e027e7564725a8ff62df96462388fd53d1cf0a3d18fde2348c222508ff66af8fd62df9d0e3db4f473c2867e0968e5a7a49d262c68c9e18d8e022f18a7a7e78f456b2cf327669c5237f8fde234a0363f055032d092cb23992c914ddbc2540852214d9ac9702c3b68535ab72d69af967ec2b284b492324a892222d58a32329e4961fd87e108840a6cc587f62883f661f58eb2a7a09d54cc942530544b54ca0ae512553354c93e939ccad239c57e3283a0d55f6d7da5f886565f9558b0729e1920ee00a20e52f3)))) (q (q (q (ReplayFast.packedGroup 6 0x5ad841e0b7817e11b828d01bd6ca5a8838200296b610782de20780ce0f2921601b846e1f285c25b040df1f293bd002d5da0618009026c7ca7d396c101bc05a02183820b88cd6318804e59595f649496d282e952d002d6a20e0806e021804e595881e537806610882e23318cd63258c62026836251f80de00296c2003c9f61e8400b01980860b88cd63188d8a31c8cd23208cc6325806e003821e0368006002813e1e281b5003c6725158812561813a16385725b696aa003879e2be96cd003c7c21f188321e2813e001800e04280da85c827208685b632a40df84a80e2037952e087800a561858e15c96da5aaa17216a9c850d8ca2a5a894de10882d20b7882620883b24858e7211d409b537806602196a20e084220b88cd234d96ca16096ca5a8838201b82de207882a2278886085818a51f83ca087958616381d25b68bce0268bb25b082ef1f29275022c04a05c812d01bc0860139656207889e221808a561837a51f806e5a883820bb96ca0d896da2f38bb24c581a644c436357696a20b7837a51f8f0e5b3842605f8f0e04442ef20783b248781a643a406f0de947e022958601b80860139656209881e5a8838219883b282184aa48796c216a89ea20d82ee5b68cd227c8d360d88b55198c08a5a88382561806e02196ca85a8cd234d96a25b285832ed875219445535b2889e22196da2f38bb2489437b0229586021881e2288886033838e087824a409906a0de96da20d87a65b040930249d190dec0860229586087838e01b8f0e5b39f623358c620de94de05b910e54b437b3c396ce0b7813210f811311d828d022c08620781d608588a2221882a076807e093947e0e3809a5b089ea02294de01982ee3358c623ae8d79021c516153855214795865b696aa02196ca0e4808a537882a72a85825b0811251f408b022a13d044cf0e5b380865b287ca10f8379021c9f278c404f0c9804e1458dea044404f0d7881e0138cd6318808627a89de27989d25b096ce5b696ca170a086537947e01980aa036821e1989585021c086537816e54b84965a8408710d8085160c81e20a807e16081d930fc1d208dc236576464f01fa13d10dc18a57643632e8864d021c04e02196c201d8cd63188cd230f835e0c9881e51f80aa0d880da561821610d81d616385725b696aa2c08d8510dc1320b796b610d846e4d2413b04e810635ec17a54b40873358c6235e94de0218cda357835e2078f6251fa0865b29f462879cfa5b64f63019835e207882a02a8362036958608581d1021c086026947e56180aa0d84d7b3368d5e0d7881e0248f6235e96c93d8c81e0248a1e2938bb27d196d9013c04e0d7881e27a89de5b096ce17094de82d84225a8404f859804e016806e51f9586142cf625764113145851e14296a901ec07a208882a0449d713d8c81e20a82360744f53207882a7c04f4756b821e5284f43569821e5264f3751d821e55f4f2b563821e5214e6722196d50d8c362016854e0878e668594f230fe98cd106cf22106986e105989d106c4421069b2d3c8d8ae6cf84126e94f1f7a194ee0ff9b513c5cf1610884320ff9a9d3c5cf1661783f66224f1710084266134f1310884325904f0f27f9e313c0e1362ed97513becba25128ee630693e122fc8be7804eef4f98ee75128c22307944538fce3e3b995ca65b855266e4eeb4f0878a4f64ee738f95ca150854a65c4ee31c697c21c8437b1fc83793b6c5ce8404ecf06681d13b1d8426a5487725297611fec8761fe479701787950dec0760de4ebb014910d08ac8de08a4d471ba8d453acc2b686f4e4b2e599ad37ac82a37a453f14f8e493abc8c67f44c672788c653a9c0826b14e6b250a155394c4663e34e1b71f89a68274deb2289619030dfbe0d480c239a4d9f2e08a2a82a4d977228b5902bc94202b4d9307b8db92d7c3d213299f5275c9d62eb8b5d21ec87a0dfc47e0a3437b27a9f760af4373109843260f43670d983725fc839e0e697fd0dcc3665fd9aee0e89b090d9c3660de836e0dc98190dec366602837e6e343670da837a0dd98110d6c3660d69aa20da837a6ab43670d99c060e083926bd43676a19a820e79a8d0d6c35a0d992d9099e1460f782660a74b8f0828b8d2e7cb9e67c848e6774b9f12684826854b7716c92f92dbc6721db4b6367a9a261269a752acc0fa73749bb23a82ae7c749b7076804a07d8e81268c1fe1409a4921ac68613786e609781ee17fa10a35f88f621a48f36bf929d22bcc9a79d86864ea480305586d60a147e72da81ea37547df09582851e4c1a27f99ed50a2c1562b787062198289009c0263e5477f22c9f4114dc6b67db4513055a19d0d3cfaa3088ff501cc1e60959fa5009c0720098fe500dc94278b40273f780260d38f0a3b589427a389420968dfe3809c523279e263068f6e3fd803619c86a60a39cee3f040375a68f867c28f320ac9d89009cf0a3f7834e01c8fca1df802609688ce3068f363ee87ba1bb815623c8285009c34e67e834e07c896a01c8fde) (ReplayFast.packedGroup 6 0x1488a11038c82620a850d022d6a20e680020029612145856e28496a9015c00a58489fa51f96a20e68002023845e857832272383ae145856e56196565aa80560878a1202a8c5a03640035a8800a58482ce5ad810a145808a000859215e96da5aa96ae2c0874603884660bd830e5b3821a08d947e06c839a5b28a2a52586a216a89d508dc08a0029612000808e14240e30029612042800216496da5ab8bae08d80e20d896b60a3868a4634237038800a584810a00085925b6808a207823617096c2278877615e96aa2c082ca14582ce209882222788862e88bce29a8b220eb80862a08e5e59596d2288899108dd6b65a896ce10b828d038c00a584810a00096ae164808a5ad96a239480e25b3842e08d43630029612042800215e96aa5ab889e22883620eb9cb259585b24d143630d596b65a8800a584810a00096ae1d185925b6857a5aa8b02022808e145881e20a96ca2728bb22c88bd634f9ce101ec5b24ac4003000808a04296b65a8800a584807a5b3842e5ab87464b182f65a8800a58482ce208882a49a836a0e6965651f80b605141b351f96a20e8807649e407b022800a5848e52000810a5ad96a222788a25ab874601e857e5aa81b20ea965617a85b24d341b356180025ad96a25ab8746228888651f824a08790a101ed6b65a896ae1d1808a20785c25b0800a5848e52000958622888865b681b220d9096092808a5a8800a58482ce01e4003561800a584810a000857e5b681b20d896c220d881e43282b658b436300296120bbc81e1eb41b306c96ad0b9c7ae5b041b3576808a087817e51f400356182e600096ae02296a200296120b3821e51f807b01e83aa0bb952d000c2e60d5836256196aa06496ae1cb810a145837a59585b21918d2a34b8c363258c7e13b81b226080020b0437b0b983560d896aa56196ae04285165a8800a58483aa0eb947e5b2805606c8c4634e85810d8c2e6002961204282f656196b65aa96ae02288a2221828e1a2836216c96560ea83ae51f824a5b2821e01d90890d8c00a584810a0bd83565ab872e14596b65a884e63258d2a1929c3e2ed821e5b2919651f42e756196ae04296a2209881e22788a22219fb22f4821a330947e092839a837421b5aa96ae5a8889e228965617a836a83141b70699091022c21a002961202296a25ad94de10a82ce20988225ab823611e82e60d8836a06d4363022881e0b9a0865b096ae08694de04296b6002961222788a20de958609b90fe20d96da15f83625aa437b002961202280821424363330965617a84b50b9c00a584808a020881e20a8c3e5a896ae5b2839e08694de5ad889e221958609b8bd22ed910508dd6a2002961246592160e796c9086c08a5a896b6537842a042800a584889e22182f60ea83b65ab96ca086958609b823615f96da2f38bb2448423759596ae22788a25aa85ea16c9111086d6ca59596ae002961222788a2221859215e96da2f396aa17a8bb216c92b5022d6a25ad94de10a810a0029612022813b0bd828d022d4de51f96a202296b610a810a0029612207882a04e830a08695da0ad81d1086d47e5a896ae0e696b6537842a042800a58488a22219586092826e0878ff904ed6a2485839a5ab408b5a896b6537842a042800a584808a0c292c61d196ad022c81e20a813a074813a5a896b6537842a042800a58482ce24b8926208882a561826e5ab87464b1900a0bd821e43d947e576836a59580b6022413b5ad94de04e958609b96a210a810a00296120b3882620896ae1d192c611e82f643d839e0da96ca06dd65628a8e7104ed4de08d800a584810a5a896b610a96ae1d192c60bd947e0e69269042c82620a850e042813a5ab94de5aa96b6002961222788a214685ea06d947e02083aa5bf413b5aa96b6002961222788a202382e65ab85ea14683620eba149042c82620a850e5aa96b6042882620a850e5aa821a53796ae0b9947e002961202396a20e6837a85281390dec2e600296120d883ae2dd96550d8d47e5b280764c142e75a896b6002961202382ce702807a54b810a5ab82e60ea82ef12596550b9d6a25b2839e00296125ae8551086c82620a850e5aa96b6002961204c821a51f80825bf83aa59596ae16c851a5ad864e561826e44a421b209882a14396aa5ad810a06dc0ce5ad800a58488a222196ae06d9586092826e087900106dc81e20a9f5504ed6ca002961202796c21f29219042c51a5ab40e3002961202596da51f889e2219c6a0c696c25ab89fa5b28bce2ec83a60bb409b0608475021ca2604e4077207809901bc8361fc92cd013cefa3bb400b5ab82de01396560b4808600296b65a8841e0e0806e28a80763348d36042952e12996d2038813b209882227b9f79042ca2a5ad96a21d1881e7219c7e16a83b2191947e085821e56195da3d4846e25540775a8838200296b610780860b882e601d89de5b3406f5a8800a5ad841e0b7806e038c4720a3406f01b95d901dc81e01d80665b085c2537406f01b947e5a8800a)) (q (ReplayFast.packedGroup 6 0x82e848a54740a30218111002c236123800a0de40130ea88a5002c2ce042865a13683fe04383ce0b1813224b8926208882a122832e16a800a16283d604b9512559956e018819228c85d234280120c08331004d51222888860d288a6028824a51780120e6821e3ad43d7136889e22885e624a83d6580875a0a48ee10f5c3fe04ea0b9002c2ce2098822207859e5db95462838a3282e89be0d583ae0ea8a925d7949a3d0976600287ae5d6432f0f5832e5db9f3a55143d75539f3a5e1432f0f59f3a0cb96010f5d56604e86a10dec10a19684da22788a217a848212296720d8d67a54995d20cbc75a731423708d96220b483fe2098822207848e122959e5cb974a54f858a28ca0ba5d483060bd83aa26f9aba5248a9201e87ae5ce41b324a9be9042c10a06c8237120966906cc10a0ff810e14581b256796220188192522897a0f541b3042959e0b7810a13683fe043806206481b212383625d241b306480620ff810e0b1851614f84f2139898e26183d633b832e06c82f60c0972e872975106cc5aa0288341042c4da0ff810e0b1851604281b2331809e08d8062064836214f84f2139898e26185aa16c83d633b832e0289d6e02243630b18d0e3428cf265983d62a0898a1208c4202882e659c960a5a384620a342e720988220b48a320d289be0c185a227f964108dc5160ff810e04281b2331809e2098822569957a0b3858a08d8d0a33c99660f595ba2a08482281957e28c89bd08dd5c62c0851657584ea55f85aa7ce848a54441b333a8c960f5848a261848213a84f216a81925449f3a55f410b12383fe0438516570976e064810a592809e3318cea32583d626184f1042c3fe043882620882ce16297c614f8d123428d5e33c99660f597b62a0897625f848228189be5a58a2a5ea80d30e78bb2293409f01983820b8408b59c969e1629609015c9fa000889e228808a015809e0eb82f60349c8e72c857a5bc96e2597841219592b1034d6ea207889e228888609281b25638f2a15b883659785ea41e409f015808a000810e27e82c602783f20c6809622188a209289e201a8776145881e52196ea06c958e087856e20d90365b8819230ba1763198c7a0348c29027c056022800227e810a027831a0258886228824a20796ea5638f2a719409f0b38086278877604382c6209882211896f25c28a8e06c857a5b886562c0809e0f541b35ba96f220788a2221824a5638f2a20d826e403410b022805620788a2221810a092958e5ba97023ca90ad042c08a015810a04c9bcd042c9fa22888860c68096092806e563807b207883641292ce08787f25d1406f20794b601b9465015c08a27e800220783fe01e810a06c94b61fc80560c692ce0258836519405752d87f204c806a11e9bce15b86a6519805652341b304c80020ff89e220788a222181b211e9bce15b86a609282360e682e656e883608790350b9c3fe01a810e1fc8a8a71c423701a974656797161fc805720d805506cc81e0c69216025839a567806e5d1410b00082f6038c3fe0a3407b00083fe02282ce20788a2221808603883ae0bd810a01e819e20d824a41284823cd407b0eb800201e858657084b255f407b00083fe12382f60eb800222788a2570976e5a59cb215e97261958079042d74a12c9669038c2ce021800206c808a00082ce02180e2042857a086c48e570410b02282ce021800203883fe042821a278877604389fa0b38826208889e228848e5db97261958b0208d8a8226f8a2a17a969616c922d08dc48e0b183d61228cee120956638896962859c7d086c2ce27e8826208839a0da946651d809628a8e720c6410b161846256794660e69215038c3fe2c6881e2288886067883609280e2118904a48581b20e686362559469038c886228819e092881e16780e209b848643f900e04281b31239749042c81e0e68f460da861251d85ce44f40e322188a2092881e5cb949a3d0839a40d408b2be8089027ccee3888a1639c408b022919604c8479022c3b6465881e161856e11886a601d808a5c5972256596665b887f220d836a49f408b22788a201d85ea0ed808a20d959e56395ba1fc957e0da85b248d408b0ed806a207808a49f93c601584d2563408b0ed881e22788a21fc97025d1807617a968e0da85b248e40770ed849d015c9e2207927e72493c630b84d25ba400310d80025ab400b1fc8795000d47e000800a58488a222180e2561824a08780565b2808a02794de023845e01da1ca41785565b6409f002961220787ae5a8947e02280565b2800a584800203895860878886228824a0e696c21e587ca1fc905e5b385563c396d9022c0565b2947e002961200080e2561821e22188a2092881e227858a5b68bce2ec810a431405751f800a584800203895860878886228824a5a8839a2078056537808a0eb9036027858a5b6810b20d82e5027d4de000800a5849de202784625b096ce1fc9031038c81e20a809616181d9022d65602a80525a8839a08780da316808a03896aa) (ReplayFast.packedGroup 6 0x2be82ee0048086001842a036946652a94b609b87f202940db10a8afa0bb8012036832e09b828e0bd9109036c42a2be82ee0048086029826e57095ba02d95b2276806d02dc0523938c72126813e55f81060eb8a2a71f9511029d0fa0bd9119001d76652695a65db975a10c805227687f201b8e463938d823178c721e7813e050800606980d9028c21e16c904101ec4560a34013004836a021849a5d24013004800a000807a02884325a38a9e2818d01028c07a20787ae00480a25a3807a0b7957e01880865a5968227687f201b8e463938d8231c9c92022826e05040a301e800a000844e0a3407b004960a0e0966901bca8673540130d580860028002145881e0288062004807a6588a2a0278f1201b83820e19492821974635d80a633595665e68c7284540a7207a08614589de35d8a863368cde2b087f25ce406f28a809e3c48356658881e592951e0298e4e5908a8602d9632821806d02dc0b6042c9da2b0409f0b58826208809d029c10601882d6209882231c8d8a029963202d9c9204f96523c489fe2a789bd02dc7f22be9641029c81e003407b004807a042963901ec3820e2973d01bd46e0e69621004c0b600480a6002800202d81020d5810e01e949a52d94c6111843271a806e52a407b029810e002800202d8102028835622888860e6972e1119c6a5d4824a5d1973a10c8079043c58a526839a5cb40a7002800202d80a20d5808602982d6593810e52f9c7e129945d043c82220a80825e540a704083560e683a2043826e10a806215f97165cf82ca06499620bb953e5ce81060299cae1dd8e99043c81e0bb973a5d1821a1fc9405040c2d620988222a78a0626f40b728a80b60e683a25cf40e320d978d02dca2a02d94ae0e7949102dc00a0008082208882a0b580b6012811e28a80e2556839e54f40e328a808603884a65ea40e3021839e1299749028c0a228a95b60e7959d028c51600280020288012519839a56740a30d582d62098822207823655e84220e2838656d94666588a2a821951256c810627a82f23358c7204f832e027ca9e79b4087021809e56740870028002832810219c826e04382c6028800a0008132021847e03840870b58086169812e28c960a0e296850b1c42a0288236027851654f9cae31b8cce82d9621043c09e043411310a828d040c09e040810f125953d040c0e20fc80a208d809e0028002145881e5cb8456588953e59a97460418a3235d8b16335802a31c834a04f87f21e99739028c00a00082d62aa809e2098822817830e26f8a3259a849654f817a57a409f002800202783f2817409f027800a00080a2111828d028c09e00280022aa82d620988220288a3226f830e81740a3027800a0008aaa0b58826208810226f83060c389fa0289215040ca26028809e002800222788a2832a05e0bd810204482c609b849655682e615f85ea04342c71259545044c496544410f43b85b21259539040c0a259c957e5498746018826e72b9c8213540a30da839e5a1409f00280020b58aaa04085a602880e204c847e04b8a320fc8236145882a83295fe16a82c60278cd631c810e1259cae59c826e55f410f551955a1d18e55040c1020d5836a0e6838258294ce51b4103002800203886a604488262aa82d620881020ef8a260cc4103002800204085a22aa8a32043892a2278c0a2ba433329c89bd044c75249a41030028002038a0ca1a984560fc82362aa82d6145857602881020ef835a04482c75478496582411322788a217a8002832809e3358c720b1810604f81120cc8496599433320785b25a387f25a08b16282801a1ec42c722788a217a953a54985b2044c75248c410300280020b58aaa15d80e211583f208d8516209882228c89be2c589c2282802a040834a0d4835616a82c6044432f56e87f256c42c70008aaa0b5882220989be2708055044c23655e9642587963206487f204f8c6e31d8d0633784ee2618ac1038c00a8178001028c8262089f8d002c13200280a20f382c6038400b00280a215b83fe0f381110b9c8862278bce0e791062ec8f010b1caf211e4237019806255e410b0e79621015c752797400b002959602880560ff83ce04c8af204240570f383fe015811304c8af20444057207889e221858a5c5972a0bb971a01588362f3971e0e78bb24a582f64b8421b5d488365ce40a3028848e1209695043c82620a96e5034ca1a03440a30028486209882a12397265b99785002c00a19580a2086800a195813219c83ce13680a25a4859e0ff810e28c848255f410f04b810b11e828d028c6720ff810e0f38132145826e445846e0bd90f2134a11a3568699002c10a196800a0b784da16585a20ff80a20b4848e0f381320b1823658042c7122810a196800a0b784da16585a20ff80a20b4848e0f3813205e956608dca32044812f20988227df40a3136889e22885ea120848a0d8400b00280a21209609028c00a13680a21239649028c2d20ff83ce04c80a204b80b60448aba2a482e504bc3ca))) (q (q (ReplayFast.packedGroup 5 0x2938bb65d140a700180865ed84a25df97b624a889e3018826207849a1c7968e1b689f229e8b49003c086022809e145801200182360b88cda337800a00092161158afe3328cf600397b6126968e65884a6558400f27780a62b2881e1fc800e5e640a7277881e01b800e5ce8752135409f02280860028002027828e02984562bf40a702280060a38086592800a000813211f84a6713951d027c006022809e02180a6004892a2278c060a386a602d80d329e804d02dd26a1d49621029c1320df409f001808600280020278a2a582849a592408b001800a0008f12018c3f25b14007021800a000808a00182f6018842a02d976e63a80a31299545018c13a001c086004800602280a2002800201892161138afd018c89a22783f210a80b671a95a65d78a06040975a018831a28f8082386949a2929545028c08a00180860028002226889e02980a20fc80d202d40a300480a6485830e2e8808a00188262078b4a02895b65718bb256740a32e8881e2098b4a1cc80a1029c08a0bd80a60a380b710a84325d940a70bd808a00180860028002226889e22888860408a3e7bd83aa09280a6044972d029c81e029842a2ed975d029cba202992c6255876d028d75e5cb8bb25dd408b001800a0008446162808a02d96c602897a1034ca06040831a37e8a3d02dc886001858a2278bce00492a6022858a209800a00089b21118006004808614580b65e895ba5ed97225ef97460648b0227280d238a8e3a30d8c96318a17270e85aa5a38e1e0ea956252d821e3ae40b7002800211196c5029c63e4149041028d7be2ec9745022c81e1eb84322ae8886001858a2278bce209800a00089b211186720048086028808a1fc979a5e3971a5e7973a2a18a1a27182ca2c08bb23d58de5022d216221889e2f382de20792ce4b4821a02997c65ec979e2868dc21f294c60ea849a02240a72ec80e1028c8862278bce56d832e571959e2ec92d1001c012021800a000851620988a22218afa0bb800611189b2162919609280a610c92160eb80a2570946656c832e2a180b604240a322788a217a80da52a971a5ce80a25a040db20787f24b3904620d821a08794c5029c886228824a0bb881e56e94b65e497225ef97460188836087a17640d8c7a0eb8a125a340072be82ee00480060ed80a65d9975a1fc9285029c0060ed8afa0bb801202987320cb40a746583f22be82ee0048086029826e57095ba56c9576276806e01a8e4e31c813e05c81065444007) (ReplayFast.packedGroup 2 0x21800a00080121d3976e71380a1004c516004808a00182360279c5e0b8400f022800a000807a003808614580120018236022809e0b88cda337800a00082d6209882202989de2bf8a722998abe26f40a70038516004800608d808a02782e23368d5e02197b60a386a602997a22748a1a)) (ReplayFast.packedGroup 1 0x4d92e05590e608282a5003c67672d400b23a9de5001c4de6ed4003001808a04c800e0df800e))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,14524141822477),(1,3392973869116583477),(2,33484271257),(3,17070645),(4,898986927751250610518044),(9,195),(13,5119507910001701913),(19,66711744),(21,1803448733327706628),(24,62215725),(27,6561154026616150029),(28,19664381688345),(29,31316593289),(36,61180557),(38,16241060825225),(43,3418939736209942),(44,8985372407709337),(47,62754447),(48,4439649310555860135),(49,30922330279),(52,34152480937),(55,4474334490240778249),(57,14661586337945),(61,12460950106757),(70,3500503850672786564),(72,4512023977606591631),(74,104107),(81,6837678436326022),(88,34273574542),(106,813190148403008123929),(108,66968787),(109,10456784189973),(113,14658763566213),(117,28501422229),(119,3418733577778198),(127,25543392915),(128,8672011196655782),(129,6838846671109764),(136,19248976242696),(138,19257708261908),(140,31854777994),(143,21515020424),(148,5660817893912503325),(153,13079830937759),(159,4263978980355086),(160,19662099985430),(161,19662099985422),(162,17071119903),(163,88108),(165,11016497343630),(166,13078217176214),(167,13078217176206),(168,13078217174158),(169,13078081645710),(175,20075359784997),(176,10351222039006726),(186,17548070436506),(196,22859012653),(197,16310720352421),(198,15691170269828),(199,15692244011652),(200,15692245060228),(208,24471752326),(209,30917873831),(210,30914203270),(211,34142519393),(212,30917873286),(214,31182112809),(217,31182098473),(220,5781250957926957),(246,58550957),(247,45176458),(248,61429931),(249,31452124810),(250,62215821),(251,61429386),(257,29980981429),(262,8316453928329261),(276,31316856454),(305,24471752329),(312,6696735056362541),(320,24474904210),(321,32528492723),(323,32527967890),(324,19670836723226),(330,8597929985124405),(333,19679414073878),(334,3257276180713898014776),(344,16792827275317),(345,4261164706184733),(346,4263158111562269),(363,8530729735639207),(366,17549412349081),(367,10911423485731878),(375,25549431974),(376,2182844293613632026),(400,6344752280944697),(407,11052161512006698),(423,34156400680),(424,32125833383),(461,58550849),(472,8776738735734937),(476,13449173914909719),(478,34276196511),(479,33464595095),(480,61445770),(484,2643007288973882833433),(486,13835513736753716),(488,59877573),(490,66711610),(495,60395142),(500,3419216906848264),(502,22553966161416),(503,19662099986958),(505,3811435706829984263705),(506,66945695),(507,16796599290004),(509,2183160955518882316),(510,7516304312079519258),(511,22967089927238),(512,19664390602266),(513,4602484630973619743),(514,22967089925134),(515,11759150042745870),(526,1608632053048063639718980),(527,23376050819604),(528,11970670340647444),(532,34290919577),(533,16797136956100),(534,38277495321),(535,50690201),(536,8813030684322482),(537,19737279241742),(538,1064788298824954388),(540,1356446416869584292819982),(541,2994939356789273),(542,31724750988),(544,7642263195390348310),(553,30914203273),(554,31182899361),(555,14502569792780826),(559,11970670339856969),(560,4263158916333085),(572,1206503970153390421077557),(574,5048295564588626452),(580,17555458446986),(581,295536007888346133676176406),(584,17281662946454),(600,2649237349940305608214),(603,47270115401),(604,25028546304044),(616,3429151663544106034),(621,917802228615937218122884),(622,17137095488136),(640,16317309628629),(651,203559),(653,8142874722520726),(658,2165426927223706116),(660,4602449396973798562),(661,1173027688467325008409),(662,24755145314344),(663,213845),(666,4494115958587740834),(678,8354875116201114),(681,22967089927241),(684,17133872688276),(705,65392344),(706,32931145907),(708,617451154914107230924860981),(709,62740106),(713,105382357036996308912021453338),(723,17075377105061),(724,33350330548),(727,11703801371177),(728,16380511993916),(731,50675773),(739,6697630563909266),(742,8140671262207122),(743,16378096074801),(752,4602449325162325154),(753,65399016),(764,13449173917031486),(769,34291182830),(770,34291182782),(771,34291178686),(772,34290130110),(773,17555458441375),(780,7498148007314492438),(782,7732335187937758230),(786,2273100658525699920039),(787,219983),(788,221977),(789,34291182829),(791,203529),(794,201485),(801,101029),(804,215833),(807,213789),(809,161565),(811,600638190019275404302),(815,600638189952170999322),(819,203557),(823,208749),(824,32930355365),(831,191269),(832,31871060013),(837,2181857343817667615),(838,211767),(840,215863),(844,17471012902940),(845,204601),(848,211771),(849,4475982331013661),(852,222011),(853,32123213455),(855,208745),(857,1750391802150547504),(860,222017),(863,1587452352362983956),(864,203589),(867,10033602097852948),(868,1749582217047980564),(869,4494257453208291508),(870,215881),(871,33480855193),(873,12515146230301),(874,17557085586079),(875,211791),(876,217935),(877,181021),(878,1749582213826227220),(881,12004201134830612),(882,2292129223620727358),(883,9857680237408788),(885,7444104811786046486),(886,33476144821),(887,7572182309449),(888,7444245549811274778),(891,215929),(892,201581),(893,1755833661215256374837),(898,11056284949043741),(899,220001),(900,16448427742887),(905,24472539303),(908,203625),(911,16792828323893),(912,6678152756761),(914,34273581227),(918,4087236378506265),(920,1659510221278818836),(921,17209454072986),(922,47645),(923,2994940296313369),(924,8530935482505890),(925,2092772301066222106),(927,8989152118129817),(928,3843903804775148682),(930,603204246493442935081223322),(931,6838365632402564),(932,3419216096809497),(933,211839),(937,22457692297),(939,23380213643801),(940,13285581986956),(945,11704364767277),(947,14592593963652),(950,25682863783),(953,34156412993),(954,14594319092288),(957,44385928),(965,8315216172442157),(967,8315212929196589),(968,2180107440857894114828),(982,4087236379032089),(983,12928001534505),(1000,17488084303969),(1003,3537448471198988337),(1019,6909079045310524),(1023,8670640303853206),(1035,17549418643098),(1043,9857678894709273),(1045,4602484647784457383),(1065,39891541),(1088,34135376424),(1097,2995146723179033),(1115,15691170269833),(1125,31317904009),(1129,66711580),(1130,9998210889430041),(1133,4530145099213014178),(1136,2995145789423133),(1141,24471752335),(1145,19662107328025),(1188,31320527015),(1195,60904099),(1198,34288004767),(1200,33476931241),(1202,16796192172697),(1205,5588619562386745881),(1207,19670831480345),(1209,12529670623366),(1211,50691231),(1212,50690207),(1251,16034767653517),(1259,34116501023),(1302,45176461),(1304,33319350383),(1308,23130362021),(1310,15967257449096),(1312,31049471626),(1317,4295746193206367394),(1319,16930540702879),(1321,3211776070442574873),(1324,1071499418283345197590),(1330,9998691797842452),(1333,8986886527348377),(1334,17140997254809),(1337,4087236386372121),(1341,17552508808857),(1342,16249252829860),(1343,33464601736),(1344,17139789556377),(1345,34290913433),(1346,25951558304),(1350,4258307123239483448),(1354,65111744),(1356,6673721997849),(1357,22962928652814),(1360,7613177734971033),(1362,13237654558633497),(1364,4475607460997318804),(1365,8989225404431522),(1367,32928516757),(1370,13041436692),(1372,1071661547869930533913),(1376,44911245),(1378,14661583975062),(1382,9999035523676692),(1384,19257708261896),(1386,24469110335),(1391,8316453934626861),(1395,15594727956),(1399,25953921709),(1400,3665026206698516),(1404,2202018058281445919),(1409,14868013203609),(1411,7516303142908893722),(1413,4258094769580038669),(1417,33065617046),(1423,33347719848),(1425,17556937981593),(1427,30914203275),(1430,12461489343624),(1432,4258024414541537325),(1435,8989294794986146),(1437,4261783715721736),(1439,1750639056439754266),(1442,5660818100475157018),(1444,25280464532),(1446,34276210871),(1449,38401752601),(1452,21489539625),(1454,16860475116164),(1455,16310720350869),(1457,62216363),(1463,34288008375),(1467,34291155639),(1469,2004972976303206110340),(1470,29175148210),(1471,3393051811661551748),(1473,6626901549670421),(1475,7825802244214951),(1476,32527967893),(1485,32927468181),(1488,3284962043658266665),(1491,12529670626952),(1493,10351222039006729),(1498,16860475116173),(1500,5047132831447527958),(1502,15760022902922),(1504,2309849960151266129968),(1506,4475924120346118292),(1513,12674015933009960),(1515,8949350357302815),(1518,5174431337616544794),(1520,34291178679),(1526,3392981441835988488),(1527,600638190020214928398),(1528,32939009701),(1581,4402139599398264877),(1584,4258096021049998381),(1590,28494080647),(1593,2182844293479414298),(1594,31854777999),(1618,57594899999),(1624,31316856463),(1639,34290916542),(1641,6363381844057823770),(1647,576701642920025920130074),(1652,31181586473),(1656,9858297369999897),(1657,33484298981),(1662,50687647),(1663,8989155071185063),(1666,6626363338416167),(1667,6626366581143600),(1670,600638190021158911517),(1671,8989158027117721),(1676,4602448570858699938),(1677,34276208281),(1679,47270115351),(1687,15973836477092),(1711,74760789),(1717,3068225480511735821),(1719,8989158037357730),(1726,65398935),(1727,1206503970153385453972009),(1731,3429361794524671529),(1744,12942121703469),(1785,55609914),(1792,10280714513697284),(1794,31320001161),(1795,19662508932634),(1796,5588725115503012374),(1797,19662508932637),(1798,25543124622),(1799,196383),(1800,17133874524822),(1801,12392086143545),(1802,5173233621013901846),(1803,33735927442),(1804,16860746438821),(1805,181077),(1808,2180902050222632630281),(1809,171805),(1810,4476100595728869524),(1811,62215823),(1812,211743),(1813,4474334490777649165),(1814,32123213453),(1816,1533938094002418198),(1819,32930621074),(1821,33481140917),(1822,8600684415003285),(1823,30914203279),(1826,33484820693),(1830,6677614837277),(1831,8987709012274850),(1832,47270083097),(1833,24474904213),(1838,25682597543),(1839,61429383),(1840,14869355377302),(1842,22967089928777),(1843,64317077),(1844,11547632702624324),(1846,17143962644659),(1847,17131724417160),(1849,17142337858227),(1850,4511425704497862283),(1851,9997661137811994),(1852,6415191363628680),(1853,23124581002),(1854,24754742676520),(1855,34291150495),(1856,55609884),(1857,2092913033848825864),(1858,33484826837),(1859,33484810933),(1860,34290903733),(1861,147229),(1863,1659615777616837140),(1864,17549015999641),(1865,1533514919464677910),(1867,219935),(1868,34291154103),(1869,17135753573012),(1870,8989158574228642),(1871,17137095488148),(1872,2092772301059929108),(1873,24467488279),(1874,1965824610517666308),(1875,4440069732687752338),(1876,21998972464681),(1878,11300513693053964),(1879,19597013317151),(1880,1533796807164049945),(1881,1533514919471495705),(1882,21516594315),(1886,17132664728724),(1887,4602202693385159842),(1888,8988677133927586),(1889,2995146326817305),(1891,22962928651278),(1892,4494221511301360290),(1893,34273584287),(1895,1587452352362197524),(1896,146201),(1897,9893138809500692),(1898,9998692604721684),(1899,33481125529),(1900,10002063483222554),(1901,729819512376408686106),(1902,16797136956052),(1903,8386807884437007),(1904,47270115416),(1905,34289608370),(1906,8989294401258658),(1907,1749582148462719508),(1908,17556937457305),(1909,37740624409),(1911,8597928104982581),(1913,33484288183),(1914,5660817893913029149),(1915,9857472864203286),(1916,21319292572191),(1917,6626916073238581),(1918,5590769657777778198),(1919,8989020060222626),(1921,213819),(1922,2289908344344033817),(1923,3416945937627673),(1924,295535712162958065967576086),(1925,5174429134292276250),(1927,14661852410516),(1928,4087235842161177),(1929,9998691797842457),(1930,572219120138842524627478),(1932,32943220404),(1933,7613180285632153),(1934,21491904553),(1936,34291184318),(1937,14500436403843120),(1939,1893767016479738372),(1940,10913279717174822),(1941,19532855917076),(1942,164663),(1943,1803695023932328452),(1945,11979542804607061),(1946,3416945931860505),(1948,4155611589918234),(1949,9998210895723034),(1950,34290919640),(1951,10317281478887464),(1952,33484826777),(1954,11056628142729757),(1955,47270115353),(1957,10032021148561456),(1958,19662099985433),(1959,14661857919129),(1960,6626352332300333),(1962,8989155074337442),(1963,14868009003144),(1964,34290913496),(1965,16930540709023),(1967,161567),(1968,4602449396168492194),(1969,25953398431),(1970,3419213680359961),(1971,19657938711054),(1972,5588619561984085017),(1974,8989152120498850),(1975,17135753573000),(1977,22967089928735),(1978,8989227819822238),(1979,17212682104501),(1980,10033600883601940),(1981,8389854532038313),(1982,65398953),(1983,8328090238493),(1985,4263986234931737),(1986,38401764895),(1987,28397673397774),(1988,38277527640),(1989,1587452355316300313),(1990,16930540701334),(1991,14864923570824),(1992,33193800328),(1993,8314513383508493),(1994,21320097878553),(1995,34291184366),(1996,22724817556),(1998,32125832847),(2000,33484788377),(2002,1792456376974994641030),(2004,7444245754626742810),(2006,3843903804776723094),(2007,64334021),(2009,2356472129819114222606),(2010,4439649723682991238),(2011,19662099986966),(2012,62229124),(2016,10033596720490504),(2017,38401752590),(2018,4602343361617167522),(2020,4602447191905496738),(2022,2356453067808730606242),(2023,92324437),(2024,50690111),(2029,4602484650471949474),(2030,159513),(2032,1984368426289476630),(2033,9997661003594266),(2034,17483251630676),(2038,8989158845023394),(2040,4602273061315110050),(2042,16860476164740),(2043,38400704029),(2045,8316453904472613),(2046,5766898775895075376),(2047,8322989976095),(2048,4511848055746147466),(2049,19662099986969),(2052,34288009911),(2053,17555461010486),(2054,1749476388784845334),(2056,970295055908100901892),(2057,12527359780376),(2058,4261370867760654),(2059,5590347445312712214),(2060,1755508912484799240746),(2061,47270113357),(2062,4602061611485199522),(2063,4476809654866487),(2065,2898338761752726228506),(2066,9859946764315668),(2067,49901219),(2068,17488072983064),(2069,5992621179949604),(2071,62740651),(2073,4087445900257821),(2074,65399013),(2075,6626360531646506),(2076,6624298947344396),(2077,61180553),(2078,16249252828836),(2079,61429391),(2080,3419215830203930),(2082,9293627405898246),(2083,4472477100292633),(2085,31198382761),(2086,10280714513697293),(2088,8775843361131652),(2089,17488064594497),(2090,33484820633),(2092,13218582129177),(2094,32122162831),(2095,34141684296),(2096,17144231348952),(2098,62740111),(2099,34154043047),(2100,10104592410645006),(2102,108053077),(2104,32136582823),(2105,33468270233),(2107,16930540708999),(2108,4530250859294327970),(2109,14869359055513),(2111,34290881177),(2113,11407241090701833),(2114,1659510224232135193),(2115,65886379),(2117,4831698644652268036),(2119,6274233598241321),(2121,3418733585133087),(2122,9293627406424585),(2123,25952075935),(2124,25952075417),(2126,17478938051124),(2127,28367202948),(2128,4113944548963074201),(2129,45176463),(2130,16035841395332),(2132,4263982873197076),(2134,50691225),(2139,20081801185813),(2142,4296553891904025),(2143,2301059709731463063719),(2144,4493056915609301650),(2145,17136699139222),(2148,2093335735417737736),(2149,26267916738107),(2150,14866129955988),(2152,8774264564563609),(2153,28389473532438),(2154,13449173917015614),(2155,11056636599491101),(2156,11263474170616349),(2158,22967089926670),(2160,34273575071),(2164,62229129)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s25190,get4 s25190 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s25190 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4b801242880be40890ce250811e420817238090ce1c4999e43582372339dc105cd09202f90221c4999e435856a43290ce250825a1a18be22478c9e09c819e7128892304411f00490a2028a01102fd0922f6a01242080871b9808677a40a32b6817202f9092433825a028902242f81561bb88660a140a305c80be4338bfe2b680a270b9c1a05490aa0478dfe36ba1ba42f40a302f81722fd8bfe04b9eb6420a02602f817202890d6424812e2ff86020a640a302f81723b48ed62fd8966028821b24c891e2389d0a2f48a263a240a302f817204b80a2433821a80990822f885064248bfe07590ca06b86e2668421b424825a1a18ed23b58bf62ff8be22f99f9208090ca28c81ae26f88ba7508b1a81a40bf2ffa15a02840b74ea9206511936a1a195f1028c1722fd8bfe2b6812e0048be224c892a24789664e293e24288686096894202891e207c82a605480b64f988ce17893da239803e22d819e4f487b609c9c4620240b72fd892a25988ea02f88b5028c12e004938a1a1817242893e21aa8bfe2f8821a02d8be22ff938a1a1821a096891e4f988ce17893da028803d086d38a141934e13786e66f1417308681724ea421b05c8fda3f780124f8812e2ff8be2086823650d9f92141936a17f84de0a6c6e26ee42373f68fde09686862fd8bfe2f889322319e7622b8e5a3289c522c68c925a9904e481936a08282a62f1820246d8a7682e421b05c80124f8825a04b86862ff944623785e250d823608692050a4c7ba4fc423724c82b240b936a13786e2268421b3f68fde06881e621a96a64da8cb67e48c925118632812419309698e505cc01204b819254c8bfe2b689324e2939a05c815647482b20a741930548ada05cdca254c8dfe4e68dae86e939104bc12e004930224c817246c92fe2f982b240b829e4bea07e1b89a0668a848e1209a7e7ce99ed05cd13605c90724c8894239092fd05cc0124c082b604b876904fd07204ec1e623480ad04bd13600493021c491b21c392fa4bf93222509f0a7148dfe25b9305047c94225b40131cb86aa00491364c8811e04b8bfe4bf91b22508f6a3db8c264ca9a1e390907104bc0124bf872e1aa91364c8811e46c86c219f9a6a0ae8c264ca80b623aa0fe4be922a67f9b0d047cc264ca8b7e4bf867e3da8f6e2f89d3a04b8bfe1c592fa0479a560aa907207a9d267229319047cf6a3db811d04bd2fe1af8f6e3da825a19f8932247896669a999e0aa8ae641c817a0a99c1a225820a1408bc22c68e8a3969319047c60a6879071044ca36030410f75fa039042c6b65b740b72f88b9602d81fa24a896623a82020928a3603e88a502dc1fa5c485e5028d712748403f2399c49004c03e2ff801100fc0a200f872e1aa800e02d87526e6403f1b586be47440131cb86aa00380a202d87520048be22f98bfa00fa07e6ea9b2e12c9af23b69b8214985221479bae6659aa65578b4e0bf83ae365403f1c686aa2f88be66ea991a12e84c26cb9af20b589120f885ce0cd803e6e089be14782fe6a940b72f99b860449be22ff87426f440130288012003872e1aa80b63d791a102dc25604286c22f9810e13480b66f48bfe6f8811312384a66d2a07e64a40b73d28f4e2f8862202d903e23a9d3a7ac410f0428be2043861e18880b63d38f4a40f8b7e23a8bd27a0a0f2687410f1b08bda6f497de1d58bfe3589be235084ba19a410b3d7924d038daf2029c4c26ea40a31cb86aa2f88be624c80a60288b9608287160a9a07e05a802604180e25bf801e14385f282e96dd038cb962f88be6038410711b9b420a340e37c685ee17983365c489be038847a0a398c2106873a3c7410311c95be0a340e328189fe38f40b71879c264a940a30298012003872e1aa8be214180b62ff80e204080a24ea4103003801202980b62ff80e22f885061cb86aa25082aa0289eca42440a313780a26f240e303882aa42040e34da80db54c934502dcbe214180a61cb86aa03682aa0038df6420862202d40db4d185f6003872e1aa80b76f487426e140a7003872e1aa89320ba80a64d185f669540a72f889320ba8506004800e1cb86aa2f980a669184de02d82960a68bfe69da07e680848e68940b707881f2420862280640a72f889320ba8506003872e1aa9a461379369022c4c212c992281f9b45004c00e1cb86aa2f8914e004850645086ba1379bc62ff9bca02290e669180a31ae84de6f1829264884a612e9ffa197809f3508d61022d14e13786ba0038bda0978666021d94a35340131cb86aa01e918e021914e439825e1af800e1cb8bda00481520a18cb27818666136808a2ff9a6a74882b9022cbda45386be439825e0038012054828632c9e0619a8f063c2872e68790160ae862269d848e5f74013439800e45386be3c18f0a1cb80122ff9a1e40582ba18896a663b9a7671484a6791401345386be24c801245d4087453800e1af87161cb86aa2f9893208282a681f9b560f4828e0ba8f063c28be25b79d822b4818611e407b3099185) (ReplayFast.packedGroup 6 0x3088c263fa451f0ad9f31131d1d6131818d145c186673414f005802a053450f02a8a1e808450b223889228f44f36d984a664244ef60d97ce087989913ac05e29244e76e798a61049b3510ec49a6ba442f061876d105c28e56f843a10583fa10b9a9d105dab21059a9110ed5be7fd843a5984403100828d110c4e6110989a10b98bd110c44210a9b91139db8662e84326f744b712d86861a0911d12dd2be1a5914912ac1160f944a30798eae36f875e7148535127c94622f448700880420749691111c4464eb86f24824073121849e128943a4e7940247e941a2b780722578bde096894e05587e221c44a32058eae2528dbe714a00647d91ee472920a25687e20968bde378449f452917a45c90e2462825e4b78bde32c9162256960d121d0c242e90b2423901240790d2205894a25681561f8825a2f797ba1f7446762d846663583fe6da446710a83fa624441b119841a66444675c1841b10685461489b81106d996146998d100c41a10084660ff8f21119c4026d8842a622440310b84321009879118c4966ba445f0688869115c02201081d9111d3ae472437f813802608143330cc837d10fc3126844423516837310f83726758422612443f6709f26611421b3c5821910dc3de85182970498295107c0824659fea2f1440f1bd8e6d086c21a103843e6b5440f614840e61b437f0df9aa90fdcc9e76c43e323a8b1a77943d773b8db680d437f6ec840e6cc437b07ea1850d8c25e7859f090ccc3326b883f66dc4333100a0310c0c78a55a42eb1778a320ba42f3305a0ba0a8411f0cc811e0bc9cce0c0411f04783330d8837a6918332150854a6719736694437b1478526146852269e99ce5cd99590d8da566909df614b8532655973669943336909a4615199510cbd7367028bc50c0c30269599ce15399590c0c302672855a6554303150854665142f377782f2157854a67242f3699854267642ef46887064aa42eb0d1834a2e5a0ed047c2ea1589c6e007811d0bac0965c4899e0c7410b0429d310b2c2ca48a41ff07f820a0a88b8e2e69c7d0b9cb7e0018c090b8c2b603b823d0b7cbc66be859e1688a6e73786a645b42cb442924e468929e490868678381ee02186e640f8bde36e92aa06b929a3d38f4a0b1d5067b088510a7c2b603ea1420ee89fa0f1429b1418b0a2c39e81094c0160c092e508ac1ee02b421b3c59ab26cf840a62b42033ff85e904bdd5a1d5411f15f96b9044c9d20e59c01043c8e222d410b2f88b96080a01228c834a00b820e75340b72f88be6043408b326886e869401317e84de004403f1b98e6d004c6e20ca99bd001c006004915a00fa012457918645a8ada377917500fc08a001803e405914e04b8be2141914217f84de02d810a6678b7e3c18f0a259821902dc12e0018be2141914e45084de4639ffe439808a00480b6456410b07594a645f40b70ac86e269240a37ff90e5022c0062f6812e453803e40586b62ff8be2004915a1c385064508712439825e13785fe7a68cb232d9e06348866e16f84b26ef403f0018f063c2914e004915a04b8be22f9893216e90e600f870e14191427ff918e54188ea29a9afe442403f0048006456876a00180120ad9159001c932001803e16e812e004938a1a186aa001803e07c80a22f88be62f6892a25992ba141934e1379bca02d86b62fe82520228d4a6c08d2204485be23a86024f940b704b80124e280a200f92ba4d384de2f885061a186aa66793e61809bb500fc03e004812e02880064f88be22f98bda804850602d936a4ea8fde3f6950623a8a6a23c403f00180a204b80122f8810a478803e1c385064748bda1ad870e46f9dea3528d221378f323cb9a1e483860216f9bbe1269b7d00fc12e04291d23cc8f2e00180a22f9891e667920e00f91be15a91fe239a03a2808afe27d89f2215403f667920e23391d209686862f8891e2e581fa179971200f85e247f410b00180a204b810a804811e667894208a8c9a3279c523809dc221b88ce7db93b21b9937108ad99e2f88bda247822a1a193461be891e2f68be2667822a1a1934607b93b223380ad047cbe22f6891e1ad870e047829a0a78f823e19a1d0a7cbda0218f963e49a1d0a6c22a1a193b27bf934508ac2565669e76067803e50f93a257c9361047c9423268c9e7148e0268f9f6d042c25600180a204b80122f8891e4e28fa63ea868668793e623385e24f6803e02fc19e8544007028812e00480be001811e250822a4e291e21a19e0e842810a4d3422b047800602f80a204b829a80482290a6c29a250829e1a186ee842429f66781a24ec9dd623e429b234894206886b61c3822a35f8e6217f8da508ad1d205cde0e46f411f001812e02f81a2028811e4ea920621aa0124da411f00493e1001c0be028812e004811e1aa938a1a192ba4e28be2141934e82c8005047c0be004812e028811e1c493aa6679446068a0124da822a3238c9e39a9e25047c9420478c9e789938a7288e0632499e2805411f3809ca102fc0a2)) (q (ReplayFast.packedGroup 6 0x3bc82e1cb8fde0aa81f603b487321c8c220f88fde3f6a1a121cc3e223a80223fc8ff678d486b5058c2250248674db832a4a8485719f9e9653243e300883e2308874643393aa06988c60969d422c693f27589efa4a743e31cb93b6436944e096867e3968b1a82f9efa75892a9093d3763089369080cc22433408b0f8808907dc96a0aa8201031c0c617a40eb07d80ea09348437998595031c8b628d80c5193d1a218191bd03bc1f223a9f1e75e80ee115871e081420307c88ea2e1864e74da18220a819a0804823371883d204d02218d91a117dcd9e22945e3137825a17d868e2c942f31f8967d012c1fa2e596261c585a20aa82f20098049008c022178920e008944622e93b209693f62039429178c5e220482aa870481719f93b1204c81200888164dc920e09581ee1b381dd205c022204937200893b219f825a22e85e220582aa503942a80d8dfe3808e167d48c9e35c9e56754819e7cc92a5204c02251148072658a72697474303383260ee473f1ee95e11b2c6be1b29341178c022435874200885e21ad912648345e31cb82ba1cf85e11f0c6d639b474300890d600887c21c587411f0c7c21f1c20a73fa1c224c817a0a947c300887431d087a718293711d0c0224dc9d664ec473f1d4873e68a45e3688874269645c30f9801a0c645a32e5871652744736469dbe6cb40e3038991909ec0f24b9402309e80210a5cb16832829509ec27a0ccc0067cb8b7e2bda0a90b8c2e2695427b1cb802639f854e17085a20098e7e3e081ee1cb8b7e82a85c2168827a7ba802639f82d60b3894a0cc8c121ad9f6e7148dfe7e78fd90ccc2562ff8aee1b583327db828e32c83f611d441711c8415170c96683994da39f45a314980263cb8e7d149c8ea2c1964639f80321ef81f22dfa0aa23a89222bd9f2d0b8c7526894023008852620b81d60b986b61cb827a0ae91260b880062df90a616881ae17845a341b8806419452700882e614987161cb82ba408882e07581a665587526534527008852514ace0232794c9149c77614987761cb86aa14a907217d908114ac82e07599aa06b9071149c1a642980067cb8ada25285262c688427508dbe374890e0968dae3148dce4ce8aa64cd45272f19efa1cb802620b81d61aa87c6168852a1498f39008c82e1e9802200988362c68b3e2cc87c2204867e170924e18d9e21204c82e008802620d8b1a42982563d690ce42a90be203c15683488011f0cb7e29e8bd24ab888e7609ef61eb40230088b1a2038f5a009872e09e871a3b49ed90b6c2da41f402309e8b7e1cb882e7ba80262f880227f647a720b87c2204802620d8b1a1e9882120dc02220ccbc62988a6e74e9dca7bb48234088e5a09691d1204c72e1c68f2e0099ed91f0c7de1f0880f19f85c24d1860a07a939671893911f7cb7e08287167c686670098559168d0a61688666424903e1af84d235947c342980261f78b1a2cf8b3220385a21999092420903e13486be1f0480f4298026252881629e92ae7609f2e2f685a2202909209690be77099a642d480b06995cd1f7c82e2f19efa00887c729b90a668c86b61688666420903e13487c31818d65199c66649093467589351199c1a61828dce07a8c927498d6a754924d168c66643342db1819039008c2da00880420b381d2168408b09580891ece07a040408b79d808a39d47af7729f2d1e9c67e474479f0019cfd1e5c60617d92211ddc72e1a385451d8c25625282727579d411d1c67e4ea46674ea9d864da45c319f9091169c68e46c457f1a393210b8c68e41c41bb1889f1503dc07e1579435032c67e4e8404b0aa96062239f3203e81fa75a80f606e82065bd804a173815e03242df1a4828d01fd17e0b782e21999d3e26e807e23a82ae16981da010804655042e350d86660b785c215f41c307082e1170c0263f480b10b7d3a219982b61d185c247f943615f86024d880860b793191d1c66668d91fe50d936272688ca4fb473b0ad95091ccc68629546db1a99ec51a6c6b604e466f2dc9e71199d17e4e890ca50d866619b94067288e02327865e0a382b25424677216865d199d436199866f54c9319199d40647f9ca204e8e021ad8c9e577865e0a3466300196ed197c25a7f1465b3268d4286b43630f4836102dc0b655546578439f2d027c09e5a2464f25aa0e6536a1a1169cfd23f5a1a1102c8ea83994f616942df7c28cb27818c9e1b9825a250876e54286720a383625668276199840a0ff819e13699c2147858a0b7443f0a384360f4843d180ddae29e88ea2c1876117cc71602d9cfd178c6aa65645d32508e41170cbde51045bb1b88e0916dc0067cb45a71c388ea7e682e5167c90a20345831348cbd15fd442306943d158c1e61b59f6d157d43e30993d9156deda0b945572369d9d154c5d61768ffd153cf923c1867e3e9454714f9301150c08e852452b0b682ce14a453f44d867e4bf4537440926914ccc224cb452f7f293d5149c60618d905912bc52664584ae6bb4527120848a63f4523) (ReplayFast.packedGroup 6 0xc8022091808a0aa8816239811e1aa9ca6691932a1379371022c246239855e11d85820098032205808a1cb80221c6894209193723f89c0e74780b6714819e3589d524a980fa071a19a0c19cf1071c72e1aa8b124ca402300c80220bc824607e81ca0aa81c609280262e587167c68205092c24607282aa07e9d6a00c872e3e885223a041cb00c920e09188e607e85e20729e9e0628249178c032091881e239858253587b62e5808a001942a0559f65160c032829455f00c93b114ec02200c82f111dc03248342f31cb855d091c24600c80ed027c25a027a1b1091c032435824600c82f2250920e39093b10bcc2f20d3c7161f142f300c82461b2834e00c90d60bc8032728940e4fd853a50a434f00c88150bcc7a643542db2b48475091c032511411f07c82aa09140c32df834e2d08b2e2df80067ed40431b39a1900cc0c21b480420bc811e00c8c221b7825615f82da4c8929e134861e14cd7de055942100cc25600c85324ff88ca203943114cc0321d882564c986d60b692a218784d25f78156509411f0bc80c21b480420478032160853217888b22ac819e188863514cc2561d88532181944d160c0c21b482f2010811e1609f42178cc2209585e24a7866e4da45830bc825601080c21b480321d8868e14cc6c614c824e1b385824aa46c75eb936e4c985824a8468f03086d20109f4204743f70fd8cb1193c18a0d946370938e6a74746231a3853215f460722c89422ac819e747824d169cab62469c7a76e434f2388b3a83042f303086d200c920630880c2484411f00c811e0bc8c220bc876243688d214c81a21889ef256642f351390ce1b7857e4c88e6a842411f00c811d0b6c8e24b0411f1f59205010c6d237686d201080cb2d0834d010c6d2030803201080ca308824e4369c162349c5237fa03650540cb00c87d5010c0c21cb82ba1b48b421cd8032238881e48182565eb87260939efa5c3804267b88662dc9e724a7404320882d900cc8e20099d1200c8042839800a7b09dad010c7761cb86aa4b082e61ad82ba03289420bc8256047922a41c80424c442f340891b246891d220486c5032c72e1aa87760ae92c21ad9206095811e41b92224c3804318d9db500cdd1200c804209580ca25085a61a393120bc9309169c0ca095a0fe0b986b616986064d79242055861e32b460725082561ad8cbe134928e0bc9285169d3124be922a055860632b40cb095a0fe0b986b615f85e2032923e76d9359032e0fe16d8ada7058cba7148db23589d524a292827329271010c03283f9d120b986b616d8026169804225091be19380ca468404323891ba4678f261789d520ca8d6234685be1368a522f0403374485b62b980262df8966238881e79e8b2e2ce9d8200c80420849f691f5cc22484434f6be834d1b4c0c2008943625086d250144770c384751b4d1fe1b4941d1dfdd927be46d309582f11b1c4d2210434f2d081ca5409cde81d8bc5032c32a7548d6235b8d1a3839e5277040c303080221b1834e2fb896a1df820207c82aa75a86d2032824d1b4c2aa1dd872e1aa8bee16a86d21c79a691dfc34e20b82011b1c02203086c630887451b1cc220d388e21df87d64ea93221b181a218892c24a784d239a88551f5cbee09393aa4c8860a782477f0d38dda1df47971e187d51dfc34e2d08bee0939efa4a79f2a7969d510d3cbee1cb82977f29435030c0c2008872e0a588be513834e3fc94164ed8796436877e54c85311dfd0da3768b420939efa1df92a91e5c1f20aa9f591dfc8d27548d6e383a0350a5dfca50e40cb83994da3a040c32df872e1f78026032881e2389d1200186aa1dd82e67cb8ae6030877e1e581f20aa99ea0a59a021209a25226d3560ca92851e5c8e279e8b3a1e5477f00988e279e8b3a1df45273ec8dde3f140cb008940603280067cb8ada50d941e37793ed032c0221f79362032852622690ca4e8860a1ae9ca24fb853a50748a33839ca1226c02250d4843068885520bc1f20aa81ca75e4823182863648f47970019f2e2389e7a2cb9d823da8f923b49e0e3e0477f0019f2e2389e7a2cb8fda76047631a3932d166ce0a329865d0f8c94a20842df2108599022c25609691cd008c02202280ef1cb8ee5022c8a203b83e20b7882e30886de15f876202293211d8c7964c842df0f888a20b7877e30881fa1d193aa0029dae2c68a424fc87620679cde03388ae502477f03b882e22842df0f880ee228877e0b7882e2268c22095936a4a78b721819e711dfc82e2528c224da9c167479c520678d621df9d524a7489b29e889922bc94a86448a300883e222f88ea25288a222b81fa0029dae4ed93fe2c68a421d8819e09280ce864941522fc67e4ed48af252824e7059d1e714819e358877e75492a9228c02203b9211227c0fa7ab477f1df8ab1226c0fa51e48732e08b7a39c47a37d7a06a1e8482f30892051e5d1c24da45e31e5923e18792f507dc7f26c440ef0f8802221c80ee30888ba4cb93b681986be1788b1a0029375))) (q (q (ReplayFast.packedGroup 6 0x49a444312c9b2d0cdcbe6772a03a0cd8719109d20e3069211014c0522bf41f72f48bc62388a0e1648b59074c88e2248a3e7e2405303d80524659c0a074818a54241d3014818a109419782f93b901bd86a07d9b19014c06e03d847627e847a0b380261008c861109ade45a885e405812a014875e1db82b213c8096852831a0f6851625481d200e882a06589362ab83ed145cdda1ca400327e964e0d2801600ba14a0c6826a0fb83da2ab893600094f1110c9fa29f963e28aa07e04b406f03d802611e82ce01b9ade0e7d15a050d186308919101bc0f627e8a7e28a915a0e78311014d8ba11098166f89bde5469bd601481422768c76337806d13cc4f208784d913cd9b660e87f266c447b03d83ae11e81c71db817a04bc12e0719b1d11ec0f60eb847a6f8849a6c144db5f498261fc981d134c84622d447b1d49159100c47a10044cf2f19f2e2df8be2365447703d958205b8291109c2e245643cf4f893e64f693c24f487f64f3439f0e797fa0e8c36a605439f0db83870e69b050c4c3124a943830e098220e69bd90e0c3a20e798150c4cc264a742fb601848a5f542f364a848a6d2429313c848e122993d05fdb5e122993503dc0f60a4817e21e40f70a49aa603d980e0e39b850a4c87a06080f60a497ee0e69ac10a4c0f60e18382605417f05f9a2503dc0f621e818606097e504bc49a04b427b060824712997d503dcafe03d8879085c16e12681c7125993d056c15a6a240f714580f606e828e109818669c41bb0619a25056daf21099b1904bc4a664040f7024816e015c0566a99ada12998f5015c3f2015818663b80f668940570169bf26f59b9e277805503dc9ea01684a679787526f840ef2aba07d027dcea0fb404b0c49a71010c3f21ac403300582fa09e402300c828e1a48022309804218f93aa133825a01286be23d812e04d9409012c6be027403311d804a010802218f821600c872e4ea867e06e80ee2e5952a0568fda1af82ba48187c2158967603d9c520338d621d584d24a782f65969a5a0f285ce59b8a72218846e5f0415b2e587160829cfe8709f1a24c802602d82a605a830e056977906ec0424ea82460128022237944e0019cfe4c886be06e9205012c02230993f20088c264da85e2010863e14f867e09686ba15f932200c872e1578756754929e01394220a4954a0bd82f276180f607a8b6a3f6952a23787ba167890678484da01288ee071404b206890606783ce58d89e6012a16d0f3ddc6299966e29c9fe239c89be30188921fb85a61e183ce1f3866a3548da1167c95a30c888230e9e0636c8d261728482126849616786690a4c95a07a8b6a2378e7a3468d42172848219a89060a48dd5157c5e20bc872e00c80420088c2614f936a15f932276180f61ae81ea2da8fda54a804e237863e3588d6a3468d9a32485c617295a237384da0c9832a033819e771929e157966e29c846e4fc8c0622487ee1e19cd250845e30bc8042008863e2e99b960088c2614f936a15f932201086ba096867e18f84d24a794224fc895a07a8b6a23787ba17895a23228d1a3508dd6172890681145e31ee895a29080ce15783261728d1e3499e063138c3a241890219a848e1ff42f30088c2614f936a01086ba07a8b6a096867e237863e2c685e22ee8e7a3a18d1a3508d721728756120866a23f89060bc93f21ee9421178c0321cb804e0088c263f6853e4da857e4c8804276180f62cd8b4611b952a2908afe39c8b923018bda5028e6a07a8b6a09688de18f94224fc895a1f887ba29189164a795e60bd88a915fc6ba01081ea00888de78a455f0bd83c114fc02230993a90f8c2fe201404b33f8b29010c4761d183e214f80ee01081fa2e5962601284ce134828e4a780fa157447f1e592c9012c53e07e8b9658980221cb804a09586d64ea847e4a780fa15786ae0a38e4a7a8455f3f782f614cc3ca59b8af65f0447f18e8531010c3e214f8022010804a1b5936a13384d22da860e07b9c160a3929e32d82f603e8d2280b83b9010c04a01093690f8c3e2012855e095853e4c8847e13494364a788e6227819e39a82723269c522009421157c256008932218986d614c43e314f804a008855e1b5936a2da81ee705804232d84d2348929e172832612694220f880fa0f143e332d8dee0f893f22ea89610f8ca422ee88d64fc404b48180223078049039e072632404b11d80e60f880ee012853d0f8c0e61e7944d039c53e0aa857e00887464da93aa183825a17880e67cc943606793f20f89409178de3a4a7457f0aa8022157857e1cb86aa69545830ca85bd157c62618392f503bc03203b453f0088c264334043008860e010453b2b4830e53e400f003853d148c5727294113016811111fc8c20084477309802100ccba200c446f2b98ae200989bd0efc9aa85f41ab23181a90c1c2aa55042f323787e5092df3a0ef42473078021081c19e53241cb2e29ee9071cd8e76a408b11f846e2b383ed008c032511853a00c93b2091808a0aa81f2562872e) (ReplayFast.packedGroup 6 0x6c69af261a843221e8052008835604940a710b804a6c68052008805a029815a21e986a0ed9b166c18bb604b93c9056c182029c04a6c69af201480220168356029887a61a8432049c4d633d8df2049812f1fc8c866c440a701683ba05b804a6bc990212295826ba404b012863e01680a60f141272b189762b240a7012876e05e8af604b80a664641131209b6503ddb2e12c9ba901ac8ca02b405f24d81262c5404b014805a0d5804a100887a03d8ba229e8afe321805e06281761679a25017c022071805e01a817a35583f21358cfa38c8d82317811218e9c420569bee28789c6293415b8419a6d044d8226078a1e2738a4d03dc04a21e8052008805a04483b60628176321859e03d411301681120f1406b01780220568592135806a33e8cf63178c6a12f863a1f29bfa8459935056c4321259939017d8ca63397d201798c5044caf6044817a2d84113012887a3218af604b80520089ba662786066e740f76e99b866e8989e1589b9d012c04a044844a05b80f5044c05a0f08af6044404b05695820a3804a03d415b0409c5a044c21606e405b016863e12440f71189a0d038c12e03840ab02096b9016c15a03d836a014802209f8ba204481f602a861e6c697fa6c5805a05a8c8661a9b121f287f249b41f705785e102ac36a03d815a09f8ba204484922178052008903e120849613f8c8614380aa1878aaa05a8aea26589aa2858b8217081f60fc84d633e8a2e0b085aa13c8899143d80683297d513fc87a05b818663b41136bc980e6e881c62878c8621e81026a99c5a0fc811112fc4965f544930da80520e1c02249a437705e9a0109fc0f6056836a11d869e1788c8609f9b125fe9b161f2927909fc0520718496124827e1d9817a64b427f1c3871246892a64a7924207b827d071dba66039ba26e7805f27187ca017850d056cafe03dcaf603d405b6bc9b1a056805a6a240f703d9af2071836a13f805200883a20da847503dcaf60dd836a13f805219380266b78536217903e39a81c60149ba66039baa12f9b861db838608782b26278e6203d9199193c3760da84fe21e80260619ade1db85350e8cf3e6b785350ddc3762bd836a07184750ddc3766e9836a0e1989e03d92850e1c16e5609a09085c21621e43770da887a10b8475016c05a752436b0da837606299e90ddc36a6bc83865fe436b0dd83a20da818a695463f062876d0e8c18a68943770dd836e0e8437760383766e1463b02aa08918dca0e2f146071fc93cd14bca3214b43976ff84ba64d43936f68112605438f0e39ad25fb83a66b0438f0e5838e0e498210e5dbda0e598150d0c3460d08996005831903bc0ee7cb45a70d0834600a9481140e10e3034113274839679f8111134d80660a84ba5f5410f207810d11ec1b225996de30488925c3441b1e28295075c502442406f2b98ae2009876e1df9efa00180c2061809e1004053181806e6e980526278c8611e9169014c42e0e785a618181d6134815e01441d7181806e0e784d20148ae62b884fe009a0fe1df86221f7a0fe6e19efa03097e2075841a44a9002182912d188c2ba689457f82f93f1140c32a45043c321e81820f042f305f8bb60bc44ff0b382d60404147061950901bc5021348052181806e169815d01bc60605185020148c8601b842e100406f442816a833916a546836a01b414714084d2014839e1888146057c2ce0098ae62b889662f19eb215f9d920308886100800602741470b380262b98b7e2b8896629b9d3a02d9dca2098146189809d051c2ce0098ae629b9dca74e8ae2100857e150938e7f89eee13f86a21c681460578461027c95202746272cb9d09188c39e0148ae21ec4503134802629e8052140876e7be92ae061818a178840253f8a0e2aa8a328339c9e72f8351187c40205b8461140c4d20e780522b980262b88a7a1ec82ce1df800632189667be80c22839e32254809e100818605b81820b882fa3fb817e1f29151027c12a02744d313485c601491a6442876e5a686a22bd864d134c5c61818052187840246982130098ae62598aaa0b387ea1d7876e5a68c022ff82b60fb812a817802a00e81260bd82fe08487be140846e7f888262d484d224d461f10b85c5183c2ce15782fe14f45e31788101181c10201485e32aa87b1171d15a01ec07a46345a72bd8051167d9ea12598ed13cc4f2546452f2aa964e0fb4197065878a14b459364c84966c4457f0b39d925da416b1129c59012c16a01243e700a83e5158cbb6715455f3928e1114fc0262b98ae2259846e77f9dca2099055118c462642848264044631228461145c3820bc817e1d48bb6499447b1fc9b9d0c4ce8e17a40f71fc8c866e7405303d80526e98c866e7847a03d83122bf82ce0099ade10b839d110c86a4f343130c4805203d8c866e784426e99b86145989e1fc90fa459861644e969a34c9161145c42e0c4c4420149b86456831218e918d110c05203d8afe3219b9e0eb9af26ea9ba6110847b62787f245a4443560844111dc312)) (q (ReplayFast.packedGroup 6 0x893d1038d1e200890e5034c33607440bb09581e601d40a72f78669027c8c6069822501dc8c646a81a67e0406f4768022437405f079825625281a67699ded014cb6a7b4404b0969389000c05205d805e014806e82e80ba0278452000838e11d853603b8075000c05e014806e82e80ba1149c7e26b8996475809e0b4800203d80a617c804a11d9dae05e86220348375029c05e014806e02e845202780a5037c93e3a440d31239a7501bc06e0148002713807705b810501bc05e0008a0601b805202e809e013952a03780762b589a62a597c20d440770b48a062b382f677f8006315406f014806e0598002017805201b83aa713810501bc002017805229e83ca03d806e02780ba0b480de009817a82582e201d80d20388ad623889a64b0835103dc44e63a40e301b80d22b589a6038819611040d301b8a7a0bd84ce03d409f014817a1db40770409b9d016c9960444053000805a03783ea01440670e19109016c0de019805e000805a01d809e0418e4a169409f28183422b58a965f040770378066017805a11e81b200082d200989662be809e2b48ace77f8c0677280760418e260fb85520cf801a03484760e380fe239823a5e28005034c0de000805e0198afa2b3805a0b480262b49dfe01d81060fb801a7dc8c067728e260cf896611e81b215485d672e8a3a28583f20278ba2133810e82885960e3819e04580d21d483926b040d3498925a4958302497407700080de1138051016c00201780662be809e01d80d20418a9e0168ad5044c9a62b540d30008a060c68082029c04a14d40770278026019805e0b480020138536110887215f807682a804a2f48ea687488e210680a66e7409f0378066017809e0158051027c066000875e1db86b62be82b20ad818a012903e468869e442809e055813a4a240a76fb838a6b3408f0088141019c066060808d019c0660a380de0178002029808e0ea9b422a78ad601b804e3928805023c002037806602340a71db818a023cafa0f28a062b58a9e014406703780260d5805e0b480020fc8ad22b3808e0ea83b28748182062876e0b8806603d9dfe3019dca28593ce4f080661e380a633e84d668940a73338e3202980d28268a4e2ed9ac103dc04e11088727228195019d8c66b39bee0199b9d023c002037805e023845a014408f0fc83562be83ca321844e045808e1d49be21239b49023c35604183ae32181161358cfa38c8c5e02384d203d810227387ca5e9a12a64f41036fd848e6d640f70e59b5d019c06679340e301b87ad017c05e037caf200040d36b482be6fb40a761582be631409f0ac910a39a91a27b3825632c8c9e09c81a2069922a71d807d017c05e0009c4e03840931138a060c6801a08c408f634987a12e982d017c05e02381126c7408f123843901dcafa000406f27f99e5017c0f66bc405714b8055014c29211c404b0e09ba26e183a6603400301282d20148002017840221ea0e214ba05e83382fe14f8212221806d017c42e0144003014804a2bf8a2a01783ae27e808e01d8a7e2178092100818e04a82b201283ae27e8a2a593875e1149292005802e176a14a0c6826a0fb9d0e0f68aae25498da0009781024d38e0518541023c3ae658405f014842e21e40578048e25014c04a0b4805628c80a603489662b88026014855e04a808e18382fe2219dca02d9cba0179fe2211809d023c092029887a06083c9014c09201580d20098ae202983560128a3201480220b4810210083aa0238c8605b811605f82f2037877e7be9fea0fc81261358cfa38c8a5a1f28fad037c0de3fb4117045980d037c17e0bc80de0be41176469b866e79ba22ed84e9034c0a6024804a0158052008a0ce04084020ea8c8605b818601384423fb819623892c22f488b27c8871e0a898ee188848a68040a7024804a0158a320b4a0ba0298026229834a0d1852e005802a00b81620408402061814e034830e057851618889b608f40d328c834a00a8ae21e0802e82e8346058826a2e5801600982d20c789be772853e13e8e662188951029c04a01580a68338401029c04a015a0ce012805682e8a32040808e32183462ba899a0c7804e15f8442376841a3fb40932bd8057014802201282d22bf8a2a015887a0eb89fa05a8a7e32183a201d84524a480168528dda110819654684da0e69b9d015c04a2bf82d20248182029802605b958203481160d5966e5f092e6053805604b411703480a60458afe01289124a440d32bf80d22bf815a05b8186012818228a805200882d229f83a24a49ede15f90a2035980e091982905ac02628a82d277297c24a4415b29b804d04bc182603827a60a40a70128afe0608a2a01480220b481020eb808e27ea14a5258406009818605b8a7e6b783a215f80a642880d6049c2fa60340a77b788ea7c88c49016c99626683e60d2404b0298ba20129b1a6bc8052008805a0d5815a21e986a10c812e6c584d6271812504bc0a629e8059049ccfa33d8e3237c8a4e04b8971029c04a01680a6) (ReplayFast.packedGroup 6 0x5b18421047defa2f19afa4a4843610f8aee2e799f5045c00a76b8b8616385760459cdd044c8ea3e48f9678d40d31979415031c00a15d837901ec70a070837d012cb1a2d094e601f403f012817a00f40570359391012c05600f802201280263c18e7d012c03e0088056012901645390e609781e61b09d1201dc1de45f405f29e80d1012c05601d8b7e012805d01dc03e1cb86ae015803e0088f063c280761c5855901dc03e0089016015872e45080ee744917e24e80764428e924574077008917e24e82f629e83ca45780ce74087d1015c03e008807900fc03e01d805603180263f68e7d031c076015803e032807e214858a163840a77486a622e893a0098e7e0318f1a3bc9c9a3dd40c704a95061028b7e7d0929277486720ada15a75e86b60a381e203181120508edd044c25a0a083f63b140c705091a101dc16600f80263e98e7d017c8ea047404b1639e8100fc1120128132009803e02e870e15d814500fc04a04c87ea744807e429811200f80c601790064069c9a41d405f744807e19c805d01bc6125ac403f01287ea1a981120a3803e433803e04c9d1201f86724a7918601d920500fc03e04c80261a9812a3b4903e7b6875a2d7403f04c86a604a9d1201f867201b803e01d914218483d2038c4ca6ca405f493914e4d1805e47440c719c924a423933e452805e472407709781e605780d601d403f442803e490406f19c91be46890e607a8612096817d012c1120318672012806e4f78f9a3e7909a20c8dda0588b1a06c93d502ecb9620c9afa589406f0128112031867201b93863768162451908649191c64e080ba4de406f012811203186721ab816e4f98faa3e9915a0388dda01b416f4278ec23af902a05b9eaa038858a2ef82ba674406f01b9ca105bcdda20d406f37f8e027148c9e00d96a601b40bb03580b9058c5a24aea0ba058404b01293e104ae05e195404b4288166044867204a934e45681ea74493da012817d017c6120174113044816e04c818e1c38b962f18bd215d96f9063c1ba05bc16e059818e034defa4ab9eb22cc8b3e009846e034418f059816e0449ce6765416f29e8165044c67205b819604c9d1201f81ba2f18b1a162818e0448f263bf8f5a3b2411304c81ba2f1858a2cf8b321a9811106eca7a04c41b34778f5a45540d30349f2d065d3e205bc16e1a9813229e9efa4ab8b322cf858a044c46e69781122bf418f2df8bd22258daa1c48932667824a0a9416f05b81667449382421933207a8a7a7be8b1a162893a45181870f281a60339d0505bc1664289d127be8b1a45686720968e5a4f6416703193e500dc25a00d415b0959cee4f340c72e880560598ba201580c64f840e34ae816217c816e83282d9031cc262e88056056915a0a38186038818e7bf934e06593ce2e8805649a93c2291938a1bb825a25088ce19ca0828549dc20678e0636680c63ba87cd065cfa63ea82f603e8531063cba2015938a06180e2456894239090a1061c18e2e8805623381864f680ee4f3a0363808e062978d9a4f08eea1ee8839063cba2015818e0d3934d063cba201590a2456938a1b8861a063926a0ca80522288d25063dca22e8815a0a382f618681ea015938a1b88b6a37f8e063468c92172874256840c707e8b96259881e23994d67ab80c61ed80ce15d847d061c2aa07c9589060c17a4f8417f77b9da200d417b0089185059c022171415b015815902cc7167c685f1015c6a60a381320158fe23f9816602c920d059c056059937246393b2511816b2509f0a7148dfe25b93f5059da3604c405704c86a6015914e68d914205d83d2075910a18584ca05e405704c805668d87ea0ada15a05d8166493816a4d141671a9816646f83d24688616132832a05edb2a1699aed05dc2b61a9851e03e85865d392e6063802a73d416b18596b1059c6b60ad88ce1a980be08a83d205940bf19c80be147416749084ca67d96c651694720dc405704c86a64ea8fda3f782b668d936a0f4805614780fa0a7857216385867c892e677188060ce846e7e240574a78616132832a6bb80566ca41430f484ca8159b2a0d79ae504cc6a60a3813205087ea439414304c901604c8672461914e09783d25a986ee32c9c527818dfe19a88f67a341331a9828e1a9813243581421fa9021050d09243388ce05983d21bb81421c39c9a42041430509a05059ced63b490921d680b605083d21bb9b4e2eb8bb66de89f26db4133059813205d876a1c4816905dc69a1da413305982b204c816b474867647c41331a98672059875a050825600988d204c83d64e54133095894205a8cb23279cee09d8fbe04c83d21bb80b66cc84e2281961505ac25623483d65a99395059c1661fa9205059d3aa09686725a98cb23279cee502415f42a803e4d4415b0fc86ad051c2ea8044143817850104bc6125dc412b49a86124d3412700893cd045c5ea0ec85f5043c6120359f2a7ee822d040cbde45340ff435920e514940e4ca93b22538a5503dd18e00893e503bd176)))) (q (q (q (ReplayFast.packedGroup 6 0x1a9351036c03605086b6036813a43640db00e828a42f403701f80da00d40e30ad860100dc01246c91ea00d91f1036c07e00a8012217817a47a830247c40bf1a5828d025d08278992f9011c01246c8172408403b1bd8139007c8ea0ad80ea83da0e68608b8674d803a0078046066831202f834900dc1ae0c0401300480224e28036004818600a854e00040370048186025801200d80ca54a88e678d40b3032804d025c01206180962e8801200893da00a80024f383ce3ba826e55a4097004802a000803600880f6153868623a93023ea9e35004c0360ab877a00d81b6026801100bd50a06c401300d87aa06d80da05681760ab802607c9d6a1db8672004869e03e9f323bd9cc2067802e3a088864b9807e025856a076826203883520f18a4202c942e4fe873e50440b35188d45004c25a0048bde3fc94523a0856a01f409b0ab815a00981f275a896a23a9d3e26e885e70880b20cb811606e8e820b58f4a0d68afa02641bb23a84560c140e325a89a626a8bea254a00100bc01600b80e106de13200d41b300f828d04cc70a07f403f010803d036c1324dd403700d87ea036803700d8185063c6960004187008810a000854605fc6864e240db67e817e06180da4dd9e0e4ed40db0ac81a223480da4138b727838c8a323939a3a58c9e1bf8ade2fc8b6e795418705f99fa43690be42490822b78d4505fc0364cb803667e93124bf8bde4be907225081263aa8e0e7a3417784e9329049cb721bfa1a902cd70e0d1881e02f403705d818600980b2049817e05680224f380227288dfe36b8d1a00a8002059854e065818e02d86b603d805200d93d102cc20a2e5816602c4187049815a013412705f815a0618b7e04981b274380224f641b30698302065c0224f0418705f815a00881867f28b423769efa14d844215f80de4d3418f008934d061c1a6110830215f417f008815a4284177008815a4b1802a000816f008868a4e2416700a899a14e415f1a892922bf415b00a92f1014c61a014404300a8041053c02a121414700a9699050c02a1d7412b2de8625047c02a165411700a86b1042c02a1aa40731118071038c9b607340d300a82dd031c70e04240bf2e083bd01ec02a554404b185858100fc68a000403754d84c2377402b00a818200f802a51393aa2f786a60a3918686b9e063a78d4e74b83d21bc8036481a17a7e19f6e433887e03484a62fc403700f802a51393aa2f786a60a3918686b9e063a780362dc81464da4037865942100ac03e00a804a00f802a4fa803e00a807a514803648491921a9828e4ed83d203190da03484ca02f92a9034c2b667d812a851945a3ac9471031c03e00a93b600d9212174919101ec03e00a80361a9828e46493b6484811243696a632c8c9e034403700f802a00d806f4fa804b008919100dc03e00a919200d945201290da216803e00a93b61a9828e0349191012c03e4ed86a60a383d20ac81f201e817610d93764aa8616038403700f802a1a982b2464828e4ed8ff63fc8672868a12e4369376012806e7be92a900acc2200d802a00f811645691e21c8804e03280c64f6934e22e9c99045c6a60a3802a00f811230691a64ec86f22f7859a50341130ad86021caa15900dc112045811e00d8bde1a9828e00f8141045c112045811f30680f5045c02a0ab8079044c02a044811600a811e0a386a63ea8fa6868411f00a83f21ab9d3e163811d045c11600acc2200a4133306937100dcc1a4ec402b00a8036428915a25088d200f804e428934e07a813229e9efa2c68b4216281864f641334d381ea49a810e4f0403719c86a60a3813256a814e00d914e47482567a68cb23279cee4e5403719c86a60a3813205395aa2f78c1a00d815a85e920d00dd0e60f48035056cbde1a9828e19c804a7bea1ae85e8d4a46f91a23489f29053d5aa42490224208bde0d841331a9828e00f81321ea8bde050d1a6306937286b8b727818e9e865942904cc6a60a38132050934645386a60a382b201b924e7be8b1a2d0880a01f41431a9828e04c814e4508bde050414f1a9828e19c804a047c2b20f4811d050d15e45aa03e45d413342490824058bde2dc85ba7818e9e86590bd00dc25e7a69ebe029402b00a8c1a03d90d646386a64ec828e2f786f20f4a17a483870a0ac813100ac02a0a386a6428803637693d900dd38a4568672216803500ac672051814205b8dda1e88952051802a1d69a2e05983d26f9402b0fc8b8605785ee17984f615d856e13e9efa2f28bc6221888a29b845216b802a05383de09a8a9a0864143428915a47882560568706050416f376807e0518b8600f867205b86b605785e615d9efa13282ed05bc16e2f783d205f90e6408865a00d417f2f7825e0298d4e7819d2e3a79f860a084a61dc417b43981a6408416f45391d239b9091059c3f267d812a1629efa51c416306d914d057c8960839afa4b08b0615d834a17741470fc99fa1ab411707c8115050dd167a640f303c825104cc266681412b0fc99f6) (ReplayFast.packedGroup 6 0xdc05200d92ee1c2916a45091924579176040a03d00dc03644291364399016457914e18a81e62349c2a5a9405300b87ea16d80c61a882ca2bd80a100dc02e0ad88ea2c1801e180834644280a200d809a04440372bd85b500bc0aa047802e01494464c8944e4338642237804a00d80fe481405300b811e0ad876a1ad944651393f22d993aa2f794223729409011cdca2b7887e7f0402f04780aa1fa80c6022808601180520968126433802e01e412702191ae4bd9e722da931d011c0c604787ea02a808a02180460ad885e04994464c8936a4ea9206345a02a05484ad049c15e11a84c5047c01e02a40ff0ac813102ad1a603187ea02a40f309581a21c1862a155402f00b9205038e1967078511037db862ed9ba1036cd9e0d140bf0bd80bd034ccb60bd80d1021c0864c785fa4d940d334880bf77e811d012c04a46140af44d801e4c840ab450918e44d90e67ff914d029c5062c29cd9028cbc60d980aa0d640970518661022d29e0079109021c62e5d0407b4d9845e480406b453918e0289141015cea204940534e9933e15991c9006c02a006830a0528089012d3aa513936a4c8a08e43340474ea86864c8403b4ea86e24da40371c19f1500bc8de4da86fa7c5401f01a80120078036011803a00b805246f88e646c89421b884de48388ce7708dfe3469c1201281e273091a1014c06a004802e00d8055011c02e01a803a00d8012015804500bc096004806a01e91be00d920e00e894240886e200b88ce7708dfe3818d1a324805256883260ca80ce59691a101ec06a0048036051842501ac03a02980ae021806a1b99ffe036406b01e82b600e80a602b8086007894223388e64be93521a186ee01aa15277081e20678e06730824236692420338a461f640af029803a25080ae30688ce01e801e7c480bd02bc036029932a01e803a00789420ad93f678788ca067852a77040a701e809700a885d01ec03a00d894201e80a6198809608d90d64ca9e0e4dc40972508dfe3809c523279f0a02540a700481768148686079a01a18c80fd01ec0ae751807a233802a02940af01e8c1a233802a05190da07980a71d786b602b407b00e803643588d2079807a4dc86e602b407b00d90d607988d200e814601e9451021c03a00d816a4dc403b00d801247493b2233803a021803619887a9021c0364ec88ce00491d200e803605187a9015c6621094037007801200d9d1200196ee0158f2e3cc91d20b18045015c01e00d9d120019f2e2b6802601582c61498fbd015c0360079d1200196ee0b986b6751813a05e4037004803647493b6015934607b870201a9391015c01200d91d225080564bf93922329dc237f8e027148c9e1e480e24244057376801d00dc01e015803603480ca02193761b981ee01a93fd021c6f62f780de1a180862f786f609689420298171037d2fa036c1ee03c40d300d805603480da4cb90da1179375036dd4625086f67db8cb23279e060259e8a04f40d301580120614037015825a00788e200491f24848f2e3cc91be2f786ea2dc80d2032829a04a8b0600d91b239c86867a284de3518d4a2b68d9a3488afe2908a7a47a91a217e9e1216f9b7e0db87d9034c01246f801e40880462d09efa46880de47a405703480e20078dda03680564cb40db25086f603681e61cc80f301a9305036c9422f786f6096907205e8686029c86e21f9dc237f9c523508e960a180a612e8bf1034c01e376801246c9532038902101ec6f602b4037045807a00d40bf0ad9a3678782064cb407b02f8001015d532436403b726934500dc28e00f92fd00bc0120a3803e474401f01f802e00d801e00e80065bb805622e92fe4ec93462c781ee1be94b1015c01e00e802e00d82e601f83321ad92fe21d909100ec01e01f802e00e802a051885e4ec90927c19345007c02e1ea805600b803601f92fe06b93b601e9092217801e85686724d186b6364407b1c18875015c02e1ea803b01f802e00d802a22e885e05086b6424816207984a28018b1a32d9efa324924e015822500dc012474402f00e802e00d807e22e807a00196ee034819200196ee22e9c9a4be40d34ca937206b86861b88d9101ec25a05d868606c403b00b803601f801203680065bb803a46c856a46f403b004920d00bc03a0ad802d00ec19a00d807e00e807e22e8942051803e0a381ba0519d4600a807e1d786b60599f6e32c8cb62978c9234881c24209df240f80f20bd80d23b38079070c1a61288bae81241bb4359e6a4dc403b814803a51481a600a84a22eb9fa2773419b00a803601f819a2178012051920e4089f0646f419b00d80db004842500dc0da00d833206641b77e79c36127419b00d80120444037036803601f819a0b986b600196ee06d81ae1a19d4636e41b71ad813d066c07e00d80da06680021a1907200e932d066c25a19c819a06cdabe79d419b41c840e4cb40db00a885e036418700f828e1ca95dd036c03601f88ba05380da0099eda1ad870e75180ad05ec06a42a4173)) (q (ReplayFast.packedGroup 6 0x428002001868a1a091364618036450803201d91a67be8a7a2d0917e83691922dc8bde1ad8e962fc8ada0058afd01dc10a00080061a2803246180364508712439825e7c29c5237f807600f88ce770893e45a40774618036450871243981ee1ad8f067be80be01d40732f881c9007c006007812d00fc0ea001400f151800e00f40630428001016d0a208090d9015c24e4d3403f05f915900bc08e478402b042802a000854e199402b00f9e422f8800600a80b6022813218d802d00ac03e0b3805600a802d010c012456403f7908be2667810a00f810a00080061538ae602a403f0b98002050812900bde426678aa2105812621e401700f801601880e60018086010813600b810628180fa0208006046800206380da418404300180420398062005805a0218106281807a2a48071016c03e01880e600180420218006041811a0478002036901500fc06201f80e6001802a041808600f805a00090162be818a2f1810e036405b00f8062005805a00a808601cc00600091a601ca0124639142186901500fc0160018136001803e4e5407310a84126ca405b039806200a8106281805a00140170018152005805b2a48d01005c02e00583560538062039800603780f2016803601c8a7a04583ae0528002288815a02e80e22eb81021194073000815205382ce01680a600d800601880e600580de02b9ec6048804a02e9efa2d09dae2c68071016c006039806203c807e05380160d580022be80d20168a1a033818a03140cf00180de1cb80ce03f80e2146815e119810e036865234f8d5e29687ca3218111057c51a2729cfa2c0879a38b40ff001872e03f846673e854a38d804a34d857a0368651056c006031872e14685b25d58ce634d864619280da2eb810e119414b0589861044c4e60fe988103cc15a623405b621814a6324017054800605380f2044802a01680620398006005834a057815a12c816361983fa61a415b05698b1057d88e61b849a618415b0fe98d1054ca06053c062039810a04140630188005039c10a10b40df61d989a0fe98b9034c0de053842a10480d22ed9b29037c0de03983fe81b9b5d053c0ae62683fa61d40af02b8bb6052c3fa62a40af2ed9885012c0ae01241471d28001014c8da014413f053805504ec196457411b100811a6d040970258bc504cc02a0b9410b00b810904ac16e04a915904bc68a4ea412b19e914d049c3f212a401b006828d001c0060a3405b0fc8059048c3f212d411f0fc841d02ac0aa0a3411b0fc96bd045c3f246541130fc8315043c3f255741030fc8ce103fc3f270c40fb0fc832103cc3f20c640eb02e801e46340e303898960fe9871038c42a1049b25036c0da031c0c610a83fa5f240db038842a10480d9038c4ee0fe98760879831036db2a087997d034d8aa1049b39031d7ce104980102ed3a61a29181009c02602e40c300987ad02fc02603040b700980b502ac02639c40a70099c9d028c02639f409b0099ea9025c026764408b0099d39021c2b601fc006045876d01ec0062b5406b01a8fa5015c06a0158fa501ac0223c1405700b8f6a001828e00086963c1404b4c0802244d40471d3800100ed3824de878a4df403700799fa43980060a380321c391a6045914e000868244d8dda01f893a0448e4240540331d7802f0458007001802a00b918600d8142217815a1ad90ce48193f28018cb22978032376807e069883e502403300b9186001803605086b6056920600a885e433a00632d8c9207993f24da803a00c929d00ec8da04b403700b9446461800600d80961b6944e4818b6609593aa038942100dc02e5119186001936a2da93aa00e825a1ce950a43382b207a88de186920679c9d9e5a9929e06780d100cc00600a80321db402f001815a007800600a802e05086b621790e6405914e4799c5237f80463768035011c046001872a0504047001802e05086b600a885e40590e645391e67148dfe74480377e7807d00cc2f629e88a900bc00600a801e45390e6463825e23391a61ce875e051901675186b64509e9a1868b6a32d9d9e79c8d2206780be442400700b932200b918600192060ac87ea1da944e50893aa1c28ade3519369001c02e001944e46182564ea8bde1bd93f25028046508400700b918602580064ea936a11790cd00bc02e007913500bc03200b801e4538036464804a67e9016439825e1bd8c1a4639efa4b08b1a238957201f404b0078036464810200c901645391422dc86ea4b59176348805500dc01e3c28f0600c9016453802e1fa8096439914201a86ee09785fe7be81aa030807d00cc01e00b82b603e9f227d091a6001c02e0ad80fa7c89f423bd851e259802668d80061db8c060f88032148a13e7f88b52213884a06f80ea7d2811a048402f00d9322012803667e929e012809600b803646190ce51393f203c9205012c0364c8802e00d9186433936a01287ea481845e4ea402f00d802e0ad88ea18080a603693224a7936a84793a900dc01e00d405307a810d) (ReplayFast.packedGroup 4 0x2c68eae0314043023804e010805603580527a38e06019804a37680c632480ca004809e07980a1019cc92035862a08881a2032405325080c9010c05201b40330348042019807e09680b602880662538032233a03637f8e0236b81567b99d8e7c387f9000c00201c4057000805500bc00200b406f000806d00ec00200e40b300080b1017c00201740d300080ed033c00217140cb000839d031c0020a5405b000805902fc0020ae40bb000871902dc0024f3406b000806902bc00204a40ab0008441013c00201340a700080f5028c002478407b0008042008807a2e885c5021c002060404300080424f8408300090a101fc0024e2407b008918e008807a1f7914101ec00201e806a01d407b00380167448022405860a1e89d026e24077028800d019c0024564047000806500fc00204e4037000853500cc0024f8400f000800e018401f0428145005c10a011400704297d9000c10a0008006007914d001c10a0058002001868a1a09136461910a00d914201d80321c490e67c28cb67148d2237f9df200f9d127e7917d01dc10a00080061a291a64648016442876e001868a461803645086ea1a0913645780760ab80ca439a12645f4077461803645080524054017))) (ReplayFast.packedGroup 3 0x80ce00880320294003004800a0008016007807a02f9a21000c00a004803e0039d1200a806202b813e01e80be020809a017804603580022f18b322cf802611b850a02e85ce0cf801a2bf99d21e8a0a202497ea0018039009c00e2f18b3e0258ae203040030038bbe02280260004013002806a01d400b021803e00d805a00280b2003400b002802e00480c9002c03601680c67e78dfe714804e0329fee015800a2c681b602a4037232804e0108036032808e0049ca20288e027268a5e01592c27be88e2)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z113:=zl 2 0 [3,6,10,18,34] (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z151:=zu 3 0 [2,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z381:=zu 7 1 [6,5,15] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z384:=zu 7 1 [6,3,15] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z388:=zu 7 1 [6,15,39] (by decide)
  have Z390:=zu 7 1 [5,3,15] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z394:=zu 7 1 [5,15,39] (by decide)
  have Z397:=zu 7 1 [3,15,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z573:=zu 11 0 [10,3,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z606:=zu 11 1 [9,3,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z694:=zl 13 0 [12,15,9,29,45] (by decide)
  have Z695:=zl 13 0 [12,15,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z808:=zu 15 1 [14,11,7] (by decide)
  have Z809:=zu 15 1 [14,11,31] (by decide)
  have Z811:=zu 15 1 [14,7,31] (by decide)
  have Z820:=zu 15 1 [11,7,31] (by decide)
  have Z826:=zl 15 1 [14,13,11,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z972:=zu 18 1 [19,2,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1078:=zu 20 1 [21,4,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1129:=zu 21 1 [20,29,5] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1141:=zu 21 1 [29,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1266:=zu 24 0 [26,28,8] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1290:=zu 24 1 [25,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1320:=zu 25 0 [27,29,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1338:=zu 25 1 [24,29,17] (by decide)
  have Z1339:=zu 25 1 [24,29,9] (by decide)
  have Z1340:=zu 25 1 [24,29,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1350:=zu 25 1 [29,17,9] (by decide)
  have Z1351:=zu 25 1 [29,17,57] (by decide)
  have Z1352:=zu 25 1 [29,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1357:=zl 25 1 [24,27,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1364:=zu 26 0 [27,24,58] (by decide)
  have Z1375:=zu 26 0 [24,18,58] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1400:=zu 26 1 [24,18,10] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1424:=zu 27 0 [25,31,19] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1492:=zl 28 0 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1522:=zu 29 0 [28,31,13] (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1525:=zu 29 0 [28,25,13] (by decide)
  have Z1527:=zu 29 0 [28,21,13] (by decide)
  have Z1531:=zu 29 0 [31,25,13] (by decide)
  have Z1533:=zu 29 0 [31,21,13] (by decide)
  have Z1536:=zu 29 0 [25,21,13] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1556:=zu 29 1 [31,25,21] (by decide)
  have Z1568:=zl 29 1 [28,31,25,13,61] (by decide)
  have Z1569:=zl 29 1 [28,31,21,13,61] (by decide)
  have Z1570:=zl 29 1 [28,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1632:=zu 31 0 [30,27,63] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
  have Z1654:=zu 31 1 [30,29,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1678:=m.sepC 32 (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1743:=zu 33 0 [35,37,49] (by decide)
  have Z1745:=zu 33 0 [35,41,49] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1852:=zu 35 0 [33,43,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1861:=zl 35 0 [34,33,43,51,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z2008:=zu 38 0 [36,34,54] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2102:=m.sepC 40 (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2172:=zu 41 0 [45,33,57] (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2193:=zu 41 1 [43,45,57] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2200:=zu 41 1 [45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2381:=zl 45 1 [47,41,37,61,13] (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2758:=zl 53 0 [52,55,61,37,21] (by decide)
  have Z2760:=zl 53 0 [55,49,61,37,21] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2982:=zu 57 1 [56,41,25] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2992:=zu 57 1 [49,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3064:=zu 59 0 [57,63,43] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3248:=zu 62 1 [60,58,54] (by decide)
  have Z3250:=zu 62 1 [60,58,30] (by decide)
  have Z3252:=zu 62 1 [60,54,30] (by decide)
  intro h16 h23 h62 h64 h72 h78 h87 h88 h92 h93 h104 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u8 := (R u72 (m.sepC 7 (by decide)) 72)
  have u40 := (R u104 (m.sepC 39 (by decide)) 104)
  have u103 := (R u120 (R u104 (R u72 (zu 39 1 [38,55,7] (by decide)) 72) 104) 120)
  have u102 := (R u120 (R u104 (R u72 (zu 39 1 [37,55,7] (by decide)) 72) 104) 120)
  have u100 := (R u120 (R u104 (R u72 (zu 39 1 [35,55,7] (by decide)) 72) 104) 120)
  have u112 := (R u120 (R u104 (R u72 (zu 39 1 [47,55,7] (by decide)) 72) 104) 120)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u56 := (R u120 (m.sepC 55 (by decide)) 120)
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s25190 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(R (zp true [11,13,25] [] 0 0 (by decide)) u78 78),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨Z1099,(R (R (zp true [37,41,47] [] 0 0 (by decide)) u102 102) u112 112),Z1099,Z1099⟩,⟨(R Z2018 u40 40),(R (zp false [3,20,23] [] 0 0 (by decide)) u88 88),(R Z2018 u40 40),(R Z2018 u40 40)⟩,(zu 62 1 [58,54,30] (by decide))⟩,⟨⟨Z194,(R (R (zp true [13,19,47] [] 0 0 (by decide)) u78 78) u112 112),Z194,Z194⟩,⟨(R Z1301 u93 93),(zp false [5,33] [46] 0 1 (by decide)),(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨bk45.1.2.2.1.1,(zp false [6,18,29] [] 0 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,(zb 24 0 (by decide))⟩,⟨⟨bk107.1.1.2.1.2.1,(R (zp true [14,47,59] [] 0 0 (by decide)) u112 112),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1417,(R (zp false [15,54] [40] 1 0 (by decide)) u16 16),Z1417,Z1417⟩,⟨bk113.1.2.2.2.1,(R (zp false [15,20,29] [] 0 0 (by decide)) u16 16),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,(zb 47 1 (by decide))⟩,⟨⟨Z923,(R (R (zp true [25,31,61] [] 0 0 (by decide)) u62 62) u126 126),Z923,Z923⟩,⟨Z1591,(R (zp false [23,53] [40] 1 0 (by decide)) u88 88),Z1591,Z1591⟩,⟨bk49.2.2.2.1.1,(zp false [18,24,29] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩,(R (R (zp true [13,47] [32] 0 1 (by decide)) u78 78) u112 112)⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zp true [11,21,26] [] 0 0 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨Z1115,(R (R (zp true [41,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1115,Z1115⟩,⟨Z2178,(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),Z2178,Z2178⟩,(zb 0 4 (by decide))⟩,⟨⟨(R Z273 u8 8),(R (R (R (zp true [13,26,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1318,(R (zp false [6,27] [46] 0 1 (by decide)) u92 92),Z1318,Z1318⟩,⟨bk45.2.1.2.2.2.2,(zp false [6,30,54] [] 0 0 (by decide)),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩,(zb 28 0 (by decide))⟩,⟨⟨Z613,(R (R (zp true [19,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z613,Z613⟩,⟨Z1433,(zp false [17,53] [40] 1 0 (by decide)),Z1433,Z1433⟩,⟨Z2628,(R (R (zp false [15,24,27] [] 0 0 (by decide)) u16 16) u92 92),Z2628,Z2628⟩,(zb 53 1 (by decide))⟩,⟨⟨(R Z983 u87 87),(R (zp true [26,28,59] [] 0 0 (by decide)) u93 93),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u64 Z1634 64),(R (zp false [27,51] [46] 0 1 (by decide)) u92 92),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨Z2988,(R (zp false [20,23,57] [] 0 0 (by decide)) u88 88),Z2988,Z2988⟩,(R (zp true [19,35] [32] 0 1 (by decide)) u100 100)⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(R (R (zp true [11,26,61] [] 0 0 (by decide)) u62 62) u126 126),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨(R u23 Z1149 23),(zp false [3,20] [46] 0 1 (by decide)),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨(R u43 Z2225 43),(zp false [5,20,33] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(zb 9 3 (by decide))⟩,⟨⟨(R u104 (R u72 Z392 72) 104),(R (R (zp true [13,47,59] [] 0 0 (by decide)) u78 78) u112 112),(R u104 (R u72 Z392 72) 104),(R u104 (R u72 Z392 72) 104)⟩,⟨Z1343,(zp false [9,18] [46] 0 1 (by decide)),Z1343,Z1343⟩,⟨bk49.1.1.2.1.2.2,(zp false [9,20,24] [] 0 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,(zb 33 2 (by decide))⟩,⟨⟨(R Z747 u16 16),(R (R (zp true [19,37,47] [] 0 0 (by decide)) u102 102) u112 112),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1524,(zp false [18,33] [40] 1 0 (by decide)),Z1524,Z1524⟩,⟨Z2681,(R (zp false [17,18,23] [] 0 0 (by decide)) u88 88),Z2681,Z2681⟩,(m.conC 8 (by decide))⟩,⟨⟨Z1000,(R (zp true [28,31,41] [] 0 0 (by decide)) u93 93),Z1000,Z1000⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp false [30,53] [46] 0 1 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk107.2.2.2.1.2.2,(R (zp false [23,24,29] [] 0 0 (by decide)) u88 88),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩,(R (R (zp true [26,61] [16] 1 0 (by decide)) u62 62) u126 126)⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(R (zp true [11,41,47] [] 0 0 (by decide)) u112 112),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨(R u23 Z1167 23),(zp false [3,54] [46] 0 1 (by decide)),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨bk43.2.1.2.2.1.1,(zp false [5,29,30] [] 0 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,(zb 14 5 (by decide))⟩,⟨⟨Z499,(zp true [14,26,62] [] 0 0 (by decide)),Z499,Z499⟩,⟨Z1382,(zp false [9,54] [40] 1 0 (by decide)),Z1382,Z1382⟩,⟨Z2522,(R (R (zp false [15,17,23] [] 0 0 (by decide)) u16 16) u88 88),Z2522,Z2522⟩,(zb 41 1 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (R (R (zp true [21,28,61] [] 0 0 (by decide)) u62 62) u93 93) u126 126),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1575,(zp false [20,33] [40] 1 0 (by decide)),Z1575,Z1575⟩,⟨(R Z2757 u56 56),(R (zp false [17,27,29] [] 0 0 (by decide)) u92 92),(R Z2757 u56 56),(R Z2757 u56 56)⟩,(zp true [11,31] [32] 0 1 (by decide))⟩,⟨⟨(R Z1038 u88 88),(R (R (R (zp true [31,35,61] [] 0 0 (by decide)) u62 62) u100 100) u126 126),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1841,(zp false [53,57] [46] 0 1 (by decide)),Z1841,Z1841⟩,⟨(R Z3099 u128 128),(R (zp false [24,27,57] [] 0 0 (by decide)) u92 92),(R Z3099 u128 128),(R Z3099 u128 128)⟩,(R (R (R (zp true [37,61] [32] 0 1 (by decide)) u62 62) u102 102) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (zp true [11,13,47] [] 0 0 (by decide)) u78 78) u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1103,(R (zp true [37,59,62] [] 0 0 (by decide)) u102 102),Z1103,Z1103⟩,⟨Z2102,(R (zp false [3,23,51] [] 0 0 (by decide)) u88 88),Z2102,Z2102⟩,(R (zl 62 1 [63,58,54,46,30] (by decide)) u128 128)⟩,⟨⟨bk65.2.2.1.2.1.2,(R (zp true [13,21,26] [] 0 0 (by decide)) u78 78),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨(R Z1306 u93 93),(zp false [6,9] [40] 1 0 (by decide)),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨bk45.2.1.1.2.2.2,(zp false [6,20,54] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,(zb 24 5 (by decide))⟩,⟨⟨Z559,(R (R (zp true [14,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z559,Z559⟩,⟨Z1421,(zp false [17,20] [40] 1 0 (by decide)),Z1421,Z1421⟩,⟨bk113.1.2.1.2.1,(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,(m.conC 10 (by decide))⟩,⟨⟨Z930,(R (R (R (zp true [25,38,61] [] 0 0 (by decide)) u62 62) u103 103) u126 126),Z930,Z930⟩,⟨Z1608,(R (zp false [23,57] [46] 0 1 (by decide)) u88 88),Z1608,Z1608⟩,⟨bk113.2.2.2.2.2.2,(zp false [18,29,33] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩,(zp true [14,19] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zp true [11,21,59] [] 0 0 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z1129,(R (R (zp true [59,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1129,Z1129⟩,⟨Z2201,(R (zp false [5,17,23] [] 0 0 (by decide)) u88 88),Z2201,Z2201⟩,(m.conC 11 (by decide))⟩,⟨⟨Z300,(R (R (zp true [13,31,35] [] 0 0 (by decide)) u78 78) u100 100),Z300,Z300⟩,⟨Z1322,(zp false [6,30] [46] 0 1 (by decide)),Z1322,Z1322⟩,⟨(R (R (R (R Z2381 u78 78) u102 102) u112 112) u126 126),(R (zp false [9,15,24] [] 0 0 (by decide)) u16 16),(R (R (R (R Z2381 u78 78) u102 102) u112 112) u126 126),(R (R (R (R Z2381 u78 78) u102 102) u112 112) u126 126)⟩,(zb 28 5 (by decide))⟩,⟨⟨(R Z617 u92 92),(R (zp true [19,28,62] [] 0 0 (by decide)) u93 93),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1439,(zp false [17,57] [40] 1 0 (by decide)),Z1439,Z1439⟩,⟨(R Z2651 u56 56),(R (zp false [15,24,57] [] 0 0 (by decide)) u16 16),(R Z2651 u56 56),(R Z2651 u56 56)⟩,(zb 53 5 (by decide))⟩,⟨⟨(R Z988 u87 87),(R (R (R (zp true [26,35,61] [] 0 0 (by decide)) u62 62) u100 100) u126 126),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u64 Z1643 64),(R (zp false [27,57] [40] 1 0 (by decide)) u92 92),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R Z2995 u126 126),(R (zp false [20,27,53] [] 0 0 (by decide)) u92 92),(R Z2995 u126 126),(R Z2995 u126 126)⟩,(zp true [19,62] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(R (R (R (zp true [11,28,61] [] 0 0 (by decide)) u62 62) u93 93) u126 126),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨(R u23 Z1153 23),(R (zp false [3,27] [40] 1 0 (by decide)) u92 92),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨bk107.2.1.1.1.1,(zp false [5,20,57] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,(zb 11 2 (by decide))⟩,⟨⟨bk1.2.2.2.2.1.2,(R (R (R (zp true [13,61,62] [] 0 0 (by decide)) u62 62) u78 78) u126 126),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1353,(R (zp false [9,23] [46] 0 1 (by decide)) u88 88),Z1353,Z1353⟩,⟨(R u49 Z2505 49),(R (R (zp false [9,23,27] [] 0 0 (by decide)) u88 88) u92 92),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(zb 35 0 (by decide))⟩,⟨⟨Z758,(R (zp true [19,38,62] [] 0 0 (by decide)) u103 103),Z758,Z758⟩,⟨Z1533,(zp false [18,53] [46] 0 1 (by decide)),Z1533,Z1533⟩,⟨bk113.2.2.1.2.1,(R (zp false [17,20,23] [] 0 0 (by decide)) u88 88),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩,(m.conC 7 (by decide))⟩,⟨⟨Z1004,(R (R (R (R (zp true [28,35,61] [] 0 0 (by decide)) u62 62) u93 93) u100 100) u126 126),Z1004,Z1004⟩,⟨Z1745,(zp false [33,53] [40] 1 0 (by decide)),Z1745,Z1745⟩,⟨bk107.2.2.2.2.2.2,(R (R (zp false [23,27,53] [] 0 0 (by decide)) u88 88) u92 92),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩,(R (R (R (zp true [28,61] [16] 1 0 (by decide)) u62 62) u93 93) u126 126)⟩⟩,⟨⟨⟨Z151,(R (zp true [11,47,62] [] 0 0 (by decide)) u112 112),Z151,Z151⟩,⟨(R u23 Z1206 23),(R (zp false [5,15] [46] 0 1 (by decide)) u16 16),(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨bk43.2.1.2.2.1.2,(zp false [5,29,54] [] 0 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,(zb 17 3 (by decide))⟩,⟨⟨(R Z507 u78 78),(R (R (R (zp true [14,28,61] [] 0 0 (by decide)) u62 62) u93 93) u126 126),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1400,(R (zp false [15,18] [40] 1 0 (by decide)) u16 16),Z1400,Z1400⟩,⟨bk49.1.2.1.2.1,(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,(zb 41 5 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp true [21,37,59] [] 0 0 (by decide)) u102 102),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1579,(zp false [20,54] [40] 1 0 (by decide)),Z1579,Z1579⟩,⟨(R u120 Z2773 120),(zp false [17,29,51] [] 0 0 (by decide)),(R u120 Z2773 120),(R u120 Z2773 120)⟩,(R (R (zp true [11,61] [16] 1 0 (by decide)) u62 62) u126 126)⟩,⟨⟨(R u23 Z1044 23),(R (R (R (zp true [31,38,61] [] 0 0 (by decide)) u62 62) u103 103) u126 126),(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨(R Z1859 u40 40),(zp false [3,5,29] [] 0 0 (by decide)),(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨(R (R Z3103 u92 92) u128 128),(R (zp false [27,29,30] [] 0 0 (by decide)) u92 92),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩,(R (R (zp true [41,61] [16] 1 0 (by decide)) u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(R (R (zp true [11,14,61] [] 0 0 (by decide)) u62 62) u126 126),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨Z1107,(R (R (R (R (zp true [38,47,61] [] 0 0 (by decide)) u62 62) u103 103) u112 112) u126 126),Z1107,Z1107⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [3,29,51] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,(R u64 (zu 63 0 [62,47,31] (by decide)) 64)⟩,⟨⟨bk65.2.2.2.1.1,(R (zp true [13,21,59] [] 0 0 (by decide)) u78 78),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1310,(zp false [6,17] [46] 0 1 (by decide)),Z1310,Z1310⟩,⟨bk109.2.1.1.2.2.2,(zp false [6,24,29] [] 0 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,(zb 26 2 (by decide))⟩,⟨⟨(R Z586 u16 16),(R (zp true [19,25,47] [] 0 0 (by decide)) u112 112),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1425,(R (zp false [17,27] [40] 1 0 (by decide)) u92 92),Z1425,Z1425⟩,⟨bk49.2.1.1.1.2.1,(R (R (R (zp false [15,23,27] [] 0 0 (by decide)) u16 16) u88 88) u92 92),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,(zb 48 2 (by decide))⟩,⟨⟨Z934,(R (R (R (zp true [25,47,61] [] 0 0 (by decide)) u62 62) u112 112) u126 126),Z934,Z934⟩,⟨(R (R Z1622 u87 87) u93 93),(zp false [24,53] [40] 1 0 (by decide)),(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨(R Z2968 u62 62),(zp false [18,30,54] [] 0 0 (by decide)),(R Z2968 u62 62),(R Z2968 u62 62)⟩,(zp true [14,41] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(R (zp true [11,25,37] [] 0 0 (by decide)) u102 102),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨Z1139,(zp false [3,6] [46] 0 1 (by decide)),Z1139,Z1139⟩,⟨Z2205,(zp false [5,18,20] [] 0 0 (by decide)),Z2205,Z2205⟩,(zb 3 4 (by decide))⟩,⟨⟨(R (R Z352 u87 87) u103 103),(R (R (R (zp true [13,37,47] [] 0 0 (by decide)) u78 78) u102 102) u112 112),(R (R Z352 u87 87) u103 103),(R (R Z352 u87 87) u103 103)⟩,⟨Z1326,(zp false [6,53] [40] 1 0 (by decide)),Z1326,Z1326⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp false [9,15,57] [] 0 0 (by decide)) u16 16),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(zb 31 0 (by decide))⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [19,31,47] [] 0 0 (by decide)) u112 112),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1488,(R (zp false [18,23] [46] 0 1 (by decide)) u88 88),Z1488,Z1488⟩,⟨(R u120 Z2659 120),(R (R (zp false [15,27,54] [] 0 0 (by decide)) u16 16) u92 92),(R u120 Z2659 120),(R u120 Z2659 120)⟩,(zb 57 1 (by decide))⟩,⟨⟨Z992,(R (R (zp true [26,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z992,Z992⟩,⟨(R (R Z1674 u92 92) u128 128),(zp false [29,51] [46] 0 1 (by decide)),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨Z2999,(zp false [20,29,53] [] 0 0 (by decide)),Z2999,Z2999⟩,(zp true [25,26] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨Z88,(R (R (zp true [11,31,61] [] 0 0 (by decide)) u62 62) u126 126),Z88,Z88⟩,⟨(R u23 Z1157 23),(zp false [3,30] [40] 1 0 (by decide)),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨bk107.1.2.2.1.1,(R (zp false [5,23,30] [] 0 0 (by decide)) u88 88),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,(zb 13 2 (by decide))⟩,⟨⟨Z471,(R (R (zp true [14,19,61] [] 0 0 (by decide)) u62 62) u126 126),Z471,Z471⟩,⟨(R Z1357 u92 92),(R (zp false [9,27] [46] 0 1 (by decide)) u92 92),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨bk113.1.1.1.1.2.2,(zp false [9,24,30] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(zb 35 5 (by decide))⟩,⟨⟨Z775,(R (zp true [19,47,62] [] 0 0 (by decide)) u112 112),Z775,Z775⟩,⟨(R Z1545 u62 62),(R (zp false [20,23] [40] 1 0 (by decide)) u88 88),(R Z1545 u62 62),(R Z1545 u62 62)⟩,⟨bk113.2.2.2.1.1,(R (R (zp false [17,23,27] [] 0 0 (by decide)) u88 88) u92 92),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩,(zb 62 2 (by decide))⟩,⟨⟨Z1008,(R (R (R (zp true [28,41,61] [] 0 0 (by decide)) u62 62) u93 93) u126 126),Z1008,Z1008⟩,⟨(R (R Z1778 u100 100) u102 102),(zp false [51,53] [40] 1 0 (by decide)),(R (R Z1778 u100 100) u102 102),(R (R Z1778 u100 100) u102 102)⟩,⟨Z3052,(R (zp false [23,29,51] [] 0 0 (by decide)) u88 88),Z3052,Z3052⟩,(zp true [31,59] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (R (zp true [13,14,47] [] 0 0 (by decide)) u78 78) u112 112),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1266,(zp false [5,20] [46] 0 1 (by decide)),Z1266,Z1266⟩,⟨bk107.2.1.2.2.1.1,(R (zp false [6,15,18] [] 0 0 (by decide)) u16 16),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,(zb 18 2 (by decide))⟩,⟨⟨Z512,(R (R (zp true [14,31,61] [] 0 0 (by decide)) u62 62) u126 126),Z512,Z512⟩,⟨(R Z1408 u92 92),(R (R (zp false [15,23] [46] 0 1 (by decide)) u16 16) u88 88),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨bk49.1.2.2.2.2.2,(R (R (zp false [15,18,23] [] 0 0 (by decide)) u16 16) u88 88),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,(zb 42 3 (by decide))⟩,⟨⟨Z904,(zp true [21,41,59] [] 0 0 (by decide)),Z904,Z904⟩,⟨(R u23 Z1583 23),(R (zp false [23,24] [40] 1 0 (by decide)) u88 88),(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨(R u120 Z2815 120),(zp false [17,30,53] [] 0 0 (by decide)),(R u120 Z2815 120),(R u120 Z2815 120)⟩,(R (zp true [13,19] [32] 0 1 (by decide)) u78 78)⟩,⟨⟨(R (R Z1090 u87 87) u93 93),(R (R (R (zp true [31,47,61] [] 0 0 (by decide)) u62 62) u112 112) u126 126),(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨bk45.1.1.2.2.1,(R (zp false [3,15,24] [] 0 0 (by decide)) u16 16),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨bk109.2.2.2.2.2.2,(R (zp false [27,29,54] [] 0 0 (by decide)) u92 92),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩,(R (R (zp true [59,61] [16] 1 0 (by decide)) u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(R (zp true [11,19,37] [] 0 0 (by decide)) u102 102),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨Z1111,(R (R (R (zp true [38,61,62] [] 0 0 (by decide)) u62 62) u103 103) u126 126),Z1111,Z1111⟩,⟨Z2172,(zp false [5,9,20] [] 0 0 (by decide)),Z2172,Z2172⟩,(zb 0 2 (by decide))⟩,⟨⟨Z247,(R (zp true [13,25,59] [] 0 0 (by decide)) u78 78),Z247,Z247⟩,⟨Z1314,(zp false [6,20] [46] 0 1 (by decide)),Z1314,Z1314⟩,⟨bk109.2.1.2.1.1,(zp false [6,29,33] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(zb 27 2 (by decide))⟩,⟨⟨(R Z591 u16 16),(zp true [19,26,31] [] 0 0 (by decide)),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1429,(zp false [17,33] [40] 1 0 (by decide)),Z1429,Z1429⟩,⟨bk113.2.1.1.1.2.2,(R (R (zp false [15,23,51] [] 0 0 (by decide)) u16 16) u88 88),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,(zb 51 2 (by decide))⟩,⟨⟨Z970,(R (zp true [26,28,31] [] 0 0 (by decide)) u93 93),Z970,Z970⟩,⟨Z1626,(R (zp false [27,29] [46] 0 1 (by decide)) u92 92),Z1626,Z1626⟩,⟨Z2976,(R (zp false [20,23,30] [] 0 0 (by decide)) u88 88),Z2976,Z2976⟩,(R (R (zp true [14,61] [32] 0 1 (by decide)) u62 62) u126 126)⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(R (R (zp true [11,25,61] [] 0 0 (by decide)) u62 62) u126 126),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨(R Z1143 u88 88),(zp false [3,17] [46] 0 1 (by decide)),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨bk43.1.2.2.1.2.1,(zp false [5,20,24] [] 0 0 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,(zb 5 4 (by decide))⟩,⟨⟨(R u72 Z384 72),(R (R (R (zp true [13,38,47] [] 0 0 (by decide)) u78 78) u103 103) u112 112),(R u72 Z384 72),(R u72 Z384 72)⟩,⟨Z1339,(zp false [6,57] [46] 0 1 (by decide)),Z1339,Z1339⟩,⟨bk49.1.1.1.1.2.2,(zp false [9,17,57] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,(zb 31 5 (by decide))⟩,⟨⟨(R Z694 u16 16),(R (R (zp true [19,35,47] [] 0 0 (by decide)) u100 100) u112 112),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1519,(zp false [18,29] [40] 1 0 (by decide)),Z1519,Z1519⟩,⟨(R u120 Z2667 120),(R (zp false [15,29,53] [] 0 0 (by decide)) u16 16),(R u120 Z2667 120),(R u120 Z2667 120)⟩,(zb 57 5 (by decide))⟩,⟨⟨Z996,(R (R (zp true [26,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z996,Z996⟩,⟨Z1678,(zp false [29,54] [46] 0 1 (by decide)),Z1678,Z1678⟩,⟨bk43.2.2.2.2.2.1,(zp false [20,30,53] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩,(zp true [25,62] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(R (R (zp true [11,37,47] [] 0 0 (by decide)) u102 102) u112 112),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨(R u23 Z1161 23),(zp false [3,51] [46] 0 1 (by decide)),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨bk107.2.1.1.2.1.2,(R (zp false [5,23,54] [] 0 0 (by decide)) u88 88),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,(zb 14 1 (by decide))⟩,⟨⟨Z480,(R (R (zp true [14,25,61] [] 0 0 (by decide)) u62 62) u126 126),Z480,Z480⟩,⟨Z1362,(zp false [9,33] [40] 1 0 (by decide)),Z1362,Z1362⟩,⟨bk113.1.2.1.1.1,(zp false [9,29,33] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(zb 38 3 (by decide))⟩,⟨⟨(R u72 Z811 72),(R (zp true [21,26,28] [] 0 0 (by decide)) u93 93),(R u72 Z811 72),(R u72 Z811 72)⟩,⟨(R (R (R Z1570 u78 78) u93 93) u126 126),(R (zp false [20,27] [46] 0 1 (by decide)) u92 92),(R (R (R Z1570 u78 78) u93 93) u126 126),(R (R (R Z1570 u78 78) u93 93) u126 126)⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [17,23,53] [] 0 0 (by decide)) u88 88),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩,(zp true [11,14] [32] 0 1 (by decide))⟩,⟨⟨Z1025,(R (R (R (zp true [28,59,61] [] 0 0 (by decide)) u62 62) u93 93) u126 126),Z1025,Z1025⟩,⟨(R Z1782 u102 102),(zp false [51,57] [40] 1 0 (by decide)),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨Z3067,(R (zp false [23,30,53] [] 0 0 (by decide)) u88 88),Z3067,Z3067⟩,(R (R (R (zp true [35,61] [16] 1 0 (by decide)) u62 62) u100 100) u126 126)⟩⟩,⟨⟨⟨(R u72 Z179 72),(R (R (zp true [13,19,28] [] 0 0 (by decide)) u78 78) u93 93),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1279,(zp false [5,29] [40] 1 0 (by decide)),Z1279,Z1279⟩,⟨bk45.1.2.2.2.1,(R (zp false [6,15,54] [] 0 0 (by decide)) u16 16),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,(zb 20 3 (by decide))⟩,⟨⟨bk107.1.1.1.1.1,(R (R (R (zp true [14,37,61] [] 0 0 (by decide)) u62 62) u102 102) u126 126),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1412,(R (zp false [15,29] [46] 0 1 (by decide)) u16 16),Z1412,Z1412⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [15,18,54] [] 0 0 (by decide)) u16 16),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,(zb 44 1 (by decide))⟩,⟨⟨Z908,(R (R (zp true [21,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z908,Z908⟩,⟨(R u23 Z1587 23),(R (zp false [23,29] [40] 1 0 (by decide)) u88 88),(R u23 Z1587 23),(R u23 Z1587 23)⟩,⟨(R u120 (R u104 Z2869 104) 120),(R (zp false [18,23,29] [] 0 0 (by decide)) u88 88),(R u120 (R u104 Z2869 104) 120),(R u120 (R u104 Z2869 104) 120)⟩,(R (R (zp true [13,28] [16] 1 0 (by decide)) u78 78) u93 93)⟩,⟨⟨Z1095,(R (R (R (R (zp true [35,47,61] [] 0 0 (by decide)) u62 62) u100 100) u112 112) u126 126),Z1095,Z1095⟩,⟨Z1962,(R (zp false [3,18,23] [] 0 0 (by decide)) u88 88),Z1962,Z1962⟩,⟨Z3237,(zp false [29,33,53] [] 0 0 (by decide)),Z3237,Z3237⟩,(R (R (zp true [61,62] [16] 1 0 (by decide)) u62 62) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(R (R (zp true [11,13,28] [] 0 0 (by decide)) u78 78) u93 93),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨Z1100,(R (R (R (zp true [37,41,61] [] 0 0 (by decide)) u62 62) u102 102) u126 126),Z1100,Z1100⟩,⟨(R Z2020 u40 40),(zp false [3,20,29] [] 0 0 (by decide)),(R Z2020 u40 40),(R Z2020 u40 40)⟩,(R (zl 62 1 [63,60,58,54,46] (by decide)) u128 128)⟩,⟨⟨bk1.2.2.1.2.1.2,(R (zp true [13,19,59] [] 0 0 (by decide)) u78 78),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨(R Z1302 u93 93),(zp false [5,51] [46] 0 1 (by decide)),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨bk45.1.2.2.1.2.1,(zp false [6,18,54] [] 0 0 (by decide)),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,(zb 24 2 (by decide))⟩,⟨⟨bk107.1.1.1.2.1.2,(R (R (R (zp true [14,47,61] [] 0 0 (by decide)) u62 62) u112 112) u126 126),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1418,(R (zp false [15,54] [46] 0 1 (by decide)) u16 16),Z1418,Z1418⟩,⟨bk113.1.2.2.1.2.2,(R (zp false [15,20,30] [] 0 0 (by decide)) u16 16),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,(zb 47 2 (by decide))⟩,⟨⟨Z924,(R (R (R (zp true [25,35,61] [] 0 0 (by decide)) u62 62) u100 100) u126 126),Z924,Z924⟩,⟨(R u23 Z1592 23),(R (zp false [23,53] [46] 0 1 (by decide)) u88 88),(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨bk113.2.2.2.2.1.1,(R (zp false [18,27,29] [] 0 0 (by decide)) u92 92),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩,(R (R (R (zp true [13,61] [16] 1 0 (by decide)) u62 62) u78 78) u126 126)⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(R (zp true [11,21,37] [] 0 0 (by decide)) u102 102),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z1126,(R (R (R (zp true [47,59,61] [] 0 0 (by decide)) u62 62) u112 112) u126 126),Z1126,Z1126⟩,⟨Z2193,(R (R (zp false [5,15,23] [] 0 0 (by decide)) u16 16) u88 88),Z2193,Z2193⟩,(m.conC 4 (by decide))⟩,⟨⟨(R u72 Z276 72),(R (R (zp true [13,28,31] [] 0 0 (by decide)) u78 78) u93 93),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1319,(zp false [6,29] [40] 1 0 (by decide)),Z1319,Z1319⟩,⟨bk45.2.1.2.2.1,(R (zp false [9,15,17] [] 0 0 (by decide)) u16 16),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(zb 28 1 (by decide))⟩,⟨⟨(R Z614 u92 92),(R (zp true [19,28,31] [] 0 0 (by decide)) u93 93),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1434,(zp false [17,53] [46] 0 1 (by decide)),Z1434,Z1434⟩,⟨Z2648,(R (zp false [15,24,29] [] 0 0 (by decide)) u16 16),Z2648,Z2648⟩,(zb 53 2 (by decide))⟩,⟨⟨(R Z984 u87 87),(R (R (R (zp true [26,28,61] [] 0 0 (by decide)) u62 62) u93 93) u126 126),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1636,(R (zp false [27,53] [40] 1 0 (by decide)) u92 92),Z1636,Z1636⟩,⟨Z2992,(zp false [20,24,29] [] 0 0 (by decide)),Z2992,Z2992⟩,(R (zp true [19,47] [32] 0 1 (by decide)) u112 112)⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(R (zp true [11,28,31] [] 0 0 (by decide)) u93 93),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨(R u23 Z1150 23),(R (zp false [3,23] [40] 1 0 (by decide)) u88 88),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨bk107.1.2.2.2.2.1,(zp false [5,20,51] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,(zb 9 4 (by decide))⟩,⟨⟨(R u104 (R u72 Z394 72) 104),(R (R (R (R (zp true [13,47,61] [] 0 0 (by decide)) u62 62) u78 78) u112 112) u126 126),(R u104 (R u72 Z394 72) 104),(R u104 (R u72 Z394 72) 104)⟩,⟨Z1350,(zp false [9,20] [40] 1 0 (by decide)),Z1350,Z1350⟩,⟨bk49.1.1.2.2.2.2,(R (zp false [9,20,27] [] 0 0 (by decide)) u92 92),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,(zb 33 3 (by decide))⟩,⟨⟨(R Z748 u16 16),(R (R (R (zp true [19,37,61] [] 0 0 (by decide)) u62 62) u102 102) u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1525,(zp false [18,51] [40] 1 0 (by decide)),Z1525,Z1525⟩,⟨bk49.2.2.1.1.2.2,(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩,(zb 59 5 (by decide))⟩,⟨⟨Z1001,(R (zp true [28,31,59] [] 0 0 (by decide)) u93 93),Z1001,Z1001⟩,⟨Z1731,(zp false [30,54] [40] 1 0 (by decide)),Z1731,Z1731⟩,⟨bk107.2.2.2.1.2.1,(R (R (zp false [23,27,29] [] 0 0 (by decide)) u88 88) u92 92),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩,(R (R (zp true [26,61] [32] 0 1 (by decide)) u62 62) u126 126)⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zp true [11,41,59] [] 0 0 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨(R u23 Z1168 23),(zp false [3,57] [40] 1 0 (by decide)),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨bk43.2.1.2.1.1,(zp false [5,29,33] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,(zb 17 0 (by decide))⟩,⟨⟨Z500,(R (zp true [14,28,31] [] 0 0 (by decide)) u93 93),Z500,Z500⟩,⟨Z1383,(zp false [9,57] [40] 1 0 (by decide)),Z1383,Z1383⟩,⟨bk49.1.2.1.2.2.2,(R (zp false [15,17,24] [] 0 0 (by decide)) u16 16),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,(zb 41 2 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (R (zp true [21,31,61] [] 0 0 (by decide)) u62 62) u126 126),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1576,(zp false [20,33] [46] 0 1 (by decide)),Z1576,Z1576⟩,⟨(R (R Z2758 u56 56) u62 62),(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),(R (R Z2758 u56 56) u62 62),(R (R Z2758 u56 56) u62 62)⟩,(zp true [11,41] [32] 0 1 (by decide))⟩,⟨⟨(R (R Z1040 u88 88) u92 92),(R (zp true [31,37,41] [] 0 0 (by decide)) u102 102),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1852,(zp false [54,57] [40] 1 0 (by decide)),Z1852,Z1852⟩,⟨(R (R Z3100 u92 92) u128 128),(zp false [24,29,30] [] 0 0 (by decide)),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩,(R (R (R (zp true [38,61] [16] 1 0 (by decide)) u62 62) u103 103) u126 126)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(R (R (R (zp true [11,13,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z1104,(R (R (R (zp true [37,61,62] [] 0 0 (by decide)) u62 62) u102 102) u126 126),Z1104,Z1104⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp false [3,27,29] [] 0 0 (by decide)) u92 92),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,(zl 62 1 [60,58,54,46,30] (by decide))⟩,⟨⟨bk65.2.2.1.1.2.2,(R (R (zp true [13,21,28] [] 0 0 (by decide)) u78 78) u93 93),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1307,(zp false [6,9] [46] 0 1 (by decide)),Z1307,Z1307⟩,⟨(R u45 Z2312 45),(R (R (zp false [6,23,27] [] 0 0 (by decide)) u88 88) u92 92),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(zb 25 4 (by decide))⟩,⟨⟨Z565,(R (R (zp true [19,21,61] [] 0 0 (by decide)) u62 62) u126 126),Z565,Z565⟩,⟨Z1422,(zp false [17,20] [46] 0 1 (by decide)),Z1422,Z1422⟩,⟨Z2575,(R (zp false [15,20,54] [] 0 0 (by decide)) u16 16),Z2575,Z2575⟩,(zb 47 5 (by decide))⟩,⟨⟨Z931,(zp true [25,41,59] [] 0 0 (by decide)),Z931,Z931⟩,⟨Z1617,(R (zp false [24,27] [40] 1 0 (by decide)) u92 92),Z1617,Z1617⟩,⟨Z2942,(zp false [18,29,51] [] 0 0 (by decide)),Z2942,Z2942⟩,(zp true [14,25] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(R (R (zp true [11,21,61] [] 0 0 (by decide)) u62 62) u126 126),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨Z1130,(zp false [20] [40,46] 1 0 (by decide)),Z1130,Z1130⟩,⟨Z2202,(zp false [5,17,29] [] 0 0 (by decide)),Z2202,Z2202⟩,(zb 2 5 (by decide))⟩,⟨⟨(R u23 Z320 23),(R (R (zp true [13,31,47] [] 0 0 (by decide)) u78 78) u112 112),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1323,(zp false [6,33] [46] 0 1 (by decide)),Z1323,Z1323⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (R (zp false [9,15,27] [] 0 0 (by decide)) u16 16) u92 92),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,(zb 29 3 (by decide))⟩,⟨⟨bk45.1.1.1.1.1,(R (zp true [19,31,35] [] 0 0 (by decide)) u100 100),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨Z1471,(zp false [18,20] [40] 1 0 (by decide)),Z1471,Z1471⟩,⟨Z2652,(R (R (zp false [15,27,29] [] 0 0 (by decide)) u16 16) u92 92),Z2652,Z2652⟩,(m.conC 3 (by decide))⟩,⟨⟨Z989,(R (R (R (zp true [26,37,61] [] 0 0 (by decide)) u62 62) u102 102) u126 126),Z989,Z989⟩,⟨(R Z1646 u16 16),(zp false [29,30] [46] 0 1 (by decide)),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨Z2996,(zp false [20,29,30] [] 0 0 (by decide)),Z2996,Z2996⟩,(zp true [21,59] [32] 0 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zp true [11,31,41] [] 0 0 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨(R u23 Z1154 23),(R (zp false [3,27] [46] 0 1 (by decide)) u92 92),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨bk107.1.2.2.2.1.1,(R (zp false [5,23,24] [] 0 0 (by decide)) u88 88),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,(zb 11 5 (by decide))⟩,⟨⟨bk65.2.2.2.2.2.2,(R (zp true [14,19,28] [] 0 0 (by decide)) u93 93),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨(R Z1354 u92 92),(zp false [9,24] [40] 1 0 (by decide)),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨bk113.1.1.1.2.1,(R (zp false [9,23,29] [] 0 0 (by decide)) u88 88),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(zb 35 1 (by decide))⟩,⟨⟨Z772,(zp true [19,41,59] [] 0 0 (by decide)),Z772,Z772⟩,⟨Z1536,(zp false [18,54] [40] 1 0 (by decide)),Z1536,Z1536⟩,⟨bk113.2.2.1.1.2.2,(zp false [17,20,29] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩,(zb 62 0 (by decide))⟩,⟨⟨Z1005,(R (R (R (R (zp true [28,37,61] [] 0 0 (by decide)) u62 62) u93 93) u102 102) u126 126),Z1005,Z1005⟩,⟨Z1754,(zp false [33,53] [46] 0 1 (by decide)),Z1754,Z1754⟩,⟨bk107.2.2.2.2.2.1,(R (R (zp false [23,27,57] [] 0 0 (by decide)) u88 88) u92 92),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩,(R (R (R (zp true [28,61] [32] 0 1 (by decide)) u62 62) u93 93) u126 126)⟩⟩,⟨⟨⟨Z161,(R (R (zp true [11,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z161,Z161⟩,⟨(R (R Z1227 u8 8) u56 56),(zp false [5,17] [46] 0 1 (by decide)),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨bk43.2.1.1.2.2.2,(zp false [5,29,57] [] 0 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,(zb 17 4 (by decide))⟩,⟨⟨(R Z508 u78 78),(R (zp true [14,28,62] [] 0 0 (by decide)) u93 93),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1403,(R (zp false [15,18] [46] 0 1 (by decide)) u16 16),Z1403,Z1403⟩,⟨bk49.1.2.2.2.1,(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,(zb 42 0 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (R (R (zp true [21,37,61] [] 0 0 (by decide)) u62 62) u102 102) u126 126),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨(R u23 Z1580 23),(zp false [20,54] [46] 0 1 (by decide)),(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R (R Z2785 u102 102) u126 126),(zp false [17,29,53] [] 0 0 (by decide)),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩,(R (R (zp true [11,61] [32] 0 1 (by decide)) u62 62) u126 126)⟩,⟨⟨Z1067,(R (zp true [31,41,47] [] 0 0 (by decide)) u112 112),Z1067,Z1067⟩,⟨Z1861,(zp false [3,6,29] [] 0 0 (by decide)),Z1861,Z1861⟩,⟨(R (R Z3104 u92 92) u128 128),(R (zp false [27,29,33] [] 0 0 (by decide)) u92 92),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩,(R (R (zp true [41,61] [32] 0 1 (by decide)) u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zp true [11,19,25] [] 0 0 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z1108,(R (R (zp true [38,47,62] [] 0 0 (by decide)) u103 103) u112 112),Z1108,Z1108⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [3,29,53] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,(R u64 (zu 63 0 [59,47,31] (by decide)) 64)⟩,⟨⟨bk65.2.1.2.2.2.2,(R (R (R (zp true [13,21,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1311,(zp false [6,18] [40] 1 0 (by decide)),Z1311,Z1311⟩,⟨bk109.1.2.1.2.2.2,(zp false [6,24,54] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(zb 26 4 (by decide))⟩,⟨⟨(R Z587 u16 16),(zp true [19,25,59] [] 0 0 (by decide)),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1426,(R (zp false [17,27] [46] 0 1 (by decide)) u92 92),Z1426,Z1426⟩,⟨bk113.2.1.2.1.2.2,(R (R (zp false [15,23,29] [] 0 0 (by decide)) u16 16) u88 88),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,(zb 48 4 (by decide))⟩,⟨⟨Z936,(R (zp true [25,47,62] [] 0 0 (by decide)) u112 112),Z936,Z936⟩,⟨(R Z1623 u87 87),(zp false [24,54] [40] 1 0 (by decide)),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨Z2970,(R (zp false [20,23,24] [] 0 0 (by decide)) u88 88),Z2970,Z2970⟩,(R (zp true [14,47] [16] 1 0 (by decide)) u112 112)⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(R (zp true [11,25,38] [] 0 0 (by decide)) u103 103),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z1140,(zp false [3,9] [40] 1 0 (by decide)),Z1140,Z1140⟩,⟨bk43.1.2.2.2.1.2,(R (zp false [5,18,23] [] 0 0 (by decide)) u88 88),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,(zb 3 5 (by decide))⟩,⟨⟨(R u72 Z380 72),(R (R (zp true [13,37,59] [] 0 0 (by decide)) u78 78) u102 102),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1327,(zp false [6,54] [40] 1 0 (by decide)),Z1327,Z1327⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [9,17,24] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,(zb 31 1 (by decide))⟩,⟨⟨bk109.1.1.1.1.2,(zp true [19,31,59] [] 0 0 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1489,(zp false [18,24] [40] 1 0 (by decide)),Z1489,Z1489⟩,⟨(R u120 Z2661 120),(R (R (zp false [15,27,57] [] 0 0 (by decide)) u16 16) u92 92),(R u120 Z2661 120),(R u120 Z2661 120)⟩,(zb 57 2 (by decide))⟩,⟨⟨Z993,(R (zp true [26,47,59] [] 0 0 (by decide)) u112 112),Z993,Z993⟩,⟨(R (R Z1675 u88 88) u128 128),(zp false [29,53] [40] 1 0 (by decide)),(R (R Z1675 u88 88) u128 128),(R (R Z1675 u88 88) u128 128)⟩,⟨bk43.2.2.2.2.1.2,(zp false [20,29,54] [] 0 0 (by decide)),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩,(R (zp true [25,35] [32] 0 1 (by decide)) u100 100)⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(R (R (zp true [11,35,47] [] 0 0 (by decide)) u100 100) u112 112),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨(R u23 Z1158 23),(zp false [3,30] [46] 0 1 (by decide)),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨bk107.2.1.1.1.2.2,(R (zp false [5,23,33] [] 0 0 (by decide)) u88 88),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,(zb 13 4 (by decide))⟩,⟨⟨Z472,(zp true [14,19,62] [] 0 0 (by decide)),Z472,Z472⟩,⟨(R Z1359 u92 92),(zp false [9,29] [40] 1 0 (by decide)),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨bk113.1.1.2.1.2.2,(zp false [9,24,57] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(zb 37 2 (by decide))⟩,⟨⟨Z776,(R (R (zp true [19,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z776,Z776⟩,⟨Z1556,(R (zp false [20,23] [46] 0 1 (by decide)) u88 88),Z1556,Z1556⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [17,23,29] [] 0 0 (by decide)) u88 88),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩,(zb 62 3 (by decide))⟩,⟨⟨Z1009,(R (R (zp true [28,47,59] [] 0 0 (by decide)) u93 93) u112 112),Z1009,Z1009⟩,⟨(R (R Z1779 u100 100) u102 102),(zp false [51,53] [46] 0 1 (by decide)),(R (R Z1779 u100 100) u102 102),(R (R Z1779 u100 100) u102 102)⟩,⟨(R u64 Z3063 64),(R (zp false [23,29,53] [] 0 0 (by decide)) u88 88),(R u64 Z3063 64),(R u64 Z3063 64)⟩,(R (R (zp true [31,61] [16] 1 0 (by decide)) u62 62) u126 126)⟩⟩,⟨⟨⟨(R Z167 u8 8),(R (R (R (zp true [13,14,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1275,(R (zp false [5,23] [46] 0 1 (by decide)) u88 88),Z1275,Z1275⟩,⟨bk107.2.1.2.1.1,(R (R (zp false [6,15,23] [] 0 0 (by decide)) u16 16) u88 88),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,(zb 18 3 (by decide))⟩,⟨⟨bk43.1.1.1.1.1,(zp true [14,31,62] [] 0 0 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨(R Z1409 u92 92),(R (R (zp false [15,27] [40] 0 0 (by decide)) u16 16) u92 92),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨bk49.1.2.2.2.2.1,(R (R (zp false [15,18,27] [] 0 0 (by decide)) u16 16) u92 92),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,(zb 42 4 (by decide))⟩,⟨⟨Z905,(R (R (zp true [21,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z905,Z905⟩,⟨Z1584,(R (zp false [23,24] [46] 0 1 (by decide)) u88 88),Z1584,Z1584⟩,⟨(R u120 Z2818 120),(R (zp false [18,20,23] [] 0 0 (by decide)) u88 88),(R u120 Z2818 120),(R u120 Z2818 120)⟩,(R (zp true [13,25] [32] 0 1 (by decide)) u78 78)⟩,⟨⟨(R Z1091 u87 87),(R (R (zp true [31,59,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨bk45.1.2.1.1.2.1,(R (zp false [3,15,29] [] 0 0 (by decide)) u16 16),bk45.1.2.1.1.2.1,bk45.1.2.1.1.2.1⟩,⟨bk109.2.2.2.2.2.1,(R (zp false [27,29,57] [] 0 0 (by decide)) u92 92),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩,(R (R (zp true [59,61] [32] 0 1 (by decide)) u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zp true [11,19,41] [] 0 0 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z1112,(R (R (R (zp true [41,47,61] [] 0 0 (by decide)) u62 62) u112 112) u126 126),Z1112,Z1112⟩,⟨Z2175,(R (zp false [5,9,23] [] 0 0 (by decide)) u88 88),Z2175,Z2175⟩,(m.conC 2 (by decide))⟩,⟨⟨Z267,(R (R (R (zp true [13,25,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z267,Z267⟩,⟨Z1315,(R (zp false [6,23] [46] 0 1 (by decide)) u88 88),Z1315,Z1315⟩,⟨(R u109 Z2328 109),(zp false [6,29,51] [] 0 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(zb 27 3 (by decide))⟩,⟨⟨Z602,(R (zp true [19,26,37] [] 0 0 (by decide)) u102 102),Z602,Z602⟩,⟨Z1430,(zp false [17,51] [40] 0 0 (by decide)),Z1430,Z1430⟩,⟨bk113.2.1.1.2.2.2,(R (R (zp false [15,23,53] [] 0 0 (by decide)) u16 16) u88 88),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,(zb 51 3 (by decide))⟩,⟨⟨Z971,(R (R (zp true [26,28,35] [] 0 0 (by decide)) u93 93) u100 100),Z971,Z971⟩,⟨Z1627,(R (zp false [27,30] [46] 0 1 (by decide)) u92 92),Z1627,Z1627⟩,⟨Z2982,(R (zp false [20,23,33] [] 0 0 (by decide)) u88 88),Z2982,Z2982⟩,(zp true [14,62] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(R (zp true [11,26,28] [] 0 0 (by decide)) u93 93),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨(R Z1144 u88 88),(zp false [3,18] [40] 1 0 (by decide)),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨bk43.2.1.1.1.2.2,(R (zp false [5,20,27] [] 0 0 (by decide)) u92 92),bk43.2.1.1.1.2.2,bk43.2.1.1.1.2.2⟩,(zb 5 5 (by decide))⟩,⟨⟨(R u104 (R u72 Z386 72) 104),(R (R (R (R (zp true [13,38,61] [] 0 0 (by decide)) u62 62) u78 78) u103 103) u126 126),(R u104 (R u72 Z386 72) 104),(R u104 (R u72 Z386 72) 104)⟩,⟨Z1340,(R (zp false [9,15] [40] 1 0 (by decide)) u16 16),Z1340,Z1340⟩,⟨bk49.1.1.1.2.1,(zp false [9,18,20] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,(m.conC 11 (by decide))⟩,⟨⟨(R Z695 u16 16),(R (zp true [19,35,59] [] 0 0 (by decide)) u100 100),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1520,(zp false [18,29] [46] 0 1 (by decide)),Z1520,Z1520⟩,⟨Z2669,(R (zp false [15,29,54] [] 0 0 (by decide)) u16 16),Z2669,Z2669⟩,(m.conC 2 (by decide))⟩,⟨⟨Z997,(R (R (zp true [26,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z997,Z997⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp false [29,57] [40] 1 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk43.2.2.1.2.2.1,(zp false [20,30,54] [] 0 0 (by decide)),bk43.2.2.1.2.2.1,bk43.2.2.1.2.2.1⟩,(R (zp true [26,28] [16] 1 0 (by decide)) u93 93)⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(R (R (R (zp true [11,37,61] [] 0 0 (by decide)) u62 62) u102 102) u126 126),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨(R u23 Z1162 23),(zp false [3,53] [40] 1 0 (by decide)),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨(R u107 Z2241 107),(R (zp false [5,23,57] [] 0 0 (by decide)) u88 88),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(zb 14 2 (by decide))⟩,⟨⟨Z483,(R (zp true [14,26,28] [] 0 0 (by decide)) u93 93),Z483,Z483⟩,⟨Z1364,(zp false [9,51] [40] 1 0 (by decide)),Z1364,Z1364⟩,⟨bk113.1.1.2.2.2.2,(zp false [9,29,53] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,(zb 38 4 (by decide))⟩,⟨⟨(R u72 Z820 72),(zp true [21,26,59] [] 0 0 (by decide)),(R u72 Z820 72),(R u72 Z820 72)⟩,⟨Z1572,(zp false [20,29] [40] 1 0 (by decide)),Z1572,Z1572⟩,⟨Z2731,(R (zp false [17,24,27] [] 0 0 (by decide)) u92 92),Z2731,Z2731⟩,(zp true [11,19] [32] 0 0 (by decide))⟩,⟨⟨Z1031,(R (R (R (zp true [28,61,62] [] 0 0 (by decide)) u62 62) u93 93) u126 126),Z1031,Z1031⟩,⟨Z1784,(zp false [53,54] [40] 1 0 (by decide)),Z1784,Z1784⟩,⟨(R u64 Z3070 64),(R (zp false [24,27,29] [] 0 0 (by decide)) u92 92),(R u64 Z3070 64),(R u64 Z3070 64)⟩,(R (R (R (zp true [35,61] [32] 0 1 (by decide)) u62 62) u100 100) u126 126)⟩⟩,⟨⟨⟨Z181,(R (zp true [13,19,31] [] 0 0 (by decide)) u78 78),Z181,Z181⟩,⟨Z1283,(zp false [5,29] [46] 0 1 (by decide)),Z1283,Z1283⟩,⟨bk45.2.1.1.1.1,(zp false [6,17,29] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,(zb 23 1 (by decide))⟩,⟨⟨bk107.1.1.1.1.2.1,(R (R (zp true [14,38,47] [] 0 0 (by decide)) u103 103) u112 112),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1414,(R (zp false [15,30] [46] 0 1 (by decide)) u16 16),Z1414,Z1414⟩,⟨bk113.1.2.1.2.2.2,(R (R (zp false [15,20,23] [] 0 0 (by decide)) u16 16) u88 88),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,(zb 44 2 (by decide))⟩,⟨⟨Z920,(R (zp true [25,26,47] [] 0 0 (by decide)) u112 112),Z920,Z920⟩,⟨Z1588,(R (zp false [23,29] [46] 0 1 (by decide)) u88 88),Z1588,Z1588⟩,⟨(R u120 (R u104 Z2872 104) 120),(R (zp false [18,23,51] [] 0 0 (by decide)) u88 88),(R u120 (R u104 Z2872 104) 120),(R u120 (R u104 Z2872 104) 120)⟩,(R (R (zp true [13,28] [32] 0 1 (by decide)) u78 78) u93 93)⟩,⟨⟨Z1096,(R (R (R (zp true [35,59,61] [] 0 0 (by decide)) u62 62) u100 100) u126 126),Z1096,Z1096⟩,⟨(R Z1965 u40 40),(R (zp false [3,18,27] [] 0 0 (by decide)) u92 92),(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨Z3248,(zp false [29,33,54] [] 0 0 (by decide)),Z3248,Z3248⟩,(R (R (zp true [61,62] [32] 0 1 (by decide)) u62 62) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(R (zp true [11,13,31] [] 0 0 (by decide)) u78 78),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨Z1101,(R (R (R (R (zp true [37,47,61] [] 0 0 (by decide)) u62 62) u102 102) u112 112) u126 126),Z1101,Z1101⟩,⟨(R Z2021 u40 40),(R (R (zp false [3,23,27] [] 0 0 (by decide)) u88 88) u92 92),(R Z2021 u40 40),(R Z2021 u40 40)⟩,(R (zl 62 1 [63,60,58,46,30] (by decide)) u128 128)⟩,⟨⟨bk1.2.2.1.1.2.1,(R (R (R (zp true [13,19,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),bk1.2.2.1.1.2.1,bk1.2.2.1.1.2.1⟩,⟨Z1304,(zp false [5,54] [46] 0 1 (by decide)),Z1304,Z1304⟩,⟨bk45.1.2.1.2.2.1,(zp false [6,20,29] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,(zb 24 3 (by decide))⟩,⟨⟨bk107.1.1.1.2.2.1,(R (zp true [14,47,62] [] 0 0 (by decide)) u112 112),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1419,(zp false [17,18] [40] 1 0 (by decide)),Z1419,Z1419⟩,⟨bk113.2.1.1.1.1,(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,(zb 47 3 (by decide))⟩,⟨⟨Z926,(R (R (R (zp true [25,37,61] [] 0 0 (by decide)) u62 62) u102 102) u126 126),Z926,Z926⟩,⟨Z1604,(R (zp false [23,54] [40] 1 0 (by decide)) u88 88),Z1604,Z1604⟩,⟨bk113.2.2.2.1.2.1,(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩,(R (R (R (zp true [13,61] [32] 0 1 (by decide)) u62 62) u78 78) u126 126)⟩⟩,⟨⟨⟨(R u65 Z34 65),(zp true [11,21,41] [] 0 0 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1127,(R (zp true [47,59,62] [] 0 0 (by decide)) u112 112),Z1127,Z1127⟩,⟨Z2197,(R (zp false [5,15,53] [] 0 0 (by decide)) u16 16),Z2197,Z2197⟩,(m.conC 5 (by decide))⟩,⟨⟨(R u72 Z285 72),(R (R (R (zp true [13,28,47] [] 0 0 (by decide)) u78 78) u93 93) u112 112),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1320,(zp false [6,29] [46] 0 1 (by decide)),Z1320,Z1320⟩,⟨bk45.2.1.2.1.2.2,(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,(zb 28 2 (by decide))⟩,⟨⟨(R Z615 u92 92),(R (R (zp true [19,28,47] [] 0 0 (by decide)) u93 93) u112 112),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1435,(zp false [17,54] [40] 1 0 (by decide)),Z1435,Z1435⟩,⟨(R Z2649 u56 56),(R (zp false [15,24,30] [] 0 0 (by decide)) u16 16),(R Z2649 u56 56),(R Z2649 u56 56)⟩,(zb 53 3 (by decide))⟩,⟨⟨(R Z985 u87 87),(R (zp true [26,28,62] [] 0 0 (by decide)) u93 93),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u64 Z1638 64),(R (zp false [27,54] [40] 1 0 (by decide)) u92 92),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R Z2993 u126 126),(R (zp false [20,27,29] [] 0 0 (by decide)) u92 92),(R Z2993 u126 126),(R Z2993 u126 126)⟩,(R (R (zp true [19,61] [16] 1 0 (by decide)) u62 62) u126 126)⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(R (R (zp true [11,28,35] [] 0 0 (by decide)) u93 93) u100 100),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨(R u23 Z1151 23),(R (zp false [3,23] [46] 0 1 (by decide)) u88 88),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨bk107.1.2.2.2.2.2,(zp false [5,20,53] [] 0 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,(zb 11 0 (by decide))⟩,⟨⟨(R u104 (R u72 Z397 72) 104),(R (R (zp true [13,47,62] [] 0 0 (by decide)) u78 78) u112 112),(R u104 (R u72 Z397 72) 104),(R u104 (R u72 Z397 72) 104)⟩,⟨Z1351,(zp false [9,20] [46] 0 1 (by decide)),Z1351,Z1351⟩,⟨bk49.1.1.2.2.2.1,(zp false [9,20,30] [] 0 0 (by decide)),bk49.1.1.2.2.2.1,bk49.1.1.2.2.2.1⟩,(zb 33 4 (by decide))⟩,⟨⟨(R Z749 u16 16),(R (R (zp true [19,38,47] [] 0 0 (by decide)) u103 103) u112 112),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1527,(zp false [18,51] [46] 0 1 (by decide)),Z1527,Z1527⟩,⟨bk49.2.1.2.2.2.2,(zp false [17,18,29] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩,(m.conC 0 (by decide))⟩,⟨⟨Z1002,(R (R (R (zp true [28,31,61] [] 0 0 (by decide)) u62 62) u93 93) u126 126),Z1002,Z1002⟩,⟨Z1742,(zp false [30,54] [46] 0 1 (by decide)),Z1742,Z1742⟩,⟨bk107.2.2.2.1.1,(R (R (zp false [23,27,33] [] 0 0 (by decide)) u88 88) u92 92),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩,(zp true [26,62] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨Z139,(R (R (zp true [11,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z139,Z139⟩,⟨(R u23 Z1202 23),(zp false [5,6] [46] 0 1 (by decide)),(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨bk43.2.1.2.2.2.1,(zp false [5,29,51] [] 0 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,(zb 17 1 (by decide))⟩,⟨⟨Z501,(R (R (zp true [14,28,47] [] 0 0 (by decide)) u93 93) u112 112),Z501,Z501⟩,⟨Z1385,(zp false [9,57] [46] 0 1 (by decide)),Z1385,Z1385⟩,⟨bk49.1.2.2.1.1,(R (R (zp false [15,17,27] [] 0 0 (by decide)) u16 16) u92 92),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,(zb 41 3 (by decide))⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (R (R (zp true [21,35,61] [] 0 0 (by decide)) u62 62) u100 100) u126 126),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R u23 Z1577 23),(zp false [20,51] [40] 1 0 (by decide)),(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R (R Z2760 u56 56) u62 62),(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩,(R (zp true [11,47] [16] 1 0 (by decide)) u112 112)⟩,⟨⟨(R (R Z1041 u88 88) u92 92),(R (zp true [31,37,59] [] 0 0 (by decide)) u102 102),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1853,(zp false [3,5,20] [] 0 0 (by decide)),Z1853,Z1853⟩,⟨(R (R Z3101 u92 92) u128 128),(zp false [24,29,54] [] 0 0 (by decide)),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩,(R (R (R (zp true [38,61] [32] 0 1 (by decide)) u62 62) u103 103) u126 126)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(R (zp true [11,14,28] [] 0 0 (by decide)) u93 93),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z1105,(R (R (zp true [38,41,47] [] 0 0 (by decide)) u103 103) u112 112),Z1105,Z1105⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(R (zp false [3,27,51] [] 0 0 (by decide)) u92 92),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,(R u64 (zu 63 0 [62,59,47] (by decide)) 64)⟩,⟨⟨bk65.2.2.1.2.2.1,(R (R (zp true [13,21,37] [] 0 0 (by decide)) u78 78) u102 102),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1308,(R (zp false [6,15] [46] 0 1 (by decide)) u16 16),Z1308,Z1308⟩,⟨bk109.1.2.2.2.1,(R (zp false [6,23,29] [] 0 0 (by decide)) u88 88),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,(zb 26 0 (by decide))⟩,⟨⟨Z573,(R (zp true [19,25,35] [] 0 0 (by decide)) u100 100),Z573,Z573⟩,⟨Z1423,(R (zp false [17,23] [46] 0 1 (by decide)) u88 88),Z1423,Z1423⟩,⟨bk49.2.1.2.1.2.1,(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,(zb 48 0 (by decide))⟩,⟨⟨Z932,(R (R (zp true [25,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z932,Z932⟩,⟨(R (R Z1619 u87 87) u93 93),(zp false [24,33] [40] 1 0 (by decide)),(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨Z2946,(zp false [18,29,53] [] 0 0 (by decide)),Z2946,Z2946⟩,(R (zp true [14,28] [16] 1 0 (by decide)) u93 93)⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zp true [11,25,26] [] 0 0 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z1131,(zp false [3,5] [46] 0 1 (by decide)),Z1131,Z1131⟩,⟨Z2203,(zp false [5,17,30] [] 0 0 (by decide)),Z2203,Z2203⟩,(zb 3 0 (by decide))⟩,⟨⟨(R u72 Z328 72),(R (R (R (zp true [13,31,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1324,(zp false [6,51] [40] 1 0 (by decide)),Z1324,Z1324⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [9,15,29] [] 0 0 (by decide)) u16 16),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(zb 29 4 (by decide))⟩,⟨⟨bk45.1.1.1.1.2.1,(R (zp true [19,31,37] [] 0 0 (by decide)) u102 102),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨Z1477,(zp false [18,20] [46] 0 1 (by decide)),Z1477,Z1477⟩,⟨(R Z2653 u56 56),(R (R (zp false [15,27,30] [] 0 0 (by decide)) u16 16) u92 92),(R Z2653 u56 56),(R Z2653 u56 56)⟩,(m.conC 9 (by decide))⟩,⟨⟨Z990,(R (R (zp true [26,38,47] [] 0 0 (by decide)) u103 103) u112 112),Z990,Z990⟩,⟨Z1654,(zp false [29,33] [40] 1 0 (by decide)),Z1654,Z1654⟩,⟨(R Z2997 u126 126),(zp false [20,29,33] [] 0 0 (by decide)),(R Z2997 u126 126),(R Z2997 u126 126)⟩,(R (R (zp true [21,61] [16] 1 0 (by decide)) u62 62) u126 126)⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(R (zp true [11,31,47] [] 0 0 (by decide)) u112 112),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨(R u23 Z1155 23),(zp false [3,29] [40] 1 0 (by decide)),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨bk107.1.2.2.1.2.1,(R (R (zp false [5,23,27] [] 0 0 (by decide)) u88 88) u92 92),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,(zb 13 0 (by decide))⟩,⟨⟨bk65.2.2.2.2.1.2,(R (zp true [14,19,37] [] 0 0 (by decide)) u102 102),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R Z1355 u92 92),(zp false [9,24] [46] 0 1 (by decide)),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨bk113.1.1.1.2.2.1,(R (zp false [9,24,27] [] 0 0 (by decide)) u92 92),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(zb 35 2 (by decide))⟩,⟨⟨Z773,(R (R (zp true [19,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z773,Z773⟩,⟨Z1540,(zp false [18,54] [46] 0 1 (by decide)),Z1540,Z1540⟩,⟨bk113.2.2.1.1.2.1,(zp false [17,20,30] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩,(m.conC 6 (by decide))⟩,⟨⟨Z1006,(R (R (R (R (zp true [28,38,61] [] 0 0 (by decide)) u62 62) u93 93) u103 103) u126 126),Z1006,Z1006⟩,⟨Z1755,(zp false [33,54] [40] 1 0 (by decide)),Z1755,Z1755⟩,⟨bk107.2.2.1.2.2.1,(R (zp false [23,29,30] [] 0 0 (by decide)) u88 88),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩,(R (zp true [31,47] [16] 1 0 (by decide)) u112 112)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R (zp true [11,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1254,(zp false [5,18] [46] 0 1 (by decide)),Z1254,Z1254⟩,⟨bk43.2.1.1.2.2.1,(zp false [5,30,53] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,(zb 17 5 (by decide))⟩,⟨⟨(R Z510 u78 78),(zp true [14,31,41] [] 0 0 (by decide)),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1404,(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),Z1404,Z1404⟩,⟨bk49.1.2.2.1.2.2,(R (zp false [15,17,57] [] 0 0 (by decide)) u16 16),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,(zb 42 1 (by decide))⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (R (R (zp true [21,38,61] [] 0 0 (by decide)) u62 62) u103 103) u126 126),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R u23 Z1581 23),(zp false [20,57] [40] 1 0 (by decide)),(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨Z2787,(zp false [17,29,54] [] 0 0 (by decide)),Z2787,Z2787⟩,(R (zp true [13,14] [32] 0 1 (by decide)) u78 78)⟩,⟨⟨Z1078,(R (R (zp true [31,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1078,Z1078⟩,⟨(R Z1862 u40 40),(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨Z3105,(R (zp false [27,29,51] [] 0 0 (by decide)) u92 92),Z3105,Z3105⟩,(R (R (R (zp true [47,61] [16] 1 0 (by decide)) u62 62) u112 112) u126 126)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zp true [11,19,31] [] 0 0 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z1109,(R (R (R (zp true [38,59,61] [] 0 0 (by decide)) u62 62) u103 103) u126 126),Z1109,Z1109⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [3,29,54] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,(zb 0 0 (by decide))⟩,⟨⟨bk65.2.2.1.1.1,(R (zp true [13,25,26] [] 0 0 (by decide)) u78 78),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1312,(zp false [6,18] [46] 0 1 (by decide)),Z1312,Z1312⟩,⟨bk109.1.2.2.1.1,(R (zp false [6,27,29] [] 0 0 (by decide)) u92 92),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(zb 27 0 (by decide))⟩,⟨⟨(R Z588 u16 16),(R (R (zp true [19,25,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1427,(zp false [17,29] [46] 0 1 (by decide)),Z1427,Z1427⟩,⟨bk113.2.1.2.1.1,(R (R (zp false [15,23,30] [] 0 0 (by decide)) u16 16) u88 88),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,(zb 51 0 (by decide))⟩,⟨⟨(R u23 Z941 23),(R (R (zp true [25,59,61] [] 0 0 (by decide)) u62 62) u126 126),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨(R (R Z1624 u87 87) u93 93),(zp false [24,57] [40] 1 0 (by decide)),(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨(R Z2971 u62 62),(R (R (zp false [20,23,27] [] 0 0 (by decide)) u88 88) u92 92),(R Z2971 u62 62),(R Z2971 u62 62)⟩,(R (zp true [14,47] [32] 0 1 (by decide)) u112 112)⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zp true [11,25,41] [] 0 0 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z1141,(R (zp false [3,15] [40] 1 0 (by decide)) u16 16),Z1141,Z1141⟩,⟨bk43.2.1.1.1.1,(zp false [5,18,29] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,(zb 5 1 (by decide))⟩,⟨⟨(R u72 Z381 72),(R (R (R (R (zp true [13,37,61] [] 0 0 (by decide)) u62 62) u78 78) u102 102) u126 126),(R u72 Z381 72),(R u72 Z381 72)⟩,⟨Z1330,(zp false [6,54] [46] 0 1 (by decide)),Z1330,Z1330⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (zp false [9,17,27] [] 0 0 (by decide)) u92 92),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,(zb 31 2 (by decide))⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R (zp true [19,31,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1490,(R (zp false [18,27] [40] 1 0 (by decide)) u92 92),Z1490,Z1490⟩,⟨Z2663,(R (zp false [15,29,30] [] 0 0 (by decide)) u16 16),Z2663,Z2663⟩,(zb 57 3 (by decide))⟩,⟨⟨Z994,(R (R (R (zp true [26,47,61] [] 0 0 (by decide)) u62 62) u112 112) u126 126),Z994,Z994⟩,⟨(R (R (R Z1676 u88 88) u92 92) u128 128),(zp false [29,53] [46] 0 1 (by decide)),(R (R (R Z1676 u88 88) u92 92) u128 128),(R (R (R Z1676 u88 88) u92 92) u128 128)⟩,⟨bk43.2.2.2.1.2.1,(zp false [20,29,57] [] 0 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩,(R (R (zp true [25,61] [16] 1 0 (by decide)) u62 62) u126 126)⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(R (R (R (zp true [11,35,61] [] 0 0 (by decide)) u62 62) u100 100) u126 126),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨(R u23 Z1159 23),(zp false [3,33] [40] 1 0 (by decide)),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨bk107.2.1.1.2.1.1,(R (zp false [5,23,51] [] 0 0 (by decide)) u88 88),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,(zb 13 5 (by decide))⟩,⟨⟨Z475,(R (R (zp true [14,21,61] [] 0 0 (by decide)) u62 62) u126 126),Z475,Z475⟩,⟨Z1360,(zp false [9,29] [46] 0 1 (by decide)),Z1360,Z1360⟩,⟨bk113.1.1.2.2.1,(R (zp false [9,27,29] [] 0 0 (by decide)) u92 92),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(zb 37 3 (by decide))⟩,⟨⟨(R u72 Z808 72),(R (R (zp true [19,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R u72 Z808 72),(R u72 Z808 72)⟩,⟨(R (R (R Z1568 u78 78) u93 93) u126 126),(zp false [20,24] [40] 1 0 (by decide)),(R (R (R Z1568 u78 78) u93 93) u126 126),(R (R (R Z1568 u78 78) u93 93) u126 126)⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [17,23,30] [] 0 0 (by decide)) u88 88),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩,(zb 62 4 (by decide))⟩,⟨⟨Z1018,(R (R (R (R (zp true [28,47,61] [] 0 0 (by decide)) u62 62) u93 93) u112 112) u126 126),Z1018,Z1018⟩,⟨(R (R Z1780 u100 100) u102 102),(zp false [51,54] [40] 1 0 (by decide)),(R (R Z1780 u100 100) u102 102),(R (R Z1780 u100 100) u102 102)⟩,⟨(R u64 Z3064 64),(R (zp false [23,29,54] [] 0 0 (by decide)) u88 88),(R u64 Z3064 64),(R u64 Z3064 64)⟩,(R (R (zp true [31,61] [32] 0 1 (by decide)) u62 62) u126 126)⟩⟩,⟨⟨⟨(R u72 Z172 72),(R (zp true [13,19,25] [] 0 0 (by decide)) u78 78),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1276,(zp false [5,24] [46] 0 1 (by decide)),Z1276,Z1276⟩,⟨bk107.2.2.1.1.1,(R (R (zp false [6,15,27] [] 0 0 (by decide)) u16 16) u92 92),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,(zb 20 0 (by decide))⟩,⟨⟨bk43.1.1.1.1.2.2,(R (R (R (zp true [14,35,61] [] 0 0 (by decide)) u62 62) u100 100) u126 126),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R Z1410 u92 92),(R (R (zp false [15,27] [40] 1 0 (by decide)) u16 16) u92 92),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨bk49.1.2.1.1.2.2,(R (zp false [15,18,29] [] 0 0 (by decide)) u16 16),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,(zb 42 5 (by decide))⟩,⟨⟨Z906,(R (R (R (zp true [21,47,61] [] 0 0 (by decide)) u62 62) u112 112) u126 126),Z906,Z906⟩,⟨Z1585,(R (R (zp false [23,27] [40] 1 0 (by decide)) u88 88) u92 92),Z1585,Z1585⟩,⟨(R (R Z2839 u87 87) u103 103),(zp false [18,20,29] [] 0 0 (by decide)),(R (R Z2839 u87 87) u103 103),(R (R Z2839 u87 87) u103 103)⟩,(R (zp true [13,26] [16] 1 0 (by decide)) u78 78)⟩,⟨⟨(R Z1093 u93 93),(R (R (zp true [31,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨bk45.1.2.1.1.1,(R (zp false [3,15,33] [] 0 0 (by decide)) u16 16),bk45.1.2.1.1.1,bk45.1.2.1.1.1⟩,⟨(R (R Z3153 u93 93) u126 126),(zp false [29,30,53] [] 0 0 (by decide)),(R (R Z3153 u93 93) u126 126),(R (R Z3153 u93 93) u126 126)⟩,(zp true [59,62] [16] 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(R (zp true [11,19,47] [] 0 0 (by decide)) u112 112),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z1113,(R (zp true [41,47,62] [] 0 0 (by decide)) u112 112),Z1113,Z1113⟩,⟨Z2176,(zp false [5,9,29] [] 0 0 (by decide)),Z2176,Z2176⟩,(zb 0 3 (by decide))⟩,⟨⟨(R Z268 u8 8),(R (R (zp true [13,26,37] [] 0 0 (by decide)) u78 78) u102 102),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1316,(zp false [6,24] [40] 1 0 (by decide)),Z1316,Z1316⟩,⟨bk45.2.2.1.1.2.1,(zp false [6,29,53] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,(zb 27 4 (by decide))⟩,⟨⟨Z606,(zp true [19,26,41] [] 0 0 (by decide)),Z606,Z606⟩,⟨Z1431,(zp false [17,51] [40] 1 0 (by decide)),Z1431,Z1431⟩,⟨bk113.2.1.1.1.2.1,(R (R (zp false [15,23,54] [] 0 0 (by decide)) u16 16) u88 88),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,(zb 51 4 (by decide))⟩,⟨⟨Z972,(R (R (zp true [26,28,38] [] 0 0 (by decide)) u93 93) u103 103),Z972,Z972⟩,⟨Z1630,(R (zp false [27,33] [40] 1 0 (by decide)) u92 92),Z1630,Z1630⟩,⟨Z2986,(R (zp false [20,23,51] [] 0 0 (by decide)) u88 88),Z2986,Z2986⟩,(zp true [19,25] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zp true [11,26,41] [] 0 0 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨(R Z1145 u88 88),(zp false [3,18] [46] 0 1 (by decide)),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨bk43.1.2.1.2.2.1,(zp false [5,20,29] [] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,(zb 9 0 (by decide))⟩,⟨⟨(R u104 (R u72 Z388 72) 104),(R (R (zp true [13,41,47] [] 0 0 (by decide)) u78 78) u112 112),(R u104 (R u72 Z388 72) 104),(R u104 (R u72 Z388 72) 104)⟩,⟨Z1341,(zp false [9,17] [40] 1 0 (by decide)),Z1341,Z1341⟩,⟨bk49.1.1.1.2.2.1,(zp false [9,18,24] [] 0 0 (by decide)),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,(zb 33 0 (by decide))⟩,⟨⟨Z724,(R (R (R (zp true [19,35,61] [] 0 0 (by decide)) u62 62) u100 100) u126 126),Z724,Z724⟩,⟨Z1521,(zp false [18,30] [40] 1 0 (by decide)),Z1521,Z1521⟩,⟨(R u120 Z2672 120),(R (zp false [15,29,57] [] 0 0 (by decide)) u16 16),(R u120 Z2672 120),(R u120 Z2672 120)⟩,(zb 59 0 (by decide))⟩,⟨⟨Z998,(R (R (zp true [28,31,35] [] 0 0 (by decide)) u93 93) u100 100),Z998,Z998⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp false [30,33] [46] 0 1 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk107.2.2.2.2.1.1,(zp false [20,30,57] [] 0 0 (by decide)),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩,(zp true [26,41] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(R (R (zp true [11,38,47] [] 0 0 (by decide)) u103 103) u112 112),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨(R u23 Z1164 23),(zp false [3,53] [46] 0 1 (by decide)),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨bk43.2.1.2.1.2.2,(R (zp false [5,27,29] [] 0 0 (by decide)) u92 92),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,(zb 14 3 (by decide))⟩,⟨⟨Z488,(R (zp true [14,26,47] [] 0 0 (by decide)) u112 112),Z488,Z488⟩,⟨Z1375,(zp false [9,53] [40] 1 0 (by decide)),Z1375,Z1375⟩,⟨bk113.1.2.1.1.2.2,(zp false [9,29,57] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,(zb 38 5 (by decide))⟩,⟨⟨(R (R Z826 u78 78) u112 112),(R (R (zp true [21,26,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z826 u78 78) u112 112),(R (R Z826 u78 78) u112 112)⟩,⟨Z1573,(zp false [20,29] [46] 0 1 (by decide)),Z1573,Z1573⟩,⟨Z2734,(zp false [17,24,29] [] 0 0 (by decide)),Z2734,Z2734⟩,(zp true [11,26] [32] 0 1 (by decide))⟩,⟨⟨(R (R Z1036 u88 88) u92 92),(R (R (zp true [31,35,47] [] 0 0 (by decide)) u100 100) u112 112),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨bk43.1.1.2.1.2.2,(zp false [53,54] [46] 0 1 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨Z3076,(R (zp false [24,27,30] [] 0 0 (by decide)) u92 92),Z3076,Z3076⟩,(R (zp true [35,62] [32] 0 1 (by decide)) u100 100)⟩⟩,⟨⟨⟨(R u72 Z184 72),(R (R (zp true [13,19,37] [] 0 0 (by decide)) u78 78) u102 102),(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1284,(zp false [5,30] [40] 1 0 (by decide)),Z1284,Z1284⟩,⟨bk45.1.2.2.1.2.2,(R (zp false [6,18,23] [] 0 0 (by decide)) u88 88),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,(zb 23 2 (by decide))⟩,⟨⟨bk107.1.1.1.1.2.2,(R (zp true [14,41,47] [] 0 0 (by decide)) u112 112),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1415,(R (zp false [15,51] [46] 0 1 (by decide)) u16 16),Z1415,Z1415⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [15,20,24] [] 0 0 (by decide)) u16 16),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,(m.conC 4 (by decide))⟩,⟨⟨Z921,(R (R (zp true [25,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z921,Z921⟩,⟨(R u23 Z1589 23),(R (zp false [23,30] [46] 0 1 (by decide)) u88 88),(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u120 (R u104 Z2878 104) 120),(R (zp false [18,23,54] [] 0 0 (by decide)) u88 88),(R u120 (R u104 Z2878 104) 120),(R u120 (R u104 Z2878 104) 120)⟩,(R (zp true [13,41] [32] 0 1 (by decide)) u78 78)⟩,⟨⟨Z1097,(R (zp true [35,59,62] [] 0 0 (by decide)) u100 100),Z1097,Z1097⟩,⟨Z2008,(zp false [3,18,29] [] 0 0 (by decide)),Z2008,Z2008⟩,⟨Z3250,(zp false [29,51,53] [] 0 0 (by decide)),Z3250,Z3250⟩,(R (zp true [11,13,19] [] 0 0 (by decide)) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.2.2.1,(R (zp true [11,13,41] [] 0 0 (by decide)) u78 78),bk1.1.1.2.2.2.1,bk1.1.1.2.2.2.1⟩,⟨Z1102,(R (R (R (zp true [37,59,61] [] 0 0 (by decide)) u62 62) u102 102) u126 126),Z1102,Z1102⟩,⟨Z2022,(R (zp false [3,23,29] [] 0 0 (by decide)) u88 88),Z2022,Z2022⟩,(R (zl 62 1 [63,60,54,46,30] (by decide)) u128 128)⟩,⟨⟨bk1.2.2.1.1.2.2,(R (zp true [13,19,62] [] 0 0 (by decide)) u78 78),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨(R Z1305 u93 93),(zp false [5,57] [46] 0 1 (by decide)),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨bk45.1.2.1.2.1,(zp false [6,20,30] [] 0 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,(zb 24 4 (by decide))⟩,⟨⟨bk107.1.1.1.2.2.2,(R (R (zp true [14,59,61] [] 0 0 (by decide)) u62 62) u126 126),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1420,(zp false [17,18] [46] 0 1 (by decide)),Z1420,Z1420⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,(zb 47 4 (by decide))⟩,⟨⟨Z927,(R (R (zp true [25,38,47] [] 0 0 (by decide)) u103 103) u112 112),Z927,Z927⟩,⟨Z1605,(R (zp false [23,54] [46] 0 1 (by decide)) u88 88),Z1605,Z1605⟩,⟨bk113.2.2.2.2.1.2,(zp false [18,29,30] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩,(R (zp true [13,62] [32] 0 1 (by decide)) u78 78)⟩⟩,⟨⟨⟨Z35,(R (zp true [11,21,47] [] 0 0 (by decide)) u112 112),Z35,Z35⟩,⟨Z1128,(R (R (R (zp true [47,61,62] [] 0 0 (by decide)) u62 62) u112 112) u126 126),Z1128,Z1128⟩,⟨Z2200,(zp false [5,17,20] [] 0 0 (by decide)),Z2200,Z2200⟩,(m.conC 10 (by decide))⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R (R (R (R (zp true [13,28,61] [] 0 0 (by decide)) u62 62) u78 78) u93 93) u126 126),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1321,(zp false [6,30] [40] 1 0 (by decide)),Z1321,Z1321⟩,⟨bk45.2.1.2.1.1,(R (R (zp false [9,15,23] [] 0 0 (by decide)) u16 16) u88 88),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩,(zb 28 4 (by decide))⟩,⟨⟨(R Z616 u92 92),(R (R (R (zp true [19,28,61] [] 0 0 (by decide)) u62 62) u93 93) u126 126),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1437,(zp false [17,54] [46] 0 1 (by decide)),Z1437,Z1437⟩,⟨(R Z2650 u56 56),(R (zp false [15,24,54] [] 0 0 (by decide)) u16 16),(R Z2650 u56 56),(R Z2650 u56 56)⟩,(zb 53 4 (by decide))⟩,⟨⟨Z986,(R (R (zp true [26,31,61] [] 0 0 (by decide)) u62 62) u126 126),Z986,Z986⟩,⟨(R u64 Z1640 64),(R (zp false [27,54] [46] 0 1 (by decide)) u92 92),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R Z2994 u126 126),(R (zp false [20,27,30] [] 0 0 (by decide)) u92 92),(R Z2994 u126 126),(R Z2994 u126 126)⟩,(R (R (zp true [19,61] [32] 0 1 (by decide)) u62 62) u126 126)⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(R (R (zp true [11,28,47] [] 0 0 (by decide)) u93 93) u112 112),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨(R u23 Z1152 23),(zp false [3,24] [40] 1 0 (by decide)),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨bk107.1.2.2.2.1.2,(zp false [5,20,54] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,(zb 11 1 (by decide))⟩,⟨⟨(R (R u72 Z400 72) u88 88),(R (R (R (zp true [13,59,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R (R u72 Z400 72) u88 88),(R (R u72 Z400 72) u88 88)⟩,⟨Z1352,(R (zp false [9,23] [40] 1 0 (by decide)) u88 88),Z1352,Z1352⟩,⟨bk49.1.2.1.1.2.1,(R (zp false [9,23,24] [] 0 0 (by decide)) u88 88),bk49.1.2.1.1.2.1,bk49.1.2.1.1.2.1⟩,(zb 33 5 (by decide))⟩,⟨⟨Z750,(R (R (R (zp true [19,38,61] [] 0 0 (by decide)) u62 62) u103 103) u126 126),Z750,Z750⟩,⟨Z1531,(zp false [18,53] [40] 1 0 (by decide)),Z1531,Z1531⟩,⟨bk49.2.2.1.2.1,(zp false [17,18,51] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩,(m.conC 1 (by decide))⟩,⟨⟨Z1003,(R (zp true [28,31,62] [] 0 0 (by decide)) u93 93),Z1003,Z1003⟩,⟨Z1743,(zp false [33,51] [40] 1 0 (by decide)),Z1743,Z1743⟩,⟨bk107.2.2.1.2.2.2,(R (R (zp false [23,27,51] [] 0 0 (by decide)) u88 88) u92 92),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩,(R (zp true [28,41] [32] 0 1 (by decide)) u93 93)⟩⟩,⟨⟨⟨Z141,(R (R (R (zp true [11,47,61] [] 0 0 (by decide)) u62 62) u112 112) u126 126),Z141,Z141⟩,⟨(R u23 Z1203 23),(zp false [5,9] [46] 0 1 (by decide)),(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨bk43.2.1.2.2.2.2,(zp false [5,29,53] [] 0 0 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,(zb 17 2 (by decide))⟩,⟨⟨(R Z506 u78 78),(R (zp true [14,28,59] [] 0 0 (by decide)) u93 93),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1397,(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),Z1397,Z1397⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [15,17,29] [] 0 0 (by decide)) u16 16),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,(zb 41 4 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (zp true [21,37,41] [] 0 0 (by decide)) u102 102),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1578,(zp false [20,53] [40] 1 0 (by decide)),Z1578,Z1578⟩,⟨(R u120 Z2764 120),(zp false [17,29,33] [] 0 0 (by decide)),(R u120 Z2764 120),(R u120 Z2764 120)⟩,(R (zp true [11,47] [32] 0 1 (by decide)) u112 112)⟩,⟨⟨Z1042,(R (R (R (zp true [31,37,61] [] 0 0 (by decide)) u62 62) u102 102) u126 126),Z1042,Z1042⟩,⟨(R Z1858 u40 40),(R (zp false [3,5,23] [] 0 0 (by decide)) u88 88),(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨(R Z3102 u92 92),(zp false [24,29,57] [] 0 0 (by decide)),(R Z3102 u92 92),(R Z3102 u92 92)⟩,(R (zp true [41,47] [32] 0 1 (by decide)) u112 112)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(R (zp true [11,14,47] [] 0 0 (by decide)) u112 112),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z1106,(R (R (R (zp true [38,41,61] [] 0 0 (by decide)) u62 62) u103 103) u126 126),Z1106,Z1106⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [3,29,33] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,(R u64 (zu 63 0 [62,59,31] (by decide)) 64)⟩,⟨⟨bk65.2.2.1.2.2.2,(R (R (zp true [13,21,47] [] 0 0 (by decide)) u78 78) u112 112),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1309,(zp false [6,17] [40] 1 0 (by decide)),Z1309,Z1309⟩,⟨bk109.2.1.1.1.1,(R (zp false [6,23,54] [] 0 0 (by decide)) u88 88),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,(zb 26 1 (by decide))⟩,⟨⟨Z579,(zp true [19,25,41] [] 0 0 (by decide)),Z579,Z579⟩,⟨Z1424,(zp false [17,24] [40] 1 0 (by decide)),Z1424,Z1424⟩,⟨bk49.2.1.1.2.2.2,(R (R (zp false [15,23,24] [] 0 0 (by decide)) u16 16) u88 88),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,(zb 48 1 (by decide))⟩,⟨⟨Z933,(R (zp true [25,47,59] [] 0 0 (by decide)) u112 112),Z933,Z933⟩,⟨(R (R Z1620 u87 87) u93 93),(zp false [24,51] [40] 1 0 (by decide)),(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨Z2962,(zp false [18,29,54] [] 0 0 (by decide)),Z2962,Z2962⟩,(R (zp true [14,35] [32] 0 1 (by decide)) u100 100)⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(R (zp true [11,25,35] [] 0 0 (by decide)) u100 100),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z1138,(zp false [3,6] [40] 1 0 (by decide)),Z1138,Z1138⟩,⟨Z2204,(zp false [5,17,53] [] 0 0 (by decide)),Z2204,Z2204⟩,(zb 3 2 (by decide))⟩,⟨⟨(R u72 Z331 72),(R (R (R (R (zp true [13,35,61] [] 0 0 (by decide)) u62 62) u78 78) u100 100) u126 126),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1325,(zp false [6,51] [46] 0 1 (by decide)),Z1325,Z1325⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp false [9,15,30] [] 0 0 (by decide)) u16 16),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(m.conC 5 (by decide))⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [19,31,41] [] 0 0 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1487,(R (zp false [18,23] [40] 1 0 (by decide)) u88 88),Z1487,Z1487⟩,⟨(R Z2654 u56 56),(R (R (zp false [15,27,51] [] 0 0 (by decide)) u16 16) u92 92),(R Z2654 u56 56),(R Z2654 u56 56)⟩,(zb 57 0 (by decide))⟩,⟨⟨Z991,(R (R (R (zp true [26,38,61] [] 0 0 (by decide)) u62 62) u103 103) u126 126),Z991,Z991⟩,⟨(R (R (R Z1673 u88 88) u92 92) u128 128),(zp false [29,51] [40] 1 0 (by decide)),(R (R (R Z1673 u88 88) u92 92) u128 128),(R (R (R Z1673 u88 88) u92 92) u128 128)⟩,⟨(R Z2998 u126 126),(zp false [20,29,51] [] 0 0 (by decide)),(R Z2998 u126 126),(R Z2998 u126 126)⟩,(R (R (zp true [21,61] [32] 0 1 (by decide)) u62 62) u126 126)⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zp true [11,31,59] [] 0 0 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨(R u23 Z1156 23),(zp false [3,29] [46] 0 1 (by decide)),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨bk107.1.2.2.1.2.2,(R (zp false [5,23,29] [] 0 0 (by decide)) u88 88),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,(zb 13 1 (by decide))⟩,⟨⟨Z459,(R (zp true [14,19,47] [] 0 0 (by decide)) u112 112),Z459,Z459⟩,⟨(R Z1356 u92 92),(R (zp false [9,27] [40] 1 0 (by decide)) u92 92),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨bk113.1.1.1.2.2.2,(zp false [9,24,29] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(zb 35 3 (by decide))⟩,⟨⟨Z774,(R (R (R (zp true [19,47,61] [] 0 0 (by decide)) u62 62) u112 112) u126 126),Z774,Z774⟩,⟨(R Z1541 u62 62),(zp false [18,57] [40] 1 0 (by decide)),(R Z1541 u62 62),(R Z1541 u62 62)⟩,⟨bk113.2.2.1.1.1,(zp false [17,20,53] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩,(zb 62 1 (by decide))⟩,⟨⟨Z1007,(R (R (zp true [28,41,47] [] 0 0 (by decide)) u93 93) u112 112),Z1007,Z1007⟩,⟨Z1756,(zp false [33,57] [40] 1 0 (by decide)),Z1756,Z1756⟩,⟨Z3047,(R (zp false [23,29,33] [] 0 0 (by decide)) u88 88),Z3047,Z3047⟩,(R (zp true [31,47] [32] 0 1 (by decide)) u112 112)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1255,(zp false [5,20] [40] 1 0 (by decide)),Z1255,Z1255⟩,⟨bk43.2.2.1.1.1,(zp false [6,9,24] [] 0 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,(zb 18 0 (by decide))⟩,⟨⟨(R Z511 u78 78),(R (zp true [14,31,47] [] 0 0 (by decide)) u112 112),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R Z1407 u92 92),(R (zp false [15,20] [46] 0 1 (by decide)) u16 16),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨bk49.1.2.2.1.2.1,(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,(zb 42 2 (by decide))⟩,⟨⟨Z883,(R (zp true [21,41,47] [] 0 0 (by decide)) u112 112),Z883,Z883⟩,⟨Z1582,(zp false [20,57] [46] 0 1 (by decide)),Z1582,Z1582⟩,⟨(R u23 Z2807 23),(zp false [17,29,57] [] 0 0 (by decide)),(R u23 Z2807 23),(R u23 Z2807 23)⟩,(R (zp true [13,19] [16] 1 0 (by decide)) u78 78)⟩,⟨⟨(R (R Z1089 u87 87) u93 93),(R (zp true [31,47,59] [] 0 0 (by decide)) u112 112),(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨(R Z1863 u40 40),(R (R (zp false [3,15,23] [] 0 0 (by decide)) u16 16) u88 88),(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨bk45.2.2.2.2.1.2,(R (zp false [27,29,53] [] 0 0 (by decide)) u92 92),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩,(R (R (R (zp true [47,61] [32] 0 1 (by decide)) u62 62) u112 112) u126 126)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(R (zp true [11,19,35] [] 0 0 (by decide)) u100 100),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z1110,(R (zp true [38,59,62] [] 0 0 (by decide)) u103 103),Z1110,Z1110⟩,⟨Z2155,(zp false [5,6,29] [] 0 0 (by decide)),Z2155,Z2155⟩,(m.conC 0 (by decide))⟩,⟨⟨Z244,(R (zp true [13,25,31] [] 0 0 (by decide)) u78 78),Z244,Z244⟩,⟨Z1313,(zp false [6,20] [40] 1 0 (by decide)),Z1313,Z1313⟩,⟨bk109.1.2.1.2.2.1,(zp false [6,29,30] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(zb 27 1 (by decide))⟩,⟨⟨(R Z590 u16 16),(R (zp true [19,26,28] [] 0 0 (by decide)) u93 93),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1428,(zp false [17,30] [46] 0 1 (by decide)),Z1428,Z1428⟩,⟨bk113.2.1.1.2.1,(R (R (zp false [15,23,33] [] 0 0 (by decide)) u16 16) u88 88),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩,(zb 51 1 (by decide))⟩,⟨⟨Z960,(R (R (zp true [25,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z960,Z960⟩,⟨Z1625,(R (zp false [27,29] [40] 1 0 (by decide)) u92 92),Z1625,Z1625⟩,⟨Z2975,(R (zp false [20,23,29] [] 0 0 (by decide)) u88 88),Z2975,Z2975⟩,(R (R (zp true [14,61] [16] 1 0 (by decide)) u62 62) u126 126)⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(R (zp true [11,25,47] [] 0 0 (by decide)) u112 112),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨(R Z1142 u88 88),(zp false [3,17] [40] 1 0 (by decide)),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨bk43.1.2.2.2.1.1,(R (zp false [5,20,23] [] 0 0 (by decide)) u88 88),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,(zb 5 2 (by decide))⟩,⟨⟨(R u104 (R u72 Z383 72) 104),(R (R (zp true [13,37,62] [] 0 0 (by decide)) u78 78) u102 102),(R u104 (R u72 Z383 72) 104),(R u104 (R u72 Z383 72) 104)⟩,⟨Z1338,(zp false [6,57] [40] 1 0 (by decide)),Z1338,Z1338⟩,⟨(R (R Z2457 u16 16) u40 40),(zp false [9,17,29] [] 0 0 (by decide)),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,(zb 31 4 (by decide))⟩,⟨⟨Z688,(R (R (zp true [19,35,37] [] 0 0 (by decide)) u100 100) u102 102),Z688,Z688⟩,⟨Z1492,(R (zp false [18,27] [46] 0 1 (by decide)) u92 92),Z1492,Z1492⟩,⟨(R u120 Z2665 120),(R (zp false [15,29,51] [] 0 0 (by decide)) u16 16),(R u120 Z2665 120),(R u120 Z2665 120)⟩,(zb 57 4 (by decide))⟩,⟨⟨Z995,(R (zp true [26,47,62] [] 0 0 (by decide)) u112 112),Z995,Z995⟩,⟨(R (R (R Z1677 u88 88) u92 92) u128 128),(zp false [29,54] [40] 1 0 (by decide)),(R (R (R Z1677 u88 88) u92 92) u128 128),(R (R (R Z1677 u88 88) u92 92) u128 128)⟩,⟨bk43.2.2.1.2.2.2,(zp false [20,30,51] [] 0 0 (by decide)),bk43.2.2.1.2.2.2,bk43.2.2.1.2.2.2⟩,(R (R (zp true [25,61] [32] 0 1 (by decide)) u62 62) u126 126)⟩⟩,⟨⟨⟨Z113,(R (zp true [11,37,41] [] 0 0 (by decide)) u102 102),Z113,Z113⟩,⟨(R u23 Z1160 23),(zp false [3,51] [40] 1 0 (by decide)),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨bk107.2.1.1.1.2.1,(R (zp false [5,23,53] [] 0 0 (by decide)) u88 88),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,(zb 14 0 (by decide))⟩,⟨⟨Z478,(R (zp true [14,25,47] [] 0 0 (by decide)) u112 112),Z478,Z478⟩,⟨Z1361,(zp false [9,30] [40] 1 0 (by decide)),Z1361,Z1361⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [9,27,57] [] 0 0 (by decide)) u92 92),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(zb 38 0 (by decide))⟩,⟨⟨Z809,(R (R (zp true [21,25,61] [] 0 0 (by decide)) u62 62) u126 126),Z809,Z809⟩,⟨(R (R (R Z1569 u78 78) u93 93) u126 126),(R (zp false [20,27] [40] 1 0 (by decide)) u92 92),(R (R (R Z1569 u78 78) u93 93) u126 126),(R (R (R Z1569 u78 78) u93 93) u126 126)⟩,⟨bk113.2.1.2.2.2.2,(R (zp false [17,23,51] [] 0 0 (by decide)) u88 88),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩,(R (zp true [11,13] [32] 0 1 (by decide)) u78 78)⟩,⟨⟨Z1019,(R (R (zp true [28,47,62] [] 0 0 (by decide)) u93 93) u112 112),Z1019,Z1019⟩,⟨(R Z1781 u100 100),(zp false [51,54] [46] 0 1 (by decide)),(R Z1781 u100 100),(R Z1781 u100 100)⟩,⟨(R u64 Z3065 64),(R (zp false [23,29,57] [] 0 0 (by decide)) u88 88),(R u64 Z3065 64),(R u64 Z3065 64)⟩,(zp true [31,62] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨(R u72 Z178 72),(R (zp true [13,19,26] [] 0 0 (by decide)) u78 78),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1278,(R (zp false [5,27] [46] 0 1 (by decide)) u92 92),Z1278,Z1278⟩,⟨bk45.1.2.2.2.2.1,(R (zp false [6,15,29] [] 0 0 (by decide)) u16 16),bk45.1.2.2.2.2.1,bk45.1.2.2.2.2.1⟩,(zb 20 2 (by decide))⟩,⟨⟨bk43.1.1.1.2.2.1,(R (R (zp true [14,37,47] [] 0 0 (by decide)) u102 102) u112 112),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R Z1411 u92 92),(R (R (zp false [15,27] [46] 0 1 (by decide)) u16 16) u92 92),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨bk113.1.2.2.1.1,(R (zp false [15,18,30] [] 0 0 (by decide)) u16 16),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,(zb 44 0 (by decide))⟩,⟨⟨Z907,(R (R (zp true [21,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z907,Z907⟩,⟨(R u23 Z1586 23),(R (R (zp false [23,27] [46] 0 1 (by decide)) u88 88) u92 92),(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R u120 Z2867 120),(R (R (zp false [18,23,27] [] 0 0 (by decide)) u88 88) u92 92),(R u120 Z2867 120),(R u120 Z2867 120)⟩,(R (zp true [13,26] [32] 0 1 (by decide)) u78 78)⟩,⟨⟨(R (R Z1094 u87 87) u93 93),(R (R (R (zp true [35,41,61] [] 0 0 (by decide)) u62 62) u100 100) u126 126),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨(R (R Z1939 u102 102) u103 103),(zp false [3,17,29] [] 0 0 (by decide)),(R (R Z1939 u102 102) u103 103),(R (R Z1939 u102 102) u103 103)⟩,⟨Z3211,(zp false [29,33,51] [] 0 0 (by decide)),Z3211,Z3211⟩,(zp true [59,62] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(R (R (zp true [11,19,61] [] 0 0 (by decide)) u62 62) u126 126),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z1114,(R (R (zp true [41,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1114,Z1114⟩,⟨Z2177,(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),Z2177,Z2177⟩,(m.conC 3 (by decide))⟩,⟨⟨(R Z270 u8 8),(R (zp true [13,26,41] [] 0 0 (by decide)) u78 78),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1317,(R (zp false [6,27] [40] 1 0 (by decide)) u92 92),Z1317,Z1317⟩,⟨bk45.2.2.1.1.1,(zp false [6,29,54] [] 0 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,(zb 27 5 (by decide))⟩,⟨⟨(R Z612 u92 92),(R (zp true [19,26,47] [] 0 0 (by decide)) u112 112),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1432,(zp false [17,51] [46] 0 1 (by decide)),Z1432,Z1432⟩,⟨Z2626,(R (R (zp false [15,23,57] [] 0 0 (by decide)) u16 16) u88 88),Z2626,Z2626⟩,(zb 51 5 (by decide))⟩,⟨⟨Z982,(R (R (zp true [26,28,47] [] 0 0 (by decide)) u93 93) u112 112),Z982,Z982⟩,⟨(R u64 Z1632 64),(R (zp false [27,51] [40] 1 0 (by decide)) u92 92),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨Z2987,(R (zp false [20,23,53] [] 0 0 (by decide)) u88 88),Z2987,Z2987⟩,(zp true [19,31] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(R (zp true [11,26,47] [] 0 0 (by decide)) u112 112),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨(R Z1147 u88 88),(zp false [3,20] [40] 1 0 (by decide)),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨bk43.2.1.1.2.1.2,(zp false [5,20,30] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,(zb 9 1 (by decide))⟩,⟨⟨(R u72 Z390 72),(R (R (R (zp true [13,41,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R u72 Z390 72),(R u72 Z390 72)⟩,⟨Z1342,(zp false [9,18] [40] 1 0 (by decide)),Z1342,Z1342⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [9,20,23] [] 0 0 (by decide)) u88 88),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,(zb 33 1 (by decide))⟩,⟨⟨(R Z746 u16 16),(R (zp true [19,37,41] [] 0 0 (by decide)) u102 102),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1522,(zp false [18,30] [46] 0 1 (by decide)),Z1522,Z1522⟩,⟨(R Z2678 u100 100),(R (zp false [15,30,54] [] 0 0 (by decide)) u16 16),(R Z2678 u100 100),(R Z2678 u100 100)⟩,(zb 59 2 (by decide))⟩,⟨⟨Z999,(R (R (zp true [28,31,37] [] 0 0 (by decide)) u93 93) u102 102),Z999,Z999⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp false [30,53] [40] 1 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk107.2.2.2.2.1.2,(R (R (zp false [23,24,27] [] 0 0 (by decide)) u88 88) u92 92),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩,(R (zp true [26,47] [32] 0 1 (by decide)) u112 112)⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(R (R (R (zp true [11,38,61] [] 0 0 (by decide)) u62 62) u103 103) u126 126),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨(R u23 Z1166 23),(zp false [3,54] [40] 1 0 (by decide)),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨bk43.2.1.2.1.2.1,(R (zp false [5,27,53] [] 0 0 (by decide)) u92 92),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,(zb 14 4 (by decide))⟩,⟨⟨Z489,(R (R (zp true [14,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z489,Z489⟩,⟨Z1381,(zp false [9,53] [46] 0 1 (by decide)),Z1381,Z1381⟩,⟨(R u113 Z2521 113),(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(zb 41 0 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (R (zp true [21,28,47] [] 0 0 (by decide)) u93 93) u112 112),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R u23 Z1574 23),(zp false [20,30] [46] 0 1 (by decide)),(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨(R (R Z2756 u56 56) u62 62),(zp false [17,24,57] [] 0 0 (by decide)),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩,(zp true [11,31] [16] 1 0 (by decide))⟩,⟨⟨(R (R Z1037 u88 88) u92 92),(R (zp true [31,35,59] [] 0 0 (by decide)) u100 100),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R (R Z1833 u100 100) u103 103),(zp false [53,57] [40] 1 0 (by decide)),(R (R Z1833 u100 100) u103 103),(R (R Z1833 u100 100) u103 103)⟩,⟨Z3092,(R (zp false [24,27,54] [] 0 0 (by decide)) u92 92),Z3092,Z3092⟩,(R (R (R (zp true [37,61] [16] 1 0 (by decide)) u62 62) u102 102) u126 126)⟩⟩,⟨⟨⟨(R Z191 u100 100),(R (zp true [13,19,41] [] 0 0 (by decide)) u78 78),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1290,(zp false [5,30] [46] 0 1 (by decide)),Z1290,Z1290⟩,⟨bk45.2.1.1.2.2.1,(R (zp false [6,18,27] [] 0 0 (by decide)) u92 92),bk45.2.1.1.2.2.1,bk45.2.1.1.2.2.1⟩,(zb 23 3 (by decide))⟩,⟨⟨bk107.1.1.2.1.1,(R (R (zp true [14,41,61] [] 0 0 (by decide)) u62 62) u126 126),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1416,(R (zp false [15,53] [46] 0 1 (by decide)) u16 16),Z1416,Z1416⟩,⟨bk113.1.2.2.2.2.1,(R (R (zp false [15,20,27] [] 0 0 (by decide)) u16 16) u92 92),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,(zb 47 0 (by decide))⟩,⟨⟨Z922,(R (R (R (zp true [25,28,61] [] 0 0 (by decide)) u62 62) u93 93) u126 126),Z922,Z922⟩,⟨(R u23 Z1590 23),(R (zp false [23,51] [46] 0 1 (by decide)) u88 88),(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (zp false [18,24,27] [] 0 0 (by decide)) u92 92),(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩,(R (R (zp true [13,47] [16] 1 0 (by decide)) u78 78) u112 112)⟩,⟨⟨Z1098,(R (R (R (zp true [35,61,62] [] 0 0 (by decide)) u62 62) u100 100) u126 126),Z1098,Z1098⟩,⟨(R Z2017 u40 40),(zp false [3,18,51] [] 0 0 (by decide)),(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨Z3252,(zp false [29,51,54] [] 0 0 (by decide)),Z3252,Z3252⟩,(R (zp true [11,13,21] [] 0 0 (by decide)) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
