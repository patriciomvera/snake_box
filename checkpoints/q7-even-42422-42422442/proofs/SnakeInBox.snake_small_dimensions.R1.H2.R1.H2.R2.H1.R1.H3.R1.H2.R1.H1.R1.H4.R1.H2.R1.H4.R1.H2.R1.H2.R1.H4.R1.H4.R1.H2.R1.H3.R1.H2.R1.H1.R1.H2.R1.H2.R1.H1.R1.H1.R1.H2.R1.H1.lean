import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s35167 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506485) (lf 57349) (lf 57349)) (node (lf 10551960982613777367054) (lf 113259898847256) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 105565801316524) (lf 103365233860646) (lf 105565801316524) (lf 105565801316524)) (node (lf 106994141370981130044981282) (lf 90170691354660) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 79791760605864921497911300) (lf 3228009) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26940786663433) (lf 9150512888952648220702) (lf 26940786663433) (lf 26940786663433)) (node (lf 8412670170696942895236) (lf 666607514862911496) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 136904835899593) (lf 1098968476816900132) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 43432789811215) (lf 878294296917508126) (lf 43432789811215) (lf 43432789811215)) (node (lf 4228259883) (lf 12214288438) (lf 4228259883) (lf 4228259883)) (node (lf 1062962225558880396) (lf 1062937482385784844) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 134705544077493) (lf 103365502173226) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 117110136283269) (lf 86871082516496) (lf 117110136283269) (lf 117110136283269)) (node (lf 134702859460787) (lf 122606285062156) (lf 134702859460787) (lf 134702859460787)) (node (lf 1728663) (lf 1071934784022183950) (lf 1728663) (lf 1728663)) (lf 991297))) (node (node (node (lf 1597579) (lf 3350935) (lf 1597579) (lf 1597579)) (node (lf 88521290481808) (lf 11543085084) (lf 88521290481808) (lf 88521290481808)) (node (lf 4228341815) (lf 1044951123436044330) (lf 4228341815) (lf 4228341815)) (node (lf 7852597349) (lf 1062942981286101034) (lf 7852597349) (lf 7852597349))) (node (node (lf 7379382255801213173892) (lf 3473785) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 92919941079177) (lf 7084369471799921393704) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729796874309) (lf 846766899026231304) (lf 57729796874309) (lf 57729796874309)) (node (lf 16846250155) (lf 1071960076413943844) (lf 16846250155) (lf 16846250155))) (node (node (lf 927828394254614662) (lf 11275624488) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 7449600015) (lf 13422362682) (lf 7449600015) (lf 7449600015)) (node (lf 1071978770998018190) (lf 855760899175481356) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16577880247) (lf 129749620293680) (lf 16577880247) (lf 16577880247))) (node (node (lf 12282159251) (lf 9150503874056812068880) (lf 12282159251) (lf 12282159251)) (node (lf 65424767508531) (lf 765690007548936206) (lf 65424767508531) (lf 65424767508531)) (node (lf 16711885013) (lf 103364831641620) (lf 16711885013) (lf 16711885013)) (lf 3195149))) (node (node (node (lf 10000343173) (lf 3244363) (lf 10000343173) (lf 10000343173)) (node (lf 88255274378863047984037892) (lf 1117004865827602460) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1144019871287656606) (lf 130856849883184) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 16443547845) (lf 104464342564920) (lf 16443547845) (lf 16443547845))) (node (node (lf 11476787339) (lf 878288798419763216) (lf 11476787339) (lf 11476787339)) (node (lf 1053936882281627786) (lf 7527082324569524437036) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8560262138234951729288) (lf 1071931485487235080) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040943823) (lf 846774597621006374) (lf 16040943823) (lf 16040943823))) (node (node (lf 79724190736521) (lf 1335354) (lf 79724190736521) (lf 79724190736521)) (node (lf 1466419) (lf 116561655005256) (lf 1466419) (lf 1466419)) (node (lf 64327135043605) (lf 747685508603494414) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905708437720) (lf 855781789896474674) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 88520954929301) (lf 7822131139562495524888) (lf 88520954929301) (lf 88520954929301)) (node (lf 9076653868811560468630) (lf 122608164175892) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810643) (lf 846770198366470164) (lf 1810643) (lf 1810643)) (lf 3391773))) (node (node (node (lf 11208302727) (lf 3539285) (lf 11208302727) (lf 11208302727)) (node (lf 3691323431) (lf 9150395795362336374814) (lf 3691323431) (lf 3691323431)) (node (lf 1614019) (lf 122608700489796) (lf 1614019) (lf 1614019)) (node (lf 1908841) (lf 846768000416923684) (lf 1908841) (lf 1908841))) (node (node (lf 95117487743115) (lf 107212987154460) (lf 95117487743115) (lf 95117487743115)) (node (lf 103915460059301) (lf 100067638165556) (lf 103915460059301) (lf 103915460059301)) (node (lf 59928551710789) (lf 1098953083654373384) (lf 59928551710789) (lf 59928551710789)) (node (lf 16577880243) (lf 93462246850602) (lf 16577880243) (lf 16577880243))) (node (node (lf 46730922074131) (lf 16644333688) (lf 46730922074131) (lf 46730922074131)) (node (lf 1482805) (lf 1004380791356112904) (lf 1482805) (lf 1482805)) (node (lf 729111) (lf 7010510423617259749390) (lf 729111) (lf 729111)) (node (lf 2089087) (lf 134153036005432) (lf 2089087) (lf 2089087))) (node (node (lf 3959660571) (lf 7084360455804573614104) (lf 3959660571) (lf 3959660571)) (node (lf 35737953443865) (lf 950352990869733412) (lf 35737953443865) (lf 35737953443865)) (node (lf 6241820701) (lf 855787293226024980) (lf 6241820701) (lf 6241820701)) (lf 3326245)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424567) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 105014166282383) (lf 139648178307096) (lf 105014166282383) (lf 105014166282383)) (node (lf 105565801316524) (lf 116009885630506) (lf 105565801316524) (lf 105565801316524)) (node (lf 1876163) (lf 765703206855852070) (lf 1876163) (lf 1876163))) (node (node (lf 84122371432583) (lf 3195245) (lf 84122371432583) (lf 84122371432583)) (node (lf 57727112241161) (lf 139648580960286) (lf 57727112241161) (lf 57727112241161)) (node (lf 6912811079) (lf 8707529810309797806088) (lf 6912811079) (lf 6912811079)) (node (lf 16712016041) (lf 8707664933691781955620) (lf 16712016041) (lf 16712016041))) (node (node (lf 5301854223) (lf 864780749256523806) (lf 5301854223) (lf 5301854223)) (node (lf 3288653839) (lf 7822284278442500816950) (lf 3288653839) (lf 3288653839)) (node (lf 1695823) (lf 846766899294666764) (lf 1695823) (lf 1695823)) (node (lf 9150688575524852891828) (lf 1098981674580869162) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 954862087049461892) (lf 92368640737296) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 134702859460773) (lf 1004396184787566604) (lf 134702859460773) (lf 134702859460773)) (node (lf 2023623) (lf 1044938477173276686) (lf 2023623) (lf 2023623)) (lf 3252619))) (node (node (node (lf 1089541) (lf 3506497) (lf 1089541) (lf 1089541)) (node (lf 105563922038928) (lf 1116991671687872540) (lf 105563922038928) (lf 105563922038928)) (node (lf 8523341883) (lf 1098994318964588586) (lf 8523341883) (lf 8523341883)) (node (lf 7315693637) (lf 10737877040) (lf 7315693637) (lf 7315693637))) (node (node (lf 7379454317793767399556) (lf 3391869) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 92919873962120) (lf 1144006672785031208) (lf 92919873962120) (lf 92919873962120)) (node (lf 99135754527527676485877828) (lf 846767998537875464) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7315497005) (lf 9003074047650059616292) (lf 7315497005) (lf 7315497005))) (node (node (lf 44531361898509) (lf 107213926907948) (lf 44531361898509) (lf 44531361898509)) (node (lf 11142328850567259275278) (lf 1117009263874179130) (lf 11142328850567259275278) (lf 11142328850567259275278)) (node (lf 44535523123217) (lf 1044912086343680012) (lf 44535523123217) (lf 44535523123217)) (node (lf 9372063017957968363702) (lf 12617121840) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 6715326495144419672198) (lf 136349106503696) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 93696104730989123407855654) (lf 116008006582286) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16711884953) (lf 6567779561946705330196) (lf 16711884953) (lf 16711884953)) (lf 3408145))) (node (node (node (lf 11074117765) (lf 3359055) (lf 11074117765) (lf 11074117765)) (node (lf 125905692598437) (lf 1117009263874179100) (lf 125905692598437) (lf 125905692598437)) (node (lf 1581121) (lf 14161510456) (lf 1581121) (lf 1581121)) (node (lf 7449944167) (lf 134151156957240) (lf 7449944167) (lf 7449944167))) (node (node (lf 7453250302387237781643) (lf 878288798956634136) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 26941055131685) (lf 9150404810258172526636) (lf 26941055131685) (lf 26941055131685)) (node (lf 5302231115) (lf 74772159856648) (lf 5302231115) (lf 5302231115)) (node (lf 1144045712696983758) (lf 1044926379994841126) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 720655664502898824) (lf 12886237248) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 92484965266054652776169490) (lf 116561923440716) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 134705007239381) (lf 87970460139534) (lf 134705007239381) (lf 134705007239381)) (node (lf 2056315) (lf 1044938479589195826) (lf 2056315) (lf 2056315))) (node (node (lf 119307817394325) (lf 6715371531134182948888) (lf 119307817394325) (lf 119307817394325)) (node (lf 66524279136309) (lf 116009886548010) (lf 66524279136309) (lf 66524279136309)) (node (lf 1827019) (lf 81367618945044) (lf 1827019) (lf 1827019)) (lf 3522845))) (node (node (node (lf 13355835527) (lf 3490135) (lf 13355835527) (lf 13355835527)) (node (lf 127005875314855) (lf 9150404802561591132190) (lf 127005875314855) (lf 127005875314855)) (node (lf 46734412161093) (lf 5460866824533992112136) (lf 46734412161093) (lf 46734412161093)) (node (lf 13282128667113555558440) (lf 6567806592340562624548) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 112709673787525) (lf 98960543219740) (lf 112709673787525) (lf 112709673787525)) (node (lf 130304812884139) (lf 7822284277342989189172) (lf 130304812884139) (lf 130304812884139)) (node (lf 59928551661581) (lf 639588118269378572) (lf 59928551661581) (lf 59928551661581)) (node (lf 8121131093) (lf 1062942977795948586) (lf 8121131093) (lf 8121131093))) (node (node (lf 46730922074117) (lf 17047249022) (lf 46730922074117) (lf 46730922074117)) (node (lf 29140480991253) (lf 1004396184519131144) (lf 29140480991253) (lf 29140480991253)) (node (lf 974943) (lf 846770197963816974) (lf 974943) (lf 974943)) (node (lf 140204578889967) (lf 1062977062656868408) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 10671579275) (lf 9150395792063801491480) (lf 10671579275) (lf 10671579275)) (node (lf 94298575369917379513745432) (lf 122608164306980) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 14832804045) (lf 1071960075340202004) (lf 14832804045) (lf 14832804045)) (lf 3359023)))) (node (node (node (node (lf 1335429) (lf 3277113) (lf 1335429) (lf 1335429)) (node (lf 8191210140627843104918) (lf 10603446300) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 35738356244511) (lf 116009885696042) (lf 35738356244511) (lf 35738356244511)) (node (lf 1892547) (lf 1071947981517602854) (lf 1892547) (lf 1892547))) (node (node (lf 84122371432581) (lf 3482023) (lf 84122371432581) (lf 84122371432581)) (node (lf 31338833158153) (lf 7084360464600666636328) (lf 31338833158153) (lf 31338833158153)) (node (lf 13490512007) (lf 87970057486344) (lf 13490512007) (lf 13490512007)) (node (lf 1925227) (lf 1044925280483213348) (lf 1925227) (lf 1925227))) (node (node (lf 113809185431687) (lf 954870333990141982) (lf 113809185431687) (lf 113809185431687)) (node (lf 7449485327) (lf 112162400469046) (lf 7449485327) (lf 7449485327)) (node (lf 100948774286038799349235726) (lf 846767998806310924) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 8523817079) (lf 97860293378096) (lf 8523817079) (lf 8523817079))) (node (node (lf 3691192343) (lf 100065222246416) (lf 3691192343) (lf 3691192343)) (node (lf 1098981675319574692) (lf 1004407179904008204) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1777753) (lf 8560145012202737745934) (lf 1777753) (lf 1777753)) (lf 3326211))) (node (node (node (lf 4630585349) (lf 3195205) (lf 4630585349) (lf 4630585349)) (node (lf 417827) (lf 1144014369366392860) (lf 417827) (lf 417827)) (node (lf 69823216672799) (lf 14161510448) (lf 69823216672799) (lf 69823216672799)) (node (lf 6778560549) (lf 127554087092272) (lf 6778560549) (lf 6778560549))) (node (node (lf 2885787659) (lf 3539325) (lf 2885787659) (lf 2885787659)) (node (lf 127554691580040) (lf 112161460944936) (lf 127554691580040) (lf 127554691580040)) (node (lf 128106595147973) (lf 846770197561163784) (lf 128106595147973) (lf 128106595147973)) (node (lf 130307900154029) (lf 801731996492890150) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 26939175837705) (lf 954862087988478004) (lf 26939175837705) (lf 26939175837705)) (node (lf 4362477609) (lf 112163071557696) (lf 4362477609) (lf 4362477609)) (node (lf 1513254010118275088) (lf 103363488907276) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 8121131065) (lf 134153036005424) (lf 8121131065) (lf 8121131065))) (node (node (lf 31337759285257) (lf 819738698689249304) (lf 31337759285257) (lf 31337759285257)) (node (lf 105015642841255) (lf 116011094360078) (lf 105015642841255) (lf 105015642841255)) (node (lf 778267) (lf 8707601874500905631764) (lf 778267) (lf 778267)) (lf 3326229))) (node (node (node (lf 13221798021) (lf 3539279) (lf 13221798021) (lf 13221798021)) (node (lf 125906229502117) (lf 92369580261406) (lf 125906229502117) (lf 125906229502117)) (node (lf 1441187619047669808) (lf 122608298721342) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16577798375) (lf 127555966599272) (lf 16577798375) (lf 16577798375))) (node (node (lf 24740957921293) (lf 819744752580083736) (lf 24740957921293) (lf 24740957921293)) (node (lf 59926403964965) (lf 109962706092076) (lf 59926403964965) (lf 59926403964965)) (node (lf 15772262603) (lf 103363220471816) (lf 15772262603) (lf 15772262603)) (node (lf 15973843176) (lf 882808892198256678) (lf 15973843176) (lf 15973843176))) (node (node (lf 87970662170760) (lf 13423108168) (lf 87970662170760) (lf 87970662170760)) (node (lf 133602945179827) (lf 136353267253326) (lf 133602945179827) (lf 133602945179827)) (node (lf 134705007206549) (lf 1071944681774759950) (lf 134705007206549) (lf 134705007206549)) (node (lf 8255332411) (lf 8781505960878864318514) (lf 8255332411) (lf 8255332411))) (node (node (lf 7969714099905612644488) (lf 7527028270378879615000) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 66524279136297) (lf 14966587440) (lf 66524279136297) (lf 66524279136297)) (node (lf 2056403) (lf 1062930883168043028) (lf 2056403) (lf 2056403)) (lf 3473695))) (node (node (node (lf 1122313) (lf 3490139) (lf 1122313) (lf 1122313)) (node (lf 8486322021408760414342) (lf 10603675678) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 97926681115943859833552900) (lf 630578719991365640) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16712016103) (lf 8707628904894762926116) (lf 16712016103) (lf 16712016103))) (node (node (lf 7527046280383705464964) (lf 116561319460892) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 130303739076749) (lf 7822338320538517733428) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886871749) (lf 765699906978791436) (lf 130305886871749) (lf 130305886871749)) (node (lf 7852433461) (lf 7010564482205951082538) (lf 7852433461) (lf 7852433461))) (node (node (lf 83418980840614172431630340) (lf 756683904920027152) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 64325255864357) (lf 855758701561626632) (lf 64325255864357) (lf 64325255864357)) (node (lf 103367511432038938879508502) (lf 78069084061710) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 1148555360443678942) (lf 1044942878306795588) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1279072873654468628) (lf 9150404799263056248856) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 94300641436780481642561560) (lf 1071979317867429924) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 778271) (lf 9002866873271107174420) (lf 778271) (lf 778271)) (lf 3211569)))) (node (node (node (node (lf 1335431) (lf 3440955) (lf 1335431) (lf 1335431)) (node (lf 88521357598865) (lf 927833887449874460) (lf 88521357598865) (lf 88521357598865)) (node (lf 69823350956087) (lf 950363986388828202) (lf 69823350956087) (lf 69823350956087)) (node (lf 1990819) (lf 103365502828586) (lf 1990819) (lf 1990819))) (node (node (lf 110511187435657) (lf 3342709) (lf 110511187435657) (lf 110511187435657)) (node (lf 57728186064937) (lf 7822230227550390878248) (lf 57728186064937) (lf 57728186064937)) (node (lf 1646665) (lf 1098966279136378888) (lf 1646665) (lf 1646665)) (node (lf 15906726059) (lf 882808892064038948) (lf 15906726059) (lf 15906726059))) (node (node (lf 7600770206283894702214) (lf 810740302842593320) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 4228210703) (lf 136351656640566) (lf 4228210703) (lf 4228210703)) (node (lf 131405532684431) (lf 8707628891700623392780) (lf 131405532684431) (lf 131405532684431)) (node (lf 17114800375) (lf 1098976173398310960) (lf 17114800375) (lf 17114800375))) (node (node (lf 10671562903) (lf 105562780467216) (lf 10671562903) (lf 10671562903)) (node (lf 1499191) (lf 1071979316256817164) (lf 1499191) (lf 1499191)) (node (lf 8120901705) (lf 9003056021156922195982) (lf 8120901705) (lf 8120901705)) (lf 3178761))) (node (node (node (lf 2483200005) (lf 3342661) (lf 2483200005) (lf 2483200005)) (node (lf 1466531) (lf 954868679756480540) (lf 1466531) (lf 1466531)) (node (lf 140200686117023) (lf 122608700391472) (lf 140200686117023) (lf 140200686117023)) (node (lf 15638241445) (lf 97867272749106) (lf 15638241445) (lf 15638241445))) (node (node (lf 10403029131) (lf 3441023) (lf 10403029131) (lf 10403029131)) (node (lf 3959775243) (lf 116559507521576) (lf 3959775243) (lf 3959775243)) (node (lf 128107668906121) (lf 855758700152225800) (lf 128107668906121) (lf 128107668906121)) (node (lf 1067481769849749676) (lf 1044926379994775590) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10035389073414974177288) (lf 107214597996598) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 26941055115281) (lf 136352327729216) (lf 26941055115281) (lf 26941055115281)) (node (lf 1728707) (lf 9003056020057410568204) (lf 1728707) (lf 1728707)) (node (lf 136905775554793) (lf 107757508788272) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10330573028832560988180) (lf 6641539518842936737816) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1107989974220161190) (lf 1044957718626762766) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 614427) (lf 747678905762365460) (lf 614427) (lf 614427)) (lf 3473689))) (node (node (node (lf 2617368583) (lf 3391829) (lf 2617368583) (lf 2617368583)) (node (lf 8412490009117514285188) (lf 6715425577628246376478) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 106115624304800) (lf 134154580099188) (lf 106115624304800) (lf 106115624304800)) (node (lf 16040911015) (lf 1071961175657136190) (lf 16040911015) (lf 16040911015))) (node (node (lf 80999653353768227677749252) (lf 10201096216) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 59926672416781) (lf 116559775957036) (lf 59926672416781) (lf 59926672416781)) (node (lf 8634004080183119200394) (lf 882780299124572168) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7852679219) (lf 1071960076548161574) (lf 7852679219) (lf 7852679219))) (node (node (lf 10403094675) (lf 13826023502) (lf 10403094675) (lf 10403094675)) (node (lf 1089971177462849698) (lf 139654620758136) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 9003002018649834406036) (lf 6272640660667535507470) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1007733) (lf 12617121848) (lf 1007733) (lf 1007733))) (node (node (lf 972865490711117960) (lf 6641602569237720039448) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 66524816023605) (lf 12617777247) (lf 66524816023605) (lf 66524816023605)) (node (lf 2056347) (lf 9002812830075578630164) (lf 2056347) (lf 2056347)) (lf 3195173))) (node (node (node (lf 40134926016521) (lf 3228003) (lf 40134926016521) (lf 40134926016521)) (node (lf 31338833174565) (lf 9371810767442782191646) (lf 31338833174565) (lf 31338833174565)) (node (lf 125908377182341) (lf 846754804398145544) (lf 125908377182341) (lf 125908377182341)) (node (lf 136904835915945) (lf 103365099257892) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1171471) (lf 1597468) (lf 1171471) (lf 1171471)) (node (lf 1062944631225090188) (lf 116560312827956) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130305886822541) (lf 103364831576076) (lf 130305886822541) (lf 130305886822541)) (node (lf 134706483601589) (lf 1044928579018096682) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 117110136283283) (lf 918813493921284112) (lf 117110136283283) (lf 117110136283283)) (node (lf 11363716797751741530132) (lf 1071979315988381704) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 2023641) (lf 7010564466812788293646) (lf 2023641) (lf 2023641)) (node (lf 9408965512754617893054) (lf 1099008064067895404) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1302559) (lf 105563317338136) (lf 1302559) (lf 1302559)) (node (lf 11585104751532957909018) (lf 91265035599910) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 843877) (lf 9003056024455457079316) (lf 843877) (lf 843877)) (lf 3195187))))) (node (node (node (node (node (lf 90119) (lf 3522869) (lf 90119) (lf 90119)) (node (lf 86441664369572064459407374) (lf 116558433779736) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12886450356) (lf 122608164323366) (lf 12886450356) (lf 12886450356)) (node (lf 1892581) (lf 103365100175396) (lf 1892581) (lf 1892581))) (node (node (lf 79791760605869319544422404) (lf 3260777) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 57727649128487) (lf 116558836432926) (lf 57727649128487) (lf 57727649128487)) (node (lf 8412670172895966150788) (lf 666607515399782408) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 136904835899561) (lf 801730897383931940) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 5301739535) (lf 810737553727979550) (lf 5301739535) (lf 5301739535)) (node (lf 3288686607) (lf 1116992771199549494) (lf 3288686607) (lf 3288686607)) (node (lf 1062970472097464460) (lf 1098966279404814348) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1117027414004498644) (lf 1044938479052324906) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 810731505810817156) (lf 9150296708473952649232) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 134702322573477) (lf 1004392886252634124) (lf 134702322573477) (lf 134702322573477)) (node (lf 1827015) (lf 855787292823371790) (lf 1827015) (lf 1827015)) (lf 3162371))) (node (node (node (lf 1335443) (lf 3375425) (lf 1335443) (lf 1335443)) (node (lf 105563922088088) (lf 98959939239964) (lf 105563922088088) (lf 105563922088088)) (node (lf 34638576148511) (lf 1062965521945559082) (lf 34638576148511) (lf 34638576148511)) (node (lf 7047258181) (lf 1071950180540858410) (lf 7047258181) (lf 7047258181))) (node (node (lf 7379454313395251101828) (lf 3187075) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128104447402149) (lf 100066832859176) (lf 128104447402149) (lf 128104447402149)) (node (lf 44535120437257) (lf 8560027915313891016712) (lf 44535120437257) (lf 44535120437257)) (node (lf 15772246187) (lf 1098981674178215972) (lf 15772246187) (lf 15772246187))) (node (node (lf 1187857) (lf 13087604776) (lf 1187857) (lf 1187857)) (node (lf 11142112670088564097038) (lf 13690830906) (lf 11142112670088564097038) (lf 11142112670088564097038)) (node (lf 8781650092016033906830) (lf 1062926485121531916) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17114783975) (lf 134148203675696) (lf 17114783975) (lf 17114783975))) (node (node (lf 10671546503) (lf 113259361976336) (lf 10671546503) (lf 10671546503)) (node (lf 34638441930791) (lf 950352989393338382) (lf 34638441930791) (lf 34638441930791)) (node (lf 14564368537) (lf 6125057704176870785044) (lf 14564368537) (lf 14564368537)) (lf 3244301))) (node (node (node (lf 11074084997) (lf 3375437) (lf 11074084997) (lf 11074084997)) (node (lf 88255274414891845003001860) (lf 13825064988) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 139650863194270) (lf 134155384815664) (lf 139650863194270) (lf 139650863194270)) (node (lf 16443547813) (lf 10738073656) (lf 16443547813) (lf 16443547813))) (node (node (lf 13624270987) (lf 10939924496) (lf 13624270987) (lf 13624270987)) (node (lf 1053936882281627786) (lf 7822230229749414133804) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1044953874296258696) (lf 1098953083654111240) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 17114718439) (lf 7010564480006927826982) (lf 17114718439) (lf 17114718439))) (node (node (lf 88520417992845) (lf 1597498) (lf 88520417992845) (lf 88520417992845)) (node (lf 32439284441139) (lf 136352864600136) (lf 32439284441139) (lf 32439284441139)) (node (lf 102762974726248130400632900) (lf 765699907113009166) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1121531563521933528) (lf 1071954575231483954) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 84122774184073) (lf 86871619387416) (lf 84122774184073) (lf 84122774184073)) (node (lf 35737953558581) (lf 950367283447365652) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810635) (lf 7010528441314304147476) (lf 1810635) (lf 1810635)) (lf 3440925))) (node (node (node (lf 13355786375) (lf 3359063) (lf 13355786375) (lf 13355786375)) (node (lf 3691307015) (lf 819741997492781086) (lf 3691307015) (lf 3691307015)) (node (lf 1630403) (lf 127558314950736) (lf 1630403) (lf 1630403)) (node (lf 66527500509225) (lf 7010510435711887654948) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 112709673787531) (lf 92369915805724) (lf 112709673787531) (lf 112709673787531)) (node (lf 95119232770189) (lf 9150404814656219037748) (lf 95119232770189) (lf 95119232770189)) (node (lf 59928820162629) (lf 720654015100207116) (lf 59928820162629) (lf 59928820162629)) (node (lf 16846315699) (lf 103365501911082) (lf 16846315699) (lf 16846315699))) (node (node (lf 46731190509587) (lf 16643981379) (lf 46731190509587) (lf 46731190509587)) (node (lf 31339638579237) (lf 1004392885984198664) (lf 31339638579237) (lf 31339638579237)) (node (lf 680007) (lf 8781397854696597929998) (lf 680007) (lf 680007)) (node (lf 8523800687) (lf 1071961172301299768) (lf 8523800687) (lf 8523800687))) (node (node (lf 3959676955) (lf 7379508360984463310872) (lf 3959676955) (lf 3959676955)) (node (lf 66524816023593) (lf 1004396186398179364) (lf 66524816023593) (lf 66524816023593)) (node (lf 761933) (lf 882808890990297108) (lf 761933) (lf 761933)) (lf 3162407)))) (node (node (node (node (lf 1106053) (lf 3506487) (lf 1106053) (lf 1106053)) (node (lf 105014032031887) (lf 756691601501437980) (lf 105014032031887) (lf 105014032031887)) (node (lf 1564735) (lf 122606955397162) (lf 1564735) (lf 1564735)) (node (lf 1876131) (lf 91270202916902) (lf 1876131) (lf 1876131))) (node (node (lf 92918464454791) (lf 3244397) (lf 92918464454791) (lf 92918464454791)) (node (lf 31339370061861) (lf 7822194198753371848744) (lf 31339370061861) (lf 31339370061861)) (node (lf 4899528711) (lf 8781316786604770230280) (lf 4899528711) (lf 4899528711)) (node (lf 15638012073) (lf 9002812838871671652388) (lf 15638012073) (lf 15638012073))) (node (node (lf 87420906365067) (lf 878307491057238046) (lf 87420906365067) (lf 87420906365067)) (node (lf 7449485351) (lf 105565330604086) (lf 7449485351) (lf 7449485351)) (node (lf 61028331806735) (lf 7010501415318493364236) (lf 61028331806735) (lf 61028331806735)) (node (lf 1103514964915290292) (lf 8707718980185845383210) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 954862087250813060) (lf 94567664025616) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 134702859460757) (lf 122604942131212) (lf 134702859460757) (lf 134702859460757)) (node (lf 1630359) (lf 1062952875682791438) (lf 1630359) (lf 1630359)) (lf 3285391))) (node (node (node (lf 872488965) (lf 3522881) (lf 872488965) (lf 872488965)) (node (lf 303139) (lf 100059450884124) (lf 303139) (lf 303139)) (node (lf 69823216705567) (lf 122607492284464) (lf 69823216705567) (lf 69823216705567)) (node (lf 7315693605) (lf 12617777200) (lf 7315693605) (lf 7315693605))) (node (node (lf 1138699) (lf 3416479) (lf 1138699) (lf 1138699)) (node (lf 127554691580068) (lf 105564391079976) (lf 127554691580068) (lf 127554691580068)) (node (lf 99135164195684672269221896) (lf 747672310303211528) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 13429720636300764741676) (lf 765703199339659302) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 26939175854089) (lf 11544059948) (lf 26939175854089) (lf 26939175854089)) (node (lf 3288703017) (lf 16643981370) (lf 3288703017) (lf 3288703017)) (node (lf 44535388905489) (lf 1062926485121597452) (lf 44535388905489) (lf 44535388905489)) (node (lf 2039929) (lf 127555966140464) (lf 2039929) (lf 2039929))) (node (node (lf 1253401) (lf 139647641436176) (lf 1253401) (lf 1253401)) (node (lf 93696104730989123407855638) (lf 122605076348942) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1117012018828214424) (lf 738671706507608084) (lf 1117012018828214424) (lf 1117012018828214424)) (lf 3457297))) (node (node (node (lf 13221601413) (lf 3408207) (lf 13221601413) (lf 13221601413)) (node (lf 99517145063557) (lf 16643981340) (lf 99517145063557) (lf 99517145063557)) (node (lf 35738356228145) (lf 14966816824) (lf 35738356228145) (lf 35738356228145)) (node (lf 7047274535) (lf 104466222415934) (lf 7047274535) (lf 7047274535))) (node (node (lf 1155085) (lf 756694357796782104) (lf 1155085) (lf 1155085)) (node (lf 26941055131661) (lf 11543199788) (lf 26941055131661) (lf 26941055131661)) (node (lf 7181295691) (lf 1044909887320424456) (lf 7181295691) (lf 7181295691)) (node (lf 16040960233) (lf 1062940778772758566) (lf 16040960233) (lf 16040960233))) (node (node (lf 720655664502898824) (lf 12885450816) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 92487031319406406334308386) (lf 136353133035596) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 134704738771141) (lf 103364831592462) (lf 134704738771141) (lf 134704738771141)) (node (lf 1040507) (lf 1071960077353467954) (lf 1040507) (lf 1040507))) (node (node (lf 119307280490633) (lf 756688304174596120) (lf 119307280490633) (lf 119307280490633)) (node (lf 35737953558569) (lf 122606956314666) (lf 35737953558569) (lf 35737953558569)) (node (lf 2056415) (lf 103364025516052) (lf 2056415) (lf 2056415)) (lf 3359007))) (node (node (node (lf 11208417415) (lf 3539287) (lf 11208417415) (lf 11208417415)) (node (lf 819747502366670982) (lf 9371765731446508404766) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 55531042054213) (lf 720652915320127496) (lf 55531042054213) (lf 55531042054213)) (node (lf 108807751456828358694338600) (lf 765702100364902436) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 112711552868493) (lf 100066497314844) (lf 112711552868493) (lf 112711552868493)) (node (lf 130303739125901) (lf 105565196386356) (lf 130303739125901) (lf 130303739125901)) (node (lf 100344827939109294114947140) (lf 720657313635139596) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8121131061) (lf 1071950177184907306) (lf 8121131061) (lf 8121131061))) (node (node (lf 46732801155093) (lf 684626310076760080) (lf 46732801155093) (lf 46732801155093)) (node (lf 64324987412517) (lf 122604673695752) (lf 64324987412517) (lf 64324987412517)) (node (lf 778263) (lf 7010528438015769264142) (lf 778263) (lf 778263)) (node (lf 140204578889919) (lf 1099005860212703288) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 86871821664394) (lf 9371756720948718764056) (lf 86871821664394) (lf 86871821664394)) (node (lf 94300641436780481776877608) (lf 1004407181514620964) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 14832795852) (lf 1098981673104474132) (lf 14832795852) (lf 14832795852)) (lf 3408175)))) (node (node (node (node (lf 1597573) (lf 3309881) (lf 1597573) (lf 1597573)) (node (lf 8191210140627843104910) (lf 1116979577059786780) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 69823350956091) (lf 93464864161834) (lf 69823350956091) (lf 69823350956091)) (node (lf 1990891) (lf 93469226172458) (lf 1990891) (lf 1990891))) (node (node (lf 92918464454789) (lf 3178869) (lf 92918464454789) (lf 92918464454789)) (node (lf 57728185999397) (lf 7379508369780556333096) (lf 57728185999397) (lf 57728185999397)) (node (lf 15503843527) (lf 103364831543304) (lf 15503843527) (lf 15503843527)) (node (lf 7315742763) (lf 1062939679261130788) (lf 7315742763) (lf 7315742763))) (node (node (lf 113810124972175) (lf 10940039198) (lf 113810124972175) (lf 113810124972175)) (node (lf 4228210727) (lf 113261912113206) (lf 4228210727) (lf 4228210727)) (node (lf 100949364644900102929432590) (lf 765688905688498188) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8121147447) (lf 103366038798384) (lf 8121147447) (lf 8121147447))) (node (node (lf 3691241495) (lf 9150404794865009737744) (lf 3691241495) (lf 3691241495)) (node (lf 1098981675319574676) (lf 1004410478438940684) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 5973385289) (lf 8781505941087655018510) (lf 5973385289) (lf 5973385289)) (lf 3350935))) (node (node (node (lf 1409392645) (lf 3227973) (lf 1409392645) (lf 1409392645)) (node (lf 1351843) (lf 475164) (lf 1351843) (lf 1351843)) (node (lf 8523341855) (lf 14966816816) (lf 8523341855) (lf 8523341855)) (node (lf 15906709733) (lf 129753110380592) (lf 15906709733) (lf 15906709733))) (node (node (lf 5033271307) (lf 3359103) (lf 5033271307) (lf 5033271307)) (node (lf 127554691563656) (lf 9150503887250951602216) (lf 127554691563656) (lf 127554691563656)) (node (lf 128106595147913) (lf 765686708812726280) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906676941) (lf 91263223595046) (lf 15906676941) (lf 15906676941))) (node (node (lf 44531361882121) (lf 12080930868) (lf 44531361882121) (lf 44531361882121)) (node (lf 3288670225) (lf 113262583201856) (lf 3288670225) (lf 3288670225)) (node (lf 1728595) (lf 1044938477039058956) (lf 1728595) (lf 1728595)) (node (lf 66528306077753) (lf 1062953972912341040) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 48932092846101) (lf 83566776254488) (lf 48932092846101) (lf 48932092846101)) (node (lf 105015642742935) (lf 122608164126734) (lf 105015642742935) (lf 105015642742935)) (node (lf 680011) (lf 9002749779680795328532) (lf 680011) (lf 680011)) (lf 3375385))) (node (node (node (lf 1105927) (lf 3211601) (lf 1105927) (lf 1105927)) (node (lf 125905692565637) (lf 9371702681051725103134) (lf 125905692565637) (lf 125905692565637)) (node (lf 106115691421857) (lf 116011631607876) (lf 106115691421857) (lf 106115691421857)) (node (lf 15638257863) (lf 129754989854828) (lf 15638257863) (lf 15638257863))) (node (node (lf 42333143965709) (lf 878301993096364056) (lf 42333143965709) (lf 42333143965709)) (node (lf 59926403964941) (lf 112161729380396) (lf 59926403964941) (lf 59926403964941)) (node (lf 13758980235) (lf 1044938476770623496) (lf 13758980235) (lf 13758980235)) (node (lf 1949932) (lf 103365233737766) (lf 1949932) (lf 1949932))) (node (node (lf 87970662154376) (lf 13423370312) (lf 87970662154376) (lf 87970662154376)) (node (lf 133602810945683) (lf 139651802185806) (lf 133602810945683) (lf 133602810945683)) (node (lf 134704470204565) (lf 1098966279539032078) (lf 134704470204565) (lf 134704470204565)) (node (lf 17114816755) (lf 9002866889763781591090) (lf 17114816755) (lf 17114816755))) (node (node (lf 972865490711134356) (lf 7822176175558769311768) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 66524279136281) (lf 10738098232) (lf 66524279136281) (lf 66524279136281)) (node (lf 1728667) (lf 801722101290909716) (lf 1728667) (lf 1728667)) (lf 3490079))) (node (node (node (lf 40133315338247) (lf 3539291) (lf 40133315338247) (lf 40133315338247)) (node (lf 1035927981061849222) (lf 1116979577060016158) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 117111747322053) (lf 720654014831771656) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638257865) (lf 9002776810074652622884) (lf 15638257865) (lf 15638257865))) (node (node (lf 918828891648401546) (lf 286748) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 130304812884109) (lf 112162266251316) (lf 130304812884109) (lf 130304812884109)) (node (lf 130305886871693) (lf 87970325856268) (lf 130305886871693) (lf 130305886871693)) (node (lf 112434528969722038816768052) (lf 8707664936990316838954) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 83418980840616371454885892) (lf 810727101253779472) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 64325255864341) (lf 1004407179635572744) (lf 64325255864341) (lf 64325255864341)) (node (lf 1777875) (lf 103363622862862) (lf 1777875) (lf 1777875)) (node (lf 1148555360443547838) (lf 1062957276816310340) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1279072873654468620) (lf 9371765728147973521432) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 34638576115755) (lf 950352991003951142) (lf 34638576115755) (lf 34638576115755)) (node (lf 1827023) (lf 8560172037099036901396) (lf 1827023) (lf 1827023)) (lf 3244337)))) (node (node (node (node (lf 1597575) (lf 3473723) (lf 1597575) (lf 1597575)) (node (lf 106113677910169) (lf 11274616860) (lf 106113677910169) (lf 106113677910169)) (node (lf 4362592287) (lf 1004407181917274154) (lf 4362592287) (lf 4362592287)) (node (lf 8929278100447367282850) (lf 882798996190953514) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 110512261177481) (lf 3252619) (lf 110512261177481) (lf 110512261177481)) (node (lf 57727649128457) (lf 98967321215016) (lf 57727649128457) (lf 57727649128457)) (node (lf 57729259987013) (lf 6125057697579801018376) (lf 57729259987013) (lf 57729259987013)) (node (lf 16846282987) (lf 103365099520036) (lf 16846282987) (lf 16846282987))) (node (node (lf 927820697673220230) (lf 810740296400142376) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 7449436175) (lf 139650191573046) (lf 7449436175) (lf 7449436175)) (node (lf 1071978770998051014) (lf 9002776796880513089548) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16712130791) (lf 12616925232) (lf 16712130791) (lf 16712130791))) (node (node (lf 10268893319) (lf 7527172381168909221904) (lf 10268893319) (lf 10268893319)) (node (lf 34638441930803) (lf 122606285078542) (lf 34638441930803) (lf 34638441930803)) (node (lf 5973286937) (lf 765699907515662356) (lf 5973286937) (lf 5973286937)) (lf 3227913))) (node (node (node (lf 4630683653) (lf 3375433) (lf 4630683653) (lf 4630683653)) (node (lf 1351717) (lf 12885426204) (lf 1351717) (lf 1351717)) (node (lf 140200551833759) (lf 14965932080) (lf 140200551833759) (lf 140200551833759)) (node (lf 16443613413) (lf 103366039699506) (lf 16443613413) (lf 16443613413))) (node (node (lf 11476770955) (lf 3473791) (lf 11476770955) (lf 11476770955)) (node (lf 7181131819) (lf 136350717116456) (lf 7181131819) (lf 7181131819)) (node (lf 1044953874296258756) (lf 74772159791112) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1957999) (lf 1062940778772693030) (lf 1957999) (lf 1957999))) (node (node (lf 10035389090457605750796) (lf 864791194952532022) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 35737416605713) (lf 139650862661696) (lf 35737416605713) (lf 35737416605713)) (node (lf 1990867) (lf 720657313769357326) (lf 1990867) (lf 1990867)) (node (lf 136905641238745) (lf 1099005860212703280) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 84628054252196339615170568) (lf 6715326495137909162008) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1107989974220161174) (lf 1071979316391034894) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1007643) (lf 846767999343181844) (lf 1007643) (lf 1007643)) (lf 3490073))) (node (node (node (lf 79187223900077411688054791) (lf 3424597) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 8412526037914533249156) (lf 810734798238023710) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12953567392) (lf 122608297836606) (lf 12953567392) (lf 12953567392)) (node (lf 16577781927) (lf 747687701318516772) (lf 16577781927) (lf 16577781927))) (node (node (lf 81000833945388945089052676) (lf 13087473688) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 59926403915789) (lf 136350985551916) (lf 59926403915789) (lf 59926403915789)) (node (lf 1679437) (lf 1044909887320621064) (lf 1679437) (lf 1679437)) (node (lf 16577896691) (lf 1098981674312433702) (lf 16577896691) (lf 16577896691))) (node (node (lf 12013707411) (lf 14228414548) (lf 12013707411) (lf 12013707411)) (node (lf 8929043885775664726162) (lf 116009886015530) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9002984002601856041108) (lf 747675606690611214) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1007725) (lf 127555966140472) (lf 1007725) (lf 1007725))) (node (node (lf 1269787) (lf 6715389545532692463640) (lf 1269787) (lf 1269787)) (node (lf 31339638497305) (lf 14966816928) (lf 31339638497305) (lf 31339638497305)) (node (lf 9224371956932425629850) (lf 103364025581588) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3227941))) (node (node (node (lf 40134926082057) (lf 3309923) (lf 40134926082057) (lf 40134926082057)) (node (lf 22542605918217) (lf 109961766567966) (lf 22542605918217) (lf 22542605918217)) (node (lf 8412670172896167502018) (lf 7010402333927667777544) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16712016101) (lf 855774093315014692) (lf 16712016101) (lf 16712016101))) (node (node (lf 1140973575) (lf 136350381572124) (lf 1140973575) (lf 1140973575)) (node (lf 1062952877763674252) (lf 9150539922645040398388) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 130306960629901) (lf 882793497290637324) (lf 130306960629901) (lf 130306960629901)) (node (lf 136905641205973) (lf 1062942977796014122) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 99516071190661) (lf 927820693310242832) (lf 99516071190661) (lf 99516071190661)) (node (lf 11363716797751741415444) (lf 1004380791624548364) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 1777815) (lf 8781451897892126474254) (lf 1777815) (lf 1777815)) (node (lf 1040505) (lf 1098986069003206724) (lf 1040505) (lf 1040505))) (node (node (lf 10551960965571011592206) (lf 9150449835259330035736) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 11585104751532957843482) (lf 122606687027238) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 876647) (lf 747687708834709540) (lf 876647) (lf 876647)) (lf 3375413))))) (node (node (node (node (node (lf 155655) (lf 3359031) (lf 155655) (lf 155655)) (node (lf 105014166282395) (lf 9150539907251877609496) (lf 105014166282395) (lf 105014166282395)) (node (lf 12886450348) (lf 1004407181648838694) (lf 12886450348) (lf 12886450348)) (node (lf 1925349) (lf 1044925284241702948) (lf 1925349) (lf 1925349))) (node (node (lf 79791760605869320014209030) (lf 3309929) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 31338833174537) (lf 9150539910550412492830) (lf 31338833174537) (lf 31338833174537)) (node (lf 1630279) (lf 846758102933078024) (lf 1630279) (lf 1630279)) (node (lf 128108474212521) (lf 846774597486788644) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 5301723147) (lf 878300893987373086) (lf 5301723147) (lf 5301723147)) (node (lf 7449485355) (lf 1144014369366425654) (lf 7449485355) (lf 7449485355)) (node (lf 8707854107422429315212) (lf 6272631652368769122316) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1117027414004498612) (lf 1062952877561839658) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 954846693886673028) (lf 6641584550441164013584) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 134702322573461) (lf 1004393985764278284) (lf 134702322573461) (lf 134702322573461)) (node (lf 2023647) (lf 882808890587643918) (lf 2023647) (lf 2023647)) (lf 3187075))) (node (node (node (lf 1597587) (lf 3408193) (lf 1597587) (lf 1597587)) (node (lf 105563922088080) (lf 927840484519739420) (lf 105563922088080) (lf 105563922088080)) (node (lf 69823216705591) (lf 1071972721200316458) (lf 69823216705591) (lf 69823216705591)) (node (lf 7047258149) (lf 1098971778305130538) (lf 7047258149) (lf 7047258149))) (node (node (lf 7379454317793297612932) (lf 3219847) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 128104447402121) (lf 864783491727310888) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729259970569) (lf 747672308155727880) (lf 57729259970569) (lf 57729259970569)) (node (lf 9224444023324234301610) (lf 8707718976887310499876) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9346855575561) (lf 810742501865848876) (lf 9346855575561) (lf 9346855575561)) (node (lf 11142328850567661961230) (lf 13825065018) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 44535523156041) (lf 1098955282677366796) (lf 44535523156041) (lf 44535523156041)) (node (lf 17114783927) (lf 104466221613104) (lf 17114783927) (lf 17114783927))) (node (node (lf 12282224791) (lf 9150512881256066826256) (lf 12282224791) (lf 12282224791)) (node (lf 65425170178103) (lf 1004396184921784334) (lf 65425170178103) (lf 65425170178103)) (node (lf 16711885001) (lf 6272631656766815633428) (lf 16711885001) (lf 16711885001)) (lf 3293453))) (node (node (node (lf 13221568645) (lf 3391821) (lf 13221568645) (lf 13221568645)) (node (lf 99517413531813) (lf 1117005965339246620) (lf 99517413531813) (lf 99517413531813)) (node (lf 1144019871287656606) (lf 855781791305809970) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 15369543845) (lf 127554087092280) (lf 15369543845) (lf 15369543845))) (node (node (lf 11476885643) (lf 13087408144) (lf 11476885643) (lf 11476885643)) (node (lf 128654337392778) (lf 98967589650476) (lf 128654337392778) (lf 128654337392778)) (node (lf 1044953874296242312) (lf 801715505831755784) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 16040911055) (lf 103365233541158) (lf 16040911055) (lf 16040911055))) (node (node (lf 88520417992841) (lf 918841539252813888) (lf 88520417992841) (lf 88520417992841)) (node (lf 32439284424723) (lf 139651399532616) (lf 32439284424723) (lf 32439284424723)) (node (lf 102762089264516544363790356) (lf 87970460073998) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 136905708339416) (lf 1098976173398360114) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 88520954929289) (lf 9150296712871999160344) (lf 88520954929289) (lf 88520954929289)) (node (lf 31339772813353) (lf 122606553661476) (lf 31339772813353) (lf 31339772813353)) (node (lf 2056413) (lf 8707628896098669903892) (lf 2056413) (lf 2056413)) (lf 3473693))) (node (node (node (lf 10134610055) (lf 3408215) (lf 10134610055) (lf 10134610055)) (node (lf 88859811120682653817520134) (lf 7822239229252087496734) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1663171) (lf 130856849883216) (lf 1663171) (lf 1663171)) (node (lf 13282196222757368004680) (lf 8560036937906308562980) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 112711552835723) (lf 107213658325020) (lf 112711552835723) (lf 112711552835723)) (node (lf 130303739125925) (lf 9371765743541136310324) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535388872717) (lf 639588116658765836) (lf 44535388872717) (lf 44535388872717)) (node (lf 9224480056519836713138) (lf 855777391849898026) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 29139004497941) (lf 16644595832) (lf 29139004497941) (lf 29139004497941)) (node (lf 31339638579221) (lf 1004393985495842824) (lf 31339638579221) (lf 31339638579221)) (node (lf 974931) (lf 765690005200125966) (lf 974931) (lf 974931)) (node (lf 8523735103) (lf 1098982770468175928) (lf 8523735103) (lf 8523735103))) (node (node (lf 3959644179) (lf 7822230218754297856024) (lf 3959644179) (lf 3959644179)) (node (lf 66524816023577) (lf 122606552743972) (lf 66524816023577) (lf 66524816023577)) (node (lf 6241755165) (lf 103364025778196) (lf 6241755165) (lf 6241755165)) (lf 3457321)))) (node (node (node (node (lf 1138821) (lf 3178809) (lf 1138821) (lf 1138821)) (node (lf 105014031999119) (lf 810734797835190300) (lf 105014031999119) (lf 105014031999119)) (node (lf 35738356244535) (lf 950357389318963242) (lf 35738356244535) (lf 35738356244535)) (node (lf 1925351) (lf 91270202982438) (lf 1925351) (lf 1925351))) (node (node (lf 92919001325703) (lf 3309933) (lf 92919001325703) (lf 92919001325703)) (node (lf 26940786647049) (lf 94569274638376) (lf 26940786647049) (lf 26940786647049)) (node (lf 13893181639) (lf 765699906710355976) (lf 13893181639) (lf 13893181639)) (node (lf 136904835670185) (lf 103365099323428) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 113809185431691) (lf 900827138461597726) (lf 113809185431691) (lf 113809185431691)) (node (lf 4228259855) (lf 9150449851752004452406) (lf 4228259855) (lf 4228259855)) (node (lf 61028197556295) (lf 8707601870102859120652) (lf 61028197556295) (lf 61028197556295)) (node (lf 1117027413064843444) (lf 8781505956480817807402) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 1237015) (lf 7527082309176361648144) (lf 1237015) (lf 1237015)) (node (lf 134702322458773) (lf 122608164110348) (lf 134702322458773) (lf 134702322458773)) (node (lf 2023575) (lf 1071960074937548814) (lf 2023575) (lf 2023575)) (lf 3293443))) (node (node (node (lf 1409359877) (lf 3547567) (lf 1409359877) (lf 1409359877)) (node (lf 319523) (lf 12214255644) (lf 319523) (lf 319523)) (node (lf 4228309023) (lf 14160429104) (lf 4228309023) (lf 4228309023)) (node (lf 7852564549) (lf 107762877497392) (lf 7852564549) (lf 7852564549))) (node (node (lf 1006739467) (lf 3441021) (lf 1006739467) (lf 1006739467)) (node (lf 1044928033423917192) (lf 109962437656616) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 99135754527527676485877768) (lf 8560036922513145774088) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15906726093) (lf 6567806593440074252326) (lf 15906726093) (lf 15906726093))) (node (node (lf 44531361898505) (lf 13087637548) (lf 44531361898505) (lf 44531361898505)) (node (lf 4362477613) (lf 17046683706) (lf 4362477613) (lf 4362477613)) (node (lf 12396576851988690042896) (lf 1098955282677432332) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 66528440295481) (lf 129754989428784) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 31337759301653) (lf 711652306021744664) (lf 31337759301653) (lf 31337759301653)) (node (lf 93696104730989123407757334) (lf 122605076414478) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1007709) (lf 846766899831537684) (lf 1007709) (lf 1007709)) (lf 3178773))) (node (node (node (lf 11074183301) (lf 3440975) (lf 11074183301) (lf 11074183301)) (node (lf 125906229469349) (lf 17046683676) (lf 125906229469349) (lf 125906229469349)) (node (lf 4362592305) (lf 122608297689144) (lf 4362592305) (lf 4362592305)) (node (lf 7986798631) (lf 107764757299268) (lf 7986798631) (lf 7986798631))) (node (node (lf 15944059559947) (lf 774708756306296856) (lf 15944059559947) (lf 15944059559947)) (node (lf 59926672416811) (lf 1116987273641410604) (lf 59926672416811) (lf 59926672416811)) (node (lf 99740291179273090748661770) (lf 1098953083654176776) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15973843176) (lf 1098969576328593446) (lf 15973843176) (lf 15973843176))) (node (node (lf 79724123619464) (lf 13087801408) (lf 79724123619464) (lf 79724123619464)) (node (lf 92487031301390908245950482) (lf 139651667968076) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 134704738771093) (lf 855771899660582926) (lf 134704738771093) (lf 134704738771093)) (node (lf 1007675) (lf 1098981675117740082) (lf 1007675) (lf 1007675))) (node (node (lf 119307817394313) (lf 7084306412609045069848) (lf 119307817394313) (lf 119307817394313)) (node (lf 35737953558553) (lf 10738098224) (lf 35737953558553) (lf 35737953558553)) (node (lf 1826971) (lf 855765297221992468) (lf 1826971) (lf 1826971)) (lf 3408159))) (node (node (node (lf 13356032135) (lf 3359067) (lf 13356032135) (lf 13356032135)) (node (lf 1035927981128999074) (lf 864777994169171998) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 97926681079912863791333380) (lf 630578717843881992) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13282196222757367775272) (lf 846770199440212004) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 774698310208405636) (lf 107214597963804) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 103915460010125) (lf 9150449850652492824628) (lf 103915460010125) (lf 103915460010125)) (node (lf 100344237589254090412032012) (lf 846758103201513484) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 66528305913909) (lf 1098971775351783466) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 46731190509573) (lf 83572547584016) (lf 46731190509573) (lf 46731190509573)) (node (lf 64324987412501) (lf 122604673761288) (lf 64324987412501) (lf 64324987412501)) (node (lf 581655) (lf 8560054940210190172174) (lf 581655) (lf 581655)) (node (lf 140204578824383) (lf 1098982775300456510) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 1279038238836817932) (lf 7822239225953552613400) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 94300641436780481776877592) (lf 122606553006116) (lf 94300641436780481776877592) (lf 94300641436780481776877592)) (node (lf 778319) (lf 7231979442191768993812) (lf 778319) (lf 778319)) (lf 3440943)))) (node (node (node (node (lf 1138823) (lf 3359035) (lf 1138823) (lf 1138823)) (node (lf 8191210140627843072142) (lf 810740295393411100) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 4362592311) (lf 116011094589482) (lf 4362592311) (lf 4362592311)) (node (lf 1925315) (lf 801734202898137130) (lf 1925315) (lf 1925315))) (node (node (lf 92919001325701) (lf 3195253) (lf 92919001325701) (lf 92919001325701)) (node (lf 57727112224777) (lf 7527082322370501181480) (lf 57727112224777) (lf 57727112224777)) (node (lf 13893165191) (lf 87970057682952) (lf 13893165191) (lf 13893165191)) (node (lf 16040960235) (lf 1098968476816965668) (lf 16040960235) (lf 16040960235))) (node (node (lf 113810124955787) (lf 13087522846) (lf 113810124955787) (lf 113810124955787)) (node (lf 2886000655) (lf 116560447045686) (lf 2886000655) (lf 2886000655)) (node (lf 100949364644899552838074382) (lf 846770197829599244) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8523800631) (lf 855781789896425520) (lf 8523800631) (lf 8523800631))) (node (node (lf 3691175943) (lf 9664151568) (lf 3691175943) (lf 3691175943)) (node (lf 1098977826827436180) (lf 122604942393356) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 8120901717) (lf 9002866869972572291086) (lf 8120901717) (lf 8120901717)) (lf 3547567))) (node (node (node (lf 2483134469) (lf 3260741) (lf 2483134469) (lf 2483134469)) (node (lf 1368227) (lf 136347495383068) (lf 1368227) (lf 1368227)) (node (lf 106115691372703) (lf 122608297689136) (lf 106115691372703) (lf 106115691372703)) (node (lf 16443580645) (lf 130852622024752) (lf 16443580645) (lf 16443580645))) (node (node (lf 5033517067) (lf 3383707) (lf 5033517067) (lf 5033517067)) (node (lf 1400875) (lf 113260972589096) (lf 1400875) (lf 1400875)) (node (lf 128107668906181) (lf 74770549178376) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906676909) (lf 103365233475622) (lf 15906676909) (lf 15906676909))) (node (node (lf 44533509398541) (lf 13087703092) (lf 44533509398541) (lf 44533509398541)) (node (lf 4362477585) (lf 116561118134336) (lf 4362477585) (lf 4362477585)) (node (lf 696403) (lf 1062952875548573708) (lf 696403) (lf 696403)) (node (lf 8121032761) (lf 1071961172301299760) (lf 8121032761) (lf 8121032761))) (node (node (lf 10330428896601853558792) (lf 864774695634042904) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 135802505322663) (lf 1004407180038225934) (lf 135802505322663) (lf 135802505322663)) (node (lf 1007699) (lf 747678905225494548) (lf 1007699) (lf 1007699)) (lf 3408153))) (node (node (node (lf 1006706695) (lf 3293521) (lf 1006706695) (lf 1006706695)) (node (lf 6641602578041397330052) (lf 94568603549726) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 106115624304800) (lf 127558315638888) (lf 106115624304800) (lf 106115624304800)) (node (lf 15638257831) (lf 130854501482606) (lf 15638257831) (lf 15638257831))) (node (node (lf 42334217707533) (lf 900827138058944536) (lf 42334217707533) (lf 42334217707533)) (node (lf 26941055082509) (lf 9150503889449974857772) (lf 26941055082509) (lf 26941055082509)) (node (lf 15772278987) (lf 1062952875280138248) (lf 15772278987) (lf 15772278987)) (node (lf 1949928) (lf 1044938478783889446) (lf 1949928) (lf 1949928))) (node (node (lf 3422724115) (lf 13691543628) (lf 3422724115) (lf 3422724115)) (node (lf 133602945163411) (lf 136353669906516) (lf 133602945163411) (lf 133602945163411)) (node (lf 9003002018649834406084) (lf 738668407435853838) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17114816747) (lf 104466221613112) (lf 17114816747) (lf 17114816747))) (node (node (lf 972861642219094152) (lf 92369177608216) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 35737953542185) (lf 12617777235) (lf 35737953542185) (lf 35737953542185)) (node (lf 2056395) (lf 846774596413046804) (lf 2056395) (lf 2056395)) (lf 3522847))) (node (node (node (lf 22541666230281) (lf 3318163) (lf 22541666230281) (lf 22541666230281)) (node (lf 1384489) (lf 1144001175226892318) (lf 1384489) (lf 1384489)) (node (lf 125908377215173) (lf 6272532570977943535624) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638257833) (lf 801730896981262372) (lf 15638257833) (lf 15638257833))) (node (node (lf 918828891447050372) (lf 1335324) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 846771849111306380) (lf 9150503893848021368884) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 130306960629957) (lf 801728703997820940) (lf 130306960629957) (lf 130306960629957)) (node (lf 136905641320661) (lf 103365501976618) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 99516071190675) (lf 819734300642738192) (lf 99516071190675) (lf 99516071190675)) (node (lf 64324987297813) (lf 116007604191240) (lf 64324987297813) (lf 64324987297813)) (node (lf 1827033) (lf 855761998687109134) (lf 1827033) (lf 1827033)) (node (lf 1148555359906676926) (lf 127555966140496) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 10478164980977407000588) (lf 10201022488) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 11584834533905444192282) (lf 1004396186532397094) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 2089183) (lf 9002893894868871446548) (lf 2089183) (lf 2089183)) (lf 3309873)))) (node (node (node (node (lf 1204363) (lf 3506491) (lf 1204363) (lf 1204363)) (node (lf 106113677910161) (lf 810742494416699420) (lf 106113677910161) (lf 106113677910161)) (node (lf 8523358271) (lf 950367284923760682) (lf 8523358271) (lf 8523358271)) (node (lf 1876069) (lf 93469226434602) (lf 1876069) (lf 1876069))) (node (node (lf 110512261243017) (lf 3424633) (lf 110512261243017) (lf 110512261243017)) (node (lf 57728185999369) (lf 9150395800859894513704) (lf 57728185999369) (lf 57728185999369)) (node (lf 40136939708425) (lf 738665108900970504) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040943819) (lf 1044938478649671716) (lf 16040943819) (lf 16040943819))) (node (node (lf 927828394321764490) (lf 819747502097350696) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 7449600039) (lf 12885426234) (lf 7449600039) (lf 7449600039)) (node (lf 999912930287337614) (lf 76969572433932) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16712130743) (lf 104457765847088) (lf 16712130743) (lf 16712130743))) (node (node (lf 12282175639) (lf 109960827043856) (lf 12282175639) (lf 12282175639)) (node (lf 31339772796967) (lf 1004392886386851854) (lf 31339772796967) (lf 31339772796967)) (node (lf 8120901657) (lf 87970862727188) (lf 8120901657) (lf 8120901657)) (lf 3293449))) (node (node (node (lf 4630814725) (lf 3408201) (lf 4630814725) (lf 4630814725)) (node (lf 88253503491431971867082756) (lf 13422362652) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 105565935550622) (lf 127558314950704) (lf 105565935550622) (lf 105565935550622)) (node (lf 15906676933) (lf 1071954578587369522) (lf 15906676933) (lf 15906676933))) (node (node (lf 13624254603) (lf 3506559) (lf 13624254603) (lf 13624254603)) (node (lf 94569476931722) (lf 139649252048936) (lf 94569476931722) (lf 94569476931722)) (node (lf 972888033719779464) (lf 1044909887320358920) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 8523735119) (lf 1098969576328527910) (lf 8523735119) (lf 8523735119))) (node (node (lf 10035389090457605750792) (lf 12215148598) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 35737416572945) (lf 112163608428616) (lf 35737416572945) (lf 35737416572945)) (node (lf 1728659) (lf 666610813397794830) (lf 1728659) (lf 1728659)) (node (lf 1121531563521933528) (lf 1099008059235991600) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10330573028832560988168) (lf 7379409281792660979736) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1107986125593821334) (lf 950352989795991572) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 104576584825608356753915930) (lf 765693303735009300) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3522841))) (node (node (node (lf 9597689991) (lf 3473749) (lf 9597689991) (lf 9597689991)) (node (lf 8412526040113556504708) (lf 7822230222052832739358) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953551008) (lf 1062972120357503038) (lf 12953551008) (lf 12953551008)) (node (lf 15503777959) (lf 6567788577942053109796) (lf 15503777959) (lf 15503777959))) (node (node (lf 81000834017446539126980612) (lf 1116999920173121560) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11068532859376786292748) (lf 139649520484396) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 44535388921925) (lf 1062924286098538504) (lf 44535388921925) (lf 44535388921925)) (node (lf 16846332147) (lf 8781505954281794551846) (lf 16846332147) (lf 16846332147))) (node (node (lf 7748434236364146507923) (lf 14228676692) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1089970077883973778) (lf 1004379691844468744) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 9003002017000365523092) (lf 747675607227482126) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 958573) (lf 129754989428792) (lf 958573) (lf 958573))) (node (node (lf 2080612379) (lf 94568200896536) (lf 2080612379) (lf 2080612379)) (node (lf 66524279119913) (lf 122608298491966) (lf 66524279119913) (lf 66524279119913)) (node (lf 6241820749) (lf 882786895388934164) (lf 6241820749) (lf 6241820749)) (lf 3260709))) (node (node (node (lf 79790579942186610048679940) (lf 3178857) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 57727112241189) (lf 112160789856286) (lf 57727112241189) (lf 57727112241189)) (node (lf 7822338331541218279556) (lf 639585919246123016) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638241481) (lf 1044925280483147812) (lf 15638241481) (lf 15638241481))) (node (node (lf 43431850270727) (lf 136352529055772) (lf 43431850270727) (lf 43431850270727)) (node (lf 1062952877763625100) (lf 136351522422836) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1062970472097464516) (lf 87970326118412) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 136905641205941) (lf 855787294702420010) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 117108257235077) (lf 9663905808) (lf 117108257235077) (lf 117108257235077)) (node (lf 103915996995749) (lf 87970326142988) (lf 103915996995749) (lf 103915996995749)) (node (lf 1728711) (lf 103363622928398) (lf 1728711) (lf 1728711)) (lf 1040449)) (node (node (lf 10551960982613777399830) (lf 109961363914776) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 11585104749883086422042) (lf 103365233762342) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 942183) (lf 765702107344224292) (lf 942183) (lf 942183)) (lf 3391797))))) (node (node (node (node (node (lf 155659) (lf 3408183) (lf 155659) (lf 155659)) (node (lf 105014166282391) (lf 136349643374616) (lf 105014166282391) (lf 105014166282391)) (node (lf 12685050028) (lf 1062972118746890278) (lf 12685050028) (lf 12685050028)) (node (lf 1990885) (lf 1062939682751217700) (lf 1990885) (lf 1990885))) (node (node (lf 79791760605869320014209028) (lf 3342697) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 57728185999399) (lf 136350046027806) (lf 57728185999399) (lf 57728185999399)) (node (lf 5302198343) (lf 666607517010395144) (lf 5302198343) (lf 5302198343)) (node (lf 16712016073) (lf 7010564478907416199204) (lf 16712016073) (lf 16712016073))) (node (node (lf 5301723143) (lf 819744752982736926) (lf 5301723143) (lf 5301723143)) (node (lf 4228259879) (lf 7379562420672666271798) (lf 4228259879) (lf 4228259879)) (node (lf 1062970472097415308) (lf 738667307924226060) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1117027414004367540) (lf 1071960076816597034) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 954862087250813074) (lf 7379454313390888255504) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 103915996881045) (lf 950352989259120652) (lf 103915996881045) (lf 103915996881045)) (node (lf 1826967) (lf 103363623125006) (lf 1826967) (lf 1826967)) (lf 3227907))) (node (node (node (lf 7158066364012550996100) (lf 3440961) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 864779649745617040) (lf 12080021532) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 4228341791) (lf 1071979318270083114) (lf 4228341791) (lf 4228341791)) (node (lf 7852630117) (lf 97867272699952) (lf 7852630117) (lf 7852630117))) (node (node (lf 7379454317793767399558) (lf 3375485) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 128104447385737) (lf 11274764328) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729796874249) (lf 747672308692598792) (lf 57729796874249) (lf 57729796874249)) (node (lf 1941613) (lf 9003056033251550101540) (lf 1941613) (lf 1941613))) (node (node (lf 26939175854093) (lf 94568939208748) (lf 26939175854093) (lf 26939175854093)) (node (lf 11142328850567661928462) (lf 14227767354) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 44535523155985) (lf 103363488710668) (lf 44535523155985) (lf 44535523155985)) (node (lf 16577781943) (lf 107764756545584) (lf 16577781943) (lf 16577781943))) (node (node (lf 12282159239) (lf 116557896908816) (lf 12282159239) (lf 12282159239)) (node (lf 93694038668630720082395158) (lf 78070896001038) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14564270233) (lf 738671705970737172) (lf 14564270233) (lf 14564270233)) (lf 3375377))) (node (node (node (lf 10000375941) (lf 3457357) (lf 10000375941) (lf 10000375941)) (node (lf 95119098552453) (lf 14227767324) (lf 95119098552453) (lf 95119098552453)) (node (lf 139650796011678) (lf 1004407182454145074) (lf 139650796011678) (lf 139650796011678)) (node (lf 1892455) (lf 130852622024760) (lf 1892455) (lf 1892455))) (node (node (lf 13624500363) (lf 734173610880778264) (lf 13624500363) (lf 13624500363)) (node (lf 1417261) (lf 100067101294636) (lf 1417261) (lf 1417261)) (node (lf 1663051) (lf 103363220275208) (lf 1663051) (lf 1663051)) (node (lf 17114718415) (lf 855775192826708006) (lf 17114718415) (lf 17114718415))) (node (node (lf 88520417976457) (lf 12885426211) (lf 88520417976457) (lf 88520417976457)) (node (lf 63225878470707) (lf 113263388508236) (lf 63225878470707) (lf 63225878470707)) (node (lf 102762974726248130400632852) (lf 801728704132038670) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905574121688) (lf 855787295239290930) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 88520954912905) (lf 6641584554839210524696) (lf 88520954912905) (lf 88520954912905)) (node (lf 31339772813337) (lf 122606687879206) (lf 31339772813337) (lf 31339772813337)) (node (lf 1810587) (lf 801722100888240148) (lf 1810587) (lf 1810587)) (lf 3490077))) (node (node (node (lf 11208351879) (lf 3424599) (lf 11208351879) (lf 11208351879)) (node (lf 100616656707719) (lf 100066161770526) (lf 100616656707719) (lf 100616656707719)) (node (lf 1613893) (lf 1071986468652433516) (lf 1613893) (lf 1613893)) (node (lf 13282196222757368004648) (lf 765702099828031524) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 95117487743109) (lf 98966985670684) (lf 95117487743109) (lf 95117487743109)) (node (lf 103915460059277) (lf 12080070708) (lf 103915460059277) (lf 103915460059277)) (node (lf 59928820162573) (lf 846754804666581004) (lf 59928820162573) (lf 59928820162573)) (node (lf 2007157) (lf 93463857463338) (lf 2007157) (lf 2007157))) (node (node (lf 46731190542357) (lf 17046986878) (lf 46731190542357) (lf 46731190542357)) (node (lf 64325255864371) (lf 950352988990685192) (lf 64325255864371) (lf 64325255864371)) (node (lf 679959) (lf 765690005736996878) (lf 679959) (lf 679959)) (node (lf 115457101795695841518534718) (lf 1098986069003108408) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10671579283) (lf 98966247473176) (lf 10671579283) (lf 10671579283)) (node (lf 66524279021593) (lf 122606552809508) (lf 66524279021593) (lf 66524279021593)) (node (lf 761885) (lf 1044938477575929876) (lf 761885) (lf 761885)) (lf 3457325)))) (node (node (node (node (lf 1204357) (lf 3227961) (lf 1204357) (lf 1204357)) (node (lf 8191075032088930599054) (lf 819741997224149020) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 4362592315) (lf 93464058855466) (lf 4362592315) (lf 4362592315)) (node (lf 1990887) (lf 103365234393126) (lf 1990887) (lf 1990887))) (node (node (lf 110511187370119) (lf 3285391) (lf 110511187370119) (lf 110511187370119)) (node (lf 57727649128485) (lf 9150359772062875484200) (lf 57727649128485) (lf 57727649128485)) (node (lf 15503794375) (lf 87970057420808) (lf 15503794375) (lf 15503794375)) (node (lf 9150634525732254580904) (lf 855774093315080228) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 87420906365063) (lf 918841536971112478) (lf 87420906365063) (lf 87420906365063)) (node (lf 7449600049) (lf 109963377180726) (lf 7449600049) (lf 7449600049)) (node (lf 100949364644900102929465414) (lf 747674507178983436) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2023543) (lf 9003074050948594499626) (lf 2023543) (lf 2023543))) (node (node (lf 2080579607) (lf 98965710602256) (lf 2080579607) (lf 2080579607)) (node (lf 846776247694688404) (lf 950363984375562252) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 9076798002143725928598) (lf 1098981672701820942) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3318163))) (node (node (node (lf 2483101701) (lf 3178821) (lf 2483101701) (lf 2483101701)) (node (lf 352291) (lf 1116992771199516700) (lf 352291) (lf 352291)) (node (lf 8523341879) (lf 14965735472) (lf 8523341879) (lf 8523341879)) (node (lf 7852564517) (lf 10738073648) (lf 7852564517) (lf 7852564517))) (node (node (lf 1812045835) (lf 3506557) (lf 1812045835) (lf 1812045835)) (node (lf 1044928033423917192) (lf 9150485872852442087464) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 99135754527527676485861384) (lf 765686706665242632) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15906726061) (lf 846770199574429734) (lf 15906726061) (lf 15906726061))) (node (node (lf 44533509398543) (lf 819754099167117364) (lf 44533509398543) (lf 44533509398543)) (node (lf 3288702993) (lf 109964048269376) (lf 3288702993) (lf 3288702993)) (node (lf 1513254010252525584) (lf 882808890453426188) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 8121131113) (lf 130854501072944) (lf 8121131113) (lf 8121131113))) (node (node (lf 31337759301641) (lf 774702701744455704) (lf 31337759301641) (lf 31337759301641)) (node (lf 93696104730988573316399126) (lf 103363623149582) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 761883) (lf 7010501419716539875348) (lf 761883) (lf 761883)) (lf 3277077))) (node (node (node (lf 13221666949) (lf 3457359) (lf 13221666949) (lf 13221666949)) (node (lf 99517413499013) (lf 756691602709479454) (lf 99517413499013) (lf 99517413499013)) (node (lf 4362543153) (lf 127558314950712) (lf 4362543153) (lf 4362543153)) (node (lf 16040927463) (lf 12617777232) (lf 16040927463) (lf 16040927463))) (node (node (lf 15944059559941) (lf 810737553325326360) (lf 15944059559941) (lf 15944059559941)) (node (lf 24741897609229) (lf 105564659515436) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893214411) (lf 882808890184990728) (lf 13893214411) (lf 13893214411)) (node (lf 15973843176) (lf 855787294433984550) (lf 15973843176) (lf 15973843176))) (node (node (lf 87970662170764) (lf 1116998271643877440) (lf 87970662170764) (lf 87970662170764)) (node (lf 100617462112403) (lf 116562057658446) (lf 100617462112403) (lf 100617462112403)) (node (lf 134705007206597) (lf 87970460336142) (lf 134705007206597) (lf 134705007206597)) (node (lf 8523833403) (lf 855781791104483378) (lf 8523833403) (lf 8523833403))) (node (node (lf 720660063086346376) (lf 7379454317788934766616) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 31339772715033) (lf 10738196528) (lf 31339772715033) (lf 31339772715033)) (node (lf 1728715) (lf 882786895388868628) (lf 1728715) (lf 1728715)) (lf 3440927))) (node (node (node (lf 7305658333200028598407) (lf 3391835) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1035920284480454790) (lf 954849988058759198) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 97926681115941660810297348) (lf 846753704886501384) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13282196222757233557544) (lf 7010528450110397169700) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 918813498284261508) (lf 10939219996) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 130304812884133) (lf 109963242962996) (lf 130304812884133) (lf 130304812884133)) (node (lf 100344827939109294114947084) (lf 738678309214519308) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7852564565) (lf 846774597889441834) (lf 7852564565) (lf 7852564565))) (node (node (lf 46732801187861) (lf 711647907975233552) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339638464533) (lf 122608164077576) (lf 31339638464533) (lf 31339638464533)) (node (lf 974871) (lf 8781415869095107444750) (lf 974871) (lf 974871)) (node (lf 140204310388927) (lf 107764756643908) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10478164980977407000588) (lf 100065759117336) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 94300641405253634983526424) (lf 1044957720103157796) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1040479) (lf 8560145015501272629268) (lf 1040479) (lf 1040479)) (lf 3457327)))) (node (node (node (node (lf 1204359) (lf 3391803) (lf 1204359) (lf 1204359)) (node (lf 8191210140077751713934) (lf 864783491727163420) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 35738356211743) (lf 122608164356138) (lf 35738356211743) (lf 35738356211743)) (node (lf 1990851) (lf 93469226237994) (lf 1990851) (lf 1990851))) (node (node (lf 92919001391241) (lf 3277173) (lf 92919001391241) (lf 92919001391241)) (node (lf 31339370061833) (lf 7600869298665473605672) (lf 31339370061833) (lf 31339370061833)) (node (lf 8486430125394151096454) (lf 1062937482117349384) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906726091) (lf 855787294299766820) (lf 15906726091) (lf 15906726091))) (node (node (lf 711647915559436422) (lf 1144021518340046878) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 7449436199) (lf 9150539923744552026166) (lf 7449436199) (lf 7449436199)) (node (lf 131405532717199) (lf 7010528436916257636364) (lf 131405532717199) (lf 131405532717199)) (node (lf 16712130803) (lf 1062947375842476080) (lf 16712130803) (lf 16712130803))) (node (node (lf 10268893331) (lf 1116971880478621712) (lf 10268893331) (lf 10268893331)) (node (lf 1098981675319459988) (lf 1062972117002059788) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 5973385241) (lf 1098956382189256718) (lf 5973385241) (lf 5973385241)) (lf 3490055))) (node (node (node (lf 4630618117) (lf 3293509) (lf 4630618117) (lf 4630618117)) (node (lf 1400995) (lf 139646432919580) (lf 1400995) (lf 1400995)) (node (lf 140200686117047) (lf 116011630624816) (lf 140200686117047) (lf 140200686117047)) (node (lf 15638241477) (lf 134151156957232) (lf 15638241477) (lf 15638241477))) (node (node (lf 9597722763) (lf 3408255) (lf 9597722763) (lf 9597722763)) (node (lf 3959791659) (lf 9371873823335123632168) (lf 3959791659) (lf 3959791659)) (node (lf 128106595131529) (lf 103363220209672) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906480301) (lf 855775192826642470) (lf 15906480301) (lf 15906480301))) (node (node (lf 44533509398537) (lf 1116991674574110772) (lf 44533509398537) (lf 44533509398537)) (node (lf 35737416605737) (lf 9150539929242110165056) (lf 35737416605737) (lf 35737416605737)) (node (lf 1745107) (lf 1098981672567603212) (lf 1745107) (lf 1745107)) (node (lf 113643491687329514818043960) (lf 1098982770468175920) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10330573011789929414664) (lf 10200776728) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 855784546461073558) (lf 122605076611086) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 679963) (lf 6567788569145960087572) (lf 679963) (lf 679963)) (lf 3424537))) (node (node (node (lf 2617319431) (lf 3375445) (lf 2617319431) (lf 2617319431)) (node (lf 8412526040113757855906) (lf 9150359766565317345310) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12953567420) (lf 130856850522222) (lf 12953567420) (lf 12953567420)) (node (lf 16040911047) (lf 134153036365940) (lf 16040911047) (lf 16040911047))) (node (node (lf 42334217805837) (lf 10939990040) (lf 42334217805837) (lf 42334217805837)) (node (lf 59926672416805) (lf 113261241024556) (lf 59926672416805) (lf 59926672416805)) (node (lf 13893197963) (lf 855758701360300040) (lf 13893197963) (lf 13893197963)) (node (lf 1933544) (lf 1062952877293404198) (lf 1933544) (lf 1933544))) (node (node (lf 10134659219) (lf 13691805772) (lf 10134659219) (lf 10134659219)) (node (lf 819754100241744018) (lf 139652204838996) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 8117540287063797563540) (lf 846766899428884494) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 139654823035114) (lf 107764756545592) (lf 139654823035114) (lf 139654823035114))) (node (node (lf 972865490711134344) (lf 9150341748868272947224) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 35737953542169) (lf 14161510560) (lf 35737953542169) (lf 35737953542169)) (node (lf 1663131) (lf 7010564470111323176980) (lf 1663131) (lf 1663131)) (lf 3178789))) (node (node (node (lf 40133852274697) (lf 3514795) (lf 40133852274697) (lf 40133852274697)) (node (lf 26940786663461) (lf 105563719991326) (lf 26940786663461) (lf 26940786663461)) (node (lf 125908377247941) (lf 639585917098639368) (lf 125908377247941) (lf 125908377247941)) (node (lf 136904835915977) (lf 90163711967268) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 918828891648401540) (lf 548892) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1062952877763674276) (lf 113261777895476) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 121509793800333) (lf 87970325921804) (lf 121509793800333) (lf 121509793800333)) (node (lf 136905641320629) (lf 855777391849963562) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 117108257235091) (lf 79168729743376) (lf 117108257235091) (lf 117108257235091)) (node (lf 11363716797751741530148) (lf 1044957718224109576) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1777863) (lf 846774596010393614) (lf 1777863) (lf 1777863)) (node (lf 1148553160883421374) (lf 129754989428816) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 1279072873654419468) (lf 7822284261949826400280) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 11585104751532957909034) (lf 122606686961702) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1826975) (lf 1071938082557263892) (lf 1826975) (lf 1826975)) (lf 3162419)))) (node (node (node (node (lf 1335435) (lf 3522875) (lf 1335435) (lf 1335435)) (node (lf 106113677861009) (lf 954857684640038940) (lf 106113677861009) (lf 106113677861009)) (node (lf 69823350956063) (lf 116009885892650) (lf 69823350956063) (lf 69823350956063)) (node (lf 7315726437) (lf 1044928582776586282) (lf 7315726437) (lf 7315726437))) (node (node (lf 6198790635083801870468) (lf 3449251) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 89464347826477860678582280) (lf 819747495050919976) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 44535120453641) (lf 738665109437841416) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040943787) (lf 1062952877159186468) (lf 16040943787) (lf 16040943787))) (node (node (lf 927828394321764486) (lf 918841537642201128) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 7449403407) (lf 1144019866924613690) (lf 7449403407) (lf 7449403407)) (node (lf 1071978770998050958) (lf 103363488645132) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 17114783987) (lf 127550328602672) (lf 17114783987) (lf 17114783987))) (node (node (lf 10671546515) (lf 112159850332176) (lf 10671546515) (lf 10671546515)) (node (lf 31339772796951) (lf 1004393985898496014) (lf 31339772796951) (lf 31339772796951)) (node (lf 14564368585) (lf 87970862792724) (lf 14564368585) (lf 14564368585)) (lf 3326217))) (node (node (node (lf 9463472261) (lf 3424585) (lf 9463472261) (lf 9463472261)) (node (lf 88255274414894044227608610) (lf 13690830876) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 139650863194294) (lf 129757338239024) (lf 139650863194294) (lf 139650863194294)) (node (lf 15906676901) (lf 12617777208) (lf 15906676901) (lf 15906676901))) (node (node (lf 10403045515) (lf 3539327) (lf 10403045515) (lf 10403045515)) (node (lf 128654404575394) (lf 7084360466799689891884) (lf 128654404575394) (lf 128654404575394)) (node (lf 1044945627757707400) (lf 1062924286098276360) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 17114718443) (lf 801731996895559718) (lf 17114718443) (lf 17114718443))) (node (node (lf 10035389090457605734408) (lf 13087719478) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 11215908654132547092496) (lf 113263120072776) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1744981) (lf 846758103335731214) (lf 1744981) (lf 1744981)) (node (lf 136905708437736) (lf 103366038847538) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 10330573028832560971784) (lf 7600770210677578252312) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1107989974220062870) (lf 116011094409236) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1827037) (lf 6567806583544469602324) (lf 1827037) (lf 1827037)) (lf 3375389))) (node (node (node (lf 10134560903) (lf 3490133) (lf 10134560903) (lf 10134560903)) (node (lf 1368103) (lf 98966650126366) (lf 1368103) (lf 1368103)) (node (lf 565315) (lf 1071979319612260414) (lf 565315) (lf 565315)) (node (lf 9076870068535266164902) (lf 747687701855387684) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 81000834017453136196747268) (lf 89620801110044) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 11068532857727317475340) (lf 819754092120686644) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 44535388921869) (lf 1071931485487497224) (lf 44535388921869) (lf 44535388921869)) (node (lf 16443662515) (lf 801734195516145706) (lf 16443662515) (lf 16443662515))) (node (node (lf 1220629) (lf 16643981347) (lf 1220629) (lf 1220629)) (node (lf 1089971177395601554) (lf 950337595827666952) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 974937) (lf 846767998940528654) (lf 974937) (lf 974937)) (node (lf 1711434936395595868) (lf 130854501072952) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 1946378251) (lf 6715425574329711493144) (lf 1946378251) (lf 1946378251)) (node (lf 66524279119897) (lf 1004393987374891044) (lf 66524279119897) (lf 66524279119897)) (node (lf 761941) (lf 1098959680723943444) (lf 761941) (lf 761941)) (lf 3309861))) (node (node (node (lf 79791760533807327459983364) (lf 3211625) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 31339370061863) (lf 113260301500446) (lf 31339370061863) (lf 31339370061863)) (node (lf 8412634141899923931268) (lf 720657313366704136) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241449) (lf 1062939679261065252) (lf 15638241449) (lf 15638241449))) (node (node (lf 2080514063) (lf 756694358199435294) (lf 2080514063) (lf 2080514063)) (node (lf 3288686631) (lf 139650057355316) (lf 3288686631) (lf 3288686631)) (node (lf 990904631520952460) (lf 1044923083876270092) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 136905641074869) (lf 882808892466692138) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 117110136316053) (lf 1116971880478375952) (lf 117110136316053) (lf 117110136316053)) (node (lf 103915996995733) (lf 87970326241292) (lf 103915996995733) (lf 103915996995733)) (node (lf 2023635) (lf 855761998687174670) (lf 2023635) (lf 2023635)) (lf 8523817025)) (node (node (lf 10551960982613777399822) (lf 112160387203096) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 106115557138605) (lf 116011094556710) (lf 106115557138605) (lf 106115557138605)) (node (lf 942187) (lf 90170691289124) (lf 942187) (lf 942187)) (lf 3424565))))))
set_option maxRecDepth 524288 in
private def p35167 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21d441b44fb81ea13ce27984fb0bb512462488026957f117c2a0846e9133005400e82730c1e0d7a449c5bd100e22ac43747f7815a049c06c47938b3e163a3c2c04f0aa606223a3c6af0c35195e0368270845f08bc7f4865684a71e4c44c422f99a208bc6648cdd196632ec1808abf19ad08be56085fd0bf2195c61c82a319b6332466e8cb3045e09d4129837d070e0e246628c8719c205543998c7d07320d343fb878510fa224c7db866c8e7f1cfc2bc8746958333746598cbb15820c0466b4ac199a230e46648cbb19be331463e839915822afe2278abe95833374659822f04a60e1c1c48c8719c2055436c8ac11f992afe5ba8253192a2afa7e6c657187233241518cdb0e66188413a825310fa224c3358fb78de612647e64cdf87623eda440c89b110131f661c8cdd196632ec11983050606337c63e86591fab019c1394c3999ba30e23d0c8a50f411e0e3c18008992b114c64a4cdd9faa32ec1198cdd018231f41888cdf0d3e0afa66ecfd51fc13366116839d06950836106811696eb32ec5ba863f19ba0b346598605058e08cc16c8c7101760b0a5baccd1058e32ec7e38c8716ea00cc01d8c7119b23f6c66e82cd1fc53f6e27c8fda96eb0b1c65d8b7519ba0b641668c711fc732cc05d8fe184660af27efc44908093f6644d888a96eb0b1c7e38c8704a608cc5ba8c71009209741c4837d19c233146648fd91fb6136c27c8cd90c5a1e2c7e94fdb809203d405d80b7196631f41818cba9fb314fc2a08cd90907118427c84829fa7117c316854108e13f1e119804d070e09725bac2c719760b2c5ba8cb289e313d427885da96eb1a6411982be95831e143fb834c8caf32ec1198657058e2b0412c804918e20b2c7e98cb29583195c1638fbd19b2117c1298cbb0c3a18fc3218cdd19c20b641668c71196633440248fdd01760e1c1be8c87198a332407a85410076136c3c584708f7b228c3fb47958f2a1ef2547c5d50a05195e32b8cd095171184241489780da163a3d2c835111e225a32bc7a519c232ec1198b7515820e1c6438cc90cae012417682591f7a18e466c8cdb0a820a643998a8b1f8e2a3a32bcac119920df46628387190e1e94670825318e200cc7ec8fbd19b2117c31685410f1611c426d865709d2337431f86990d711e2e0aa86d9046220bc41a87850f161fdc3d78897069a1bcc1e981709583094c7e88cd91fb618fc66e8fdd18e214042748fd915813f76119804905da09527edc23304ae3f6617086568f4b08cc321865719a20e2417082568f1f019c1374789914a1fc2348c26b04da005430682c48caf32cc65d8c390606195c0338c7c8caf32cc65d823318720c14137865919bd094e32b87a5058e094c6708fdf0f1d094e1b086570466094c12d804d190e003c3d2836d198a33441ab82e11fb1094e3d28fdd0f4a0b1c32b863f1fc633743218ce10d22094c30e860306c23f4466c845f046600dc27486ab11161e244198471187214fc2a0826f190e005c0c447a58cae0d8465d823304ae095431f804919ba3f843d2465786c208cc7f48cc90cae33147dd8ce106e63f6a7f4cfd519a20bbc61c8fe785461b5a7f2c5190b1d1f8e45187e29fb7321c026815b1fb53f8e7ea87a49fc30b646384fdf85de33427eecc7105da33427e8c23300a2191412d47a58f1e33841b0823304aa01347e88c868d2333741b082330d221a4c6598fd504aa0034160478f99ba0d84119864304ae096c014804900a201346388cd9190e1e3c3498fdc8f1f337431484e908be1aac445888d0f121e3c41987a508e205bc06f80b11fbb3f54659465786c208cc1b28367190e3384026864304b901a623180690a32195c24b4fdb84ba181c1ae4fd9996632ec61c83010762335a7ebc1a7077d3f561708cd09fa70124638800d197608cc16c8fc919b93f461b98cc89f7708cc7dd4fb784660df47db4fcf88c20144322847e9f9b14fc2a08cd91f971184028864509013f2634c82c29f8f16842ad47f9914a1fe2262c231050e0e7426280050699141e00a82c08a03141c2e1850089a7134c2814fc590ea1e927e1c7a31f83226c4194fbf8dbe0d727dec23300a2191412c47db91361f6a7ddc6430dbe0d74007825c90f31e2443c86009f731a7c1604fb786ae0d64007860704b93ed645a87ca823f15c43e7889f10cd047608e8015023d3e760608699058932ae32c86950d9130e66558cbb05fe32ca25ac5f31f3912c625a84b10b1d30de61c8c370b1d2e3e5c78b910b1d3ece1af861305893ec67c682171f5f07a40134fad891e124413944c58c96099225fc4c50aee12fa4dfc0ff137d1a7634e869b0bb53eae2d381d4937f040c4df4fa98b4e075a337c8ab10b119b633785f90cd93e9e2f085451f4b07bc7d1c85b113e1f0a276c4c909d93e861198235055d3e7e0bf81d49f3b12342904f9b899e13f27ccc6e306b93e5e6528cb5050e32f27cac69f05893e4e0de8f918f9622d43d94f8f8b52075a45ec7d310ee22f2429c7270c3507660f083f8839f07642bd81ce8a63128c2368531106222944294f8d833e079c10b4b0d8be207745864f8b878610347c4c34307553e1e04e84c09f0b0d0c1bc4b0d882e3e0a4fdc9fb1f0a2c341e38aec93f727ec4f883c313d13e161eb83cd15c53e0e0c981fc9f0317b45a840bd817202f42ed4f7f82b60d6a7bec22b0481) (ReplayFast.packedGroup 6 0x155e29b85568ab714dc2ad44d988ca136223ec46108f911fe230847e8a3b17cc28e449788c6125a162c23705890afe11b82be858308dc160451f8be6147a28dc5f30a3514862f985208a4717cc29147798bea1de23b8c5f50ee11dd62fa877486bb08e41ae435f84720d7a1adc23906b50d5e11c835686b308e41ac4f7f84723dfa88ac19d1f1d08562fb8214841f17dc10742118bee0842109c5f704251dce2fa87728eef17d43bb50438e3e410a7c6c5f71f19444e0cb81d0a2231d543a986c3221f3fe4814873e842f17dc10b510d88164392366c6a70d99442e0fd85b90a2144262678502a20f1a1c39e510583220eb27fdc7231ff5440e1b983751d19440637a8ff8a1ff41b43e650fd83a6075c0bb9078a03317dc80c50fb8966163a87cc1a5077543de1e78191200943d638c87449fb31aac419cfd9106543ce2f39034a1e31bc485d48af90be22ba422c6e70e7d20f624384ed095620f442250ef833a0752876c7190e821d1437b8ff88953216425450eb8216043c01341818b3a179c0c050bb8bce42ea874d0330369439e0bf9084a1cb17c40c781fca1c717840b39034a0a708cc82950dd8b3601ec7c9483f913e20fa80bc07b07c243723e9c7d3202e1142870d0c308a120a619885ed10511f2641687c8a1bf01ec86ec5e102ce06d48189034a1b7066410c809903a120a60848828a1b31494569509d8716074a803c3cb2139205e8038816a1af1c743a250d58e9e109482d50d381a633f2868c5f50d8e1dc43ba87250879433e19990cd84c2382a7dbc5f708763eda865c5f70d8e044c3b885890a4120ee424883aa19304ec14b81388a8b14d42a250c781a607ca862c079027d430e3e08824905320a422850c1890e12b23f7c8910fde0c9a800c5e1200142fe2d48740a17b1d14329858ea17705bc80050b98e321d0285bc16f03e142d63e7880907591e3600488750f1942ce319861aa16302640a850af80ea06f27c1c5f108623e0a856c099039d42ae2f8842d1f05412624690489f93162c0e847a98f821ea242fc87710bd212645a8848837f08dc7e441b5837e15840da50a9885e423a853c73d20863fe2852c7b7104d428e2b0855f0759428629a859502de1bb42f085468aab14dc2aa4fd58a6e3f5284fc6630b3201e4243852909594276198841508a1426e2bd858d0e81426605d8d1ca12f0ccc1308eb2a0bf165c82f50959dae139c6885091833217dc10c820f03ae074c08590909f2f3ae414e8f96a1270ccc75b509182ea41e2847c2610759423644887eea117059c0f845598a6e156283fc5e702ca415c81881b8830314d40b3907e82f305e41c986f90e02186a0bcc18102f2009a844c1e120ad421e0bb8026877305bc2f086ed20010ede1db858d077142160ce90838b46074a840c53520ff1ba42a3507d8bce16743749026a0f702647d45079812202240134fdb83ae074c0208fdaa0ef078c83950758e9a41ce1d5907187f241be403906d9156205a835c53508d2150a402c8b5100941a61a18f40a0cf121c431c8b510c615c2832c71f0e46186a415c82d1055418e45d884f9122213a830c0770379417e0b381b89f131c4c1e48f88a0bb1ba4802505b868607622acc17f0ab1416638e8740a0af05940f850558ada06da829c63904ad3f6e2fb84351fb6017410a4fdb8bee10d480e8fdb03ce009a828c34107751f5641687d4a09f38fc72b83711c05202644f88088f6f227c3db504d8e361c5c30d504b8ae21ecc45a8862a0931b1c28d50478bea10e410885d90ee541163aa87530c35410e29d87530dc9410618d8f2ea07f14dc2f48558a07b14dc2ac455588e61552414c8291fe607fa81dc0cb03e540e629b8554a06f056c1ab503583c207c2819c1f120631f043da502f83ba063c7f681fca05b3e440dc40a9831e402a053c0a7001602a27fcc67b1ff140ae21d83baa0531bdc37e861aa04f059c800c5352001409635f90238d86186a810c5a903a5407e1e383aaa03b17dc21a81a50421406e2d48ff6a03307a4085820ea00b165c29a9004a02f21dc41450158e3a404e2d286870e8922ce45a88b2a0231a1c36b41ef824a07ba807c1e30e9a17c40c9834308460fe440b88ab0f9a07f2806c48d098522a645588a8a01717c420881e303f940261c5840690b3216441ec8ab10793ff62d48ffc90b7227c42d5007915622da802c5470372400e42c88ab0f6940062a38fff90b6227c3e181f09ffb086c0cc81d29ff7193c3b84ff98e3217d4338861b0eaa1afc3b84ff7833a074a7fac5370df61a7430d4ff390ee1f4a3e0c8ab0f811f2e3e588b510453fc60ce872507753fbe0ee8b0d1fdb07c47f5c7cb116a1efa7f4c7191fc71bfc7f0c5a10e813f6e0f48210848300f41204fd58bd211cc2ab4fb981763ee27e6c65d0cb6163a7dbc7250ee5195e11a865d0cad336e11b8cda9f6718cc35c4ce1808e03d23ddc8770f75337e32085530e1912c631b84b10d1d0b0e11b80bb05ce0b0a66ec5a50e81336e34c80bb05d60b0a3c4c7890fb1335e32a8fd499931cd43334cc5818a176a44cc3810e7d03de11c889881e703cc00680f6997716a40ea45078cb21a7c283827299671b843a04c7d847231f264ac6410e09321e08b80650b1d31f60ad83851f7d30e6104843c96eb08e41d8835f1f66183c00a82729583117c2748470906f)) (q (ReplayFast.packedGroup 6 0x3e7c444898b043a2952802c1910de24012493c92713b924a638c877322221dda493ca21159e249c494816715b6060482ed1e310c124a68d9871d02ce24b44958add086e1dcc4948aca924f288449381670bc22b1c56d819107a64172493cacf144246cc0b385e1125a24ac5638add1596249c0f08a5522d64002494c1e10ea640047fc8844924f1c6421c87770ee61b0c35f875308ae06440b38407124e078487990010f861b9c3db873f20be1a248f249279252249c88751ed9ff21cfa8f5c65504e544368868456a2d71c64373873f111219c433d916aa3d3003405041ef831e07742cb81670bc2415c2a3885710c23ed43e481ef03f5479e8e687be8013034c066846d1072002243cc04901d9133643c84cca3cb0f3c54651e38f9243cc5654f9f8322059c2f081e121e6221c3e186e70f6e216c82f81b70a8a0f3c038807708ce2a347cf8ad0a3c345342895005878e40128efc3c7037142be1f390aea3bb40943b851db88ca176a8ecc6430e05475e56e91d58ef62b6a8e9c40b08ad474638c9012a39f1b1c28d51cd9f6a45b28e5c71d217210dc3a287730eee1bf48e4c64f2089471e3b9877721721d143aa8753238b193c31a861a840310b407f8200a38741143b851c183c646fe21381fea37b012412e51bb8c761a5430d51b98d1a1d128dbc10103f546d621b90450ee5458e0f19162a3672b642cb89dca36320e43f051af8c7a11fa8d4c7710ee61aec20591a90a2504560f48115041d3e0e0ee8f82a35b07740fe485d892e163a276c5dd09da21742a151ab8e9a21928d4c8510faa07fa8d3c4670a0915b62b681faa34b3ed40ff51a38c1e1c128d0c6dd0e09467e0cd80a29a9f04046a7519d816e03b28cdc48d0a35466680c8894a32f1b1c3b85195899221928c9c58d03a546463208480a31f04040ff518d890e409a8c5c5a923131a243a25187890218f4281518580ce09ca897c4a10cc212948975183812e073a8c0c7190ee145fe04b81d6a2fb15dc2c581d4a2f71a0c30d5179813a073a8bbc68b097e0acc02791758c8a2a2a8b9c09d1f5545c62c681d6a2df06640eb456d8ada14428b6c42303c6446a8b5d04508161dca8b4c0610555459e2c48522a2cb10ec1085163885643928b0c191078e06ea8afc04b08fd226e3db889aa2bb1634108515b8d121cfa256c487020212b444d5057a0ae151a256c83f095941560b5905722b112be25784ad0a8241528acc5df02d61bc42a3502b834a1c94815515784d21c9c32f51558e4a10ec3bc515389de211c3e2515180ba02828a7c0170305453642787d0a297011401f8500a293011c0765147a00606d28a2c72106a21b928a1c61b2283135489fc6c10a3544f6360861aa27700740c151398c1e1c0a42cc4af10b2150a893c1a1224d226e3e7884d113544de34e851709b144d6246851ca26706441e981bca263121c288512f845e0aca896c04508f9227e0d3889ea257063c0ee81faa0c7418c287485d908e2172254c5dd08d212a42a25129833e009a893c34f02b9449611f91238fc2208433351218dce447e353875e8e1b133c28d47078e1a181c383511d9efa1e263c4833ea217067c0ae50fd8fb63df2300c78d0c0143463928772a1531a2c25f5057a00606da7ebc2671fad40be028864504b9409e264850e9feb19841594fb18b121d127d3c6ff0e7d3e7e2d2868d098216243a14ac18c6e11ea45ac2650f4522ae0d388a580c6163a451c4772071227e0d08026913b1bd47fa489b8bda442a44ac5a321f914c622f8530912316a4876488fa1964342444c5f1205d221e2f090268f170d9c3c5487b8bee3ec243bc5351f4d21d638a90a890e7179c82b487187863e12120c63104811a4611b869090df18a45604507846e141a416c5a31f3d07fe2f881fe869b08c41a6434b84620d2a1a4c231069111b622f846c88df117c237447188be11c211fc22b047d14462f685108a8f14d42a345438a6a150a101c5f1040507ee2f881fa840317c410047678bde1d9a28ac5ed0a29144e2f685128a1f17b428742438456090a11ec22b0479207e416881e900720b4401486790ee219a3c8c8770f21016e43b805a8f8f21dc3e34265913609923cdc89b0f35203e44d880e90db229444a4831914a20c23ecc8a50fb121ae4528888908f224442347e791221f9a3d5c8910f551f9644887e48f2f227c3cb4869913e22723ffc89f0ffd210645588408ffb22ac3fe4865916a219240ac8b510291fa645a87e8904320844434839904220e242ac87510a91e7643a879c9023223c40847af911e1eba3c1c8a30f05180643d86008b7b21cc2de486790e216f2432c86d0b79210643785bc8ae321ac2b8479790ce15c23c8c8690ae11e1e4328570899b2104266405b8f2e016a004c791001109963c38008845b08b4132511b832607f62f881fc8aab167c2f48554a23306641084ffb8bea3fea88bc5a921ad436e2d390daa06f08e481b4fd380763f4a66bc23519ad1e3e11a878e9f7308dc7dc4f9d846e3e727dfc2391f7d3eee1c18fba9f5b08d47d64f9984723e627cac2371f290976119825c84b708cc12d447b88c211ea240c46109011b9629d86e482bb14f40ae42578466095a12cc23304b10956119825484e308d41384273846a09ca15ec237057909be11a826e84db08d4136426b846a09aa2aec5370ab9) (q (ReplayFast.packedGroup 6 0x8cc2e685c90b0e17dc2df857507fe0bbc1be8389070e088c1128b9702ba40f404c8089028a12040648b950a062e4c01384e3123d4b165c085870bee15d496283ff070e4752962cbdb171947560ea822297b70bb46198bdb048a4b1496381e3259210ac0ff87cd0f824752965d2cb0e894b361828766a3ab475450d52cb8e8219c481452c98bea2af2946c6ff25194b1e1228aa6a58b091496252c3a5864b162fb8a50a58717cc0808ab497b70c0c5ed4c1780ba04625edc2ed182d2e065c082ed17b54b0632c878ea57f00d411e52bd8be617dc0608067024137c621986bd18bd313e6f88c4f185e0a3c5f352bb8b521d1295cc36f1d4537c66f88c3d05262f926f8c28b05322fba1d4c16f1be10e9e1d4856f074d4ade147829519694ad62d285a901494ace06082c081b700dc2368fc301b54ac60178f7ca55f01b4033851ca55b19243129249255700d47be45fb9f9e11fc02282b28bf317e42fd86aaa5530204953c8390f3d41be1e3906ea54b1d3421185e703ba446c3e687c120da22a40f983fb25470b4c3af52a18b1a1dc43b98659076609ca94fc6df06b549ae01f814124d54a761b783651ce94a6e36284930a354a662f484cf0d664a5e23b84fca52b12dc31b804509014a362d4817f207e4a342ad415982b202fc0135293834a10d410e821483a31c4c331873682fb168c048817d03a14a4668f8e7905b63cb2947c2bf058a02ec17e4cd98db23362946c71d033a4a2e3a181d51de7011431b84b708fd3bc628d812102993b7e171804901e93ab675683c5078e275a756c9e9079e2a72745c3dd07920f7c4e44ca39d163a44732828519453a2e7458279052232b2745cccb04f63b22652c237046a08e47458ef11d5a0c1c76f4c9d8022007c0764c9b993a0a3c141829b1935327664e829504fa329264ecef319394a267818e9d05923caa943c04101494a16005801703094a0e13e82831cf14a0631f8258a4ff1cd469342118436084293ec0d3027d49ee32182569d871bb476152798d3e0b0a8a4c2d91e1502f605e9148a4ef165485d52759e223c741f98ee09d8742840b7880390c2200c1bd4ea9856e3b0a739ce731d520b347405239856e2b9a78bc69f057d3bce1448e5a9d870cac7334eb194c248e45344e8995fa2cac1a18b189cd339a47588f1705923a22758c2cd05a239d2734cef31dbe0b5c7344e8b9d160c041898eb09d173c5417f8ec29b5349d493b8e8b06e636a293bc37106de376293acf451ba60dd474143b98b2a0ee2939c63f04ad49c60238188a30b179406b81f48b5f19648c241f7959603444ca41ed83da16bc0fb526f8eea1ddc3919044a4db10e47d7526b816e03ba934c0bb01dd499e026855ca4cb01340288556a4c7182c008861903061c1481e45b38fa2213c3e785f10202121c3cb85b30a2149862ce81b8a4bf40e492f903c8dc70d6437186e10ee5497e0278182a4bb1dec57f504b9f9a09ca09cc0d30a5604e25b8c5ed03221c4c2ce848700ee487c5b8904a9f1b3e340d1821710f6175c24a851c8347162c0d1851d24b7135c01352598a42147c2c585d7042d3f562cf8fd4a4af167c26150eb86060c4471150638d7a121c26490630ecd3ebe91d90eb2476085410981a31f5d49568328776a4a7024c0458026a3f701248fd52518daa1ad4812524f816e046a926c6c7099e1b5428d86750cfe16248e1524b8c0e0d62924c669248f20843f052458baa13f2921c57b0b161302920c4950222147291fc2d71cdd42a604d90a8a47b43fc1fc523b83ce067c1085239868629ca91bd1b108d948d63bd8a4ca217079c8854f898846064c7c481e3019f202c7f982028013033c0045233a14205bc90c52318f3a221287ec33f0c5643f43f9522f807e03ba90ecf89243a45b2916c5d50ee948ae0c8818f14b144a60d19128a05b059c2cb81dd205948a61a1842320e23e22913c5790af6411a8aec5c70b8a10e48ae922588721dca911c5790ee5419e2f69066a4430774872521f8b3a01dc8994f8983263e22802c16b200948767f9880aa43704248f0d1e1040537c63788df09f13108c7c4502d832640b488d485f8a8e217c1bc47a38fb61e8a90cc85f1f09485e37586e915f148563bd8b2ca41f483c90b92151dc5485e16482d51a2948561678d1ea41f39e49078e6ca4270b2416b8f04a4230b44796520f85963422906c1570351482e02692098c860972903c42d240b10842178a74a407063c81690e4a40316542ce8a028ca3194c328858ea3ff165c2c989fca3fb0d0c4c851fb8c7e0bc412e51f98226083a8fbc5f70bea111a8fac191037147ce2348544a3e303fc6ca51ef8e221c4c58d51e596aa1dec5ab50058bbe4012276c46909d9478e45987fa90bf217c400506f83220d0c212871521aa41bc1d551df83c247562f381f299c7338c63981311a8912be2578ad8a2d70f1c83f513f82ca477a386c6c70e19444635d86cea21f077483e4f9f83e2249e3e3881c83170f7c6ef41878316003c0c344af94422b3c49384af13b912ee2d28687097512be8ea874b02ce17bc8d985e10a6a3e7c38e9013125a24ac5688acb03c243cc87888870f7e1f0c56286e71f6a219441f87b70e7e1d048b184c70cc21a24338867b0aee15ec52a8a8d043a10d403d898b077612bc1a885290c3644fc56b4f9f82ce17845638acb084a) (ReplayFast.packedGroup 6 0x29d63128649199129ae5d5844916c204c419f4971923e4afc3ec87f1089225c4531c127067d293e02a808092e3247c95f87df0f3a00d406585f718820c7c5fb841916d6049402a807d03562f440a68220923f2f945f883111739239695e80c125aa0aa220cc2a50da90e4645e8766863b239483c897081ef02c45cb80f716e64b4c61940f795560e445ae80b105ce032c2f985f705fa0bd420c8b65044603dc2c180970036008401282a902422dd418e441997a217d42fb84431f3a2f741868b9a81ef1a6411c85f716ca088c04b82a9056618cc32a861b06a203dc162431d863a10622c1c6cb149d0c762c1830f0639160e2c18c3488332eec62f830d18810e4620c8aab08322d7405882e7019617d417e82f50d3208dc5318b3b07221dec59c43918be62ccc2fa8b3b129a0e448148679055609a432c891f1be1298e20c85f714ed10660588b69123e31442fb8a6b083e10642098a6294d717d42fb8a75160a10445354a758bea17dc206841714e92dce0588c5096d316142c38b9707752d962fb8224923f17d42fb8440869709bc00d861a8603312c2278c32816316142fa85870bee0ffc1a580b1048a0df41c38aab172e0eec180891f0822104c52943018be617d42c385f70aea110c08e8bdd044605140ea40b181620ffc2fa85f717b602c45f28301061e0c1c5f18bf117262f7a1a5c34b07fe2d761228aab0bea17363be8abc888b41e40ea434b81620ffc5ce8be50bea17dc1868bda8163173405882c705ce08ec1ff80cb05f20d2c5ae8b64869701c41b092bf0fae1ef42c385f70aea302c222834b23aa2f422e6c0b106c20b1c17392bf0fae1f8c1ff85cd0be617d42fb8443186a481c18e8c410d3e1b245c98647178e2fda18ec321063a2eac95e8bf68b9b02c41b082c705ce4afc3ec87f107fe17d42fb813108860cfc20e858318be3e545c980c1180a0c245da458386220c2c5da92bd180902c6173823b07fe032c05886a70b060be45b485cd015602b42fa85f708864b547ca8bb5061e2eea5b4cb69172e2dcc1878f9516f12da62fa85f701822d84221830d16e5173617380cb047602c435383ff006a0d8416392bf0fbe3f1417c85830bea17dc2e680c108862da42738b7b061a316a5bdc0c1176d2da62fb80dd0246049c1128b9a8b9b0d8495f87df1f8a00d42f985f70b9a03740918127044a305c5cd45cd89b6139c2748c611de6011463185cd093211fc30282c48b9b4ab47ca8c648b070b9c1ff803506c20b1c95f87df1f8a02c45b585830b9a139c61d45cd8bee2da406e4583815602b496a8baa8737032c174c2b505f102c62e68c3f05ce173417480b106c20b1c95f87df1f8a00d41ff85830b0a161c2fb857516d62dec06e84db17a2088c1128091013230ec27291af186d0d2e1b0838b06fe30bc6218c2b07e60e6c36c834a96f717dc5b4c123044a2f42174cc3f05d2302a2e6c2e704760ffc0658b5d16ca0be42e68c670bea17dc2218b9318ba0c1c60345cd8bea17dc18785cc96cb17d42fb82e916ca309c187844318352d962f985f50bee110c6558c1b060e2fd25aec2e716ba0c04065823b056a0be418285f30bea317c17f8cab18092d761ff8b968b9b110c62e4445972e30d2173c5cd1716173422283ff0be617dc1738c0b172e30d418c831317562fac5fb45cd888a0ffc2e68b5d0be617d42fb844316ca0c04186830717dd10762fa85f7083a106c2078a7496cb17cc2fb8c1b06060bfc5da8beb18092d762c185850bea161c2fb857517120c042218b8e8b9b0b9c2e68bc5173117362fa85f71726110c5c28307172111166198b5d0be617dc5b482c718662e345ae8361170600bc11e87d70fc61f643f885cd16ca01c42f985f50bee2dec34f8b930d922e0432382ad067e11245d28c51088a0e646018bc780ae08b25d2c5f50bee107420d8a5296f72e3462b4b6982464b3a5b2c2f705ea17cc2fb8ba5016e048408e806702862f1c17f8bca96bb2e3461985cd0be617dc5ae82f705ea2e9405b8b7b02422da403382ff16c92e962f985f5249232ac9688ba505fe2e7a968c30306122fd2924cc2706062eea5bdc5f30bee02dc9244b5d971a30cc96882eb17322d742f985f50bee32ac5c2830916f6030496252d1971a30cc2e682fd01764b4296ac5f30bee4b12968c5f30bee315c5b78b9318060c245d992c580ba04825c6cc33171a4b4496252d38896312a968c30b06222ecc2f985f7023a050c95e8bc6a59f04ac963c11d17654b1661992c5171949260a08c16847f18943249249047d4b162f985f7060a0c2c1888bef97ea2e945f5c067016e04825e2c30b06222e1495e8b7a972f17d42fb8442949f2e4c155491f8bea17dc527891f15512e0e2e68b97178a2e0a5edc44317d52f165f28bc517c617d42fb844306022faa5e2c3ff17c62f9417b86cb060a2fc25c1c5cd172e2f8c5c185f30bee2f6c5e28bef023a4b125f7c5870aea087c0eb8be502822fba5e2cbe30bee2f141128143258b2f945f7c30317392f6e5e285f717b608845f6c14705652f6e5f785830bee15d45e28221028e2fb42618b63094e2ab25cbc5cd17060b9c5f44b938be617d45c94b9597be0c245f24b938d3e19643644b818be617d434f864f0d9117362e682e105c62e3254fc0c11f29247e2188a9e8b9b2f6c5c692c517b62e041228251049e)))) (q (q (ReplayFast.packedGroup 6 0x1c841ae52df8132054a96ec11d1a894b6e0289174a5b31a6416252d788fa11ec7e780450c6e0aca63bc33318ed4b56026825aa5a720141d652d1816e045a967c15b06b94b26135826d00d63f32963c0c705894b0e119823705e94206840842b08462c6a840cb2d08622c02572c24505f927ce2ca908093d727cc4f583d315c927ce1ef83c913e54af631f825aa57315e42bd83ba8dbb1b743ab52b78c0a184c38252ad80ba027a950c43721a14a0630286130e052aa63a6874b155106861db83bf03420d7292dc64100962a2a8dbc18f236d49263928776a48718ec31e855c99b317c466c52298b2a16645a05211a43a2a9a906c699057d45de04d9176a41718fc12e52078c06096a8f9c64304b547562198427165946ae37383410725464e2f9848d0f25463e31b86cea2cb4594159517b884e2d728b4c43708ad45968b480a089df1aa406a84eea2b303e4291514d8c861c128a4c233071d44fe07f81fea26f0adc1fd51338016003408b5127899204040fd914d0a21444e33a867f20892ba637586e915d1431e23185390b1d3cf607080e7004d3c3e2d18177222539ce7398f3d05ae0b247874f3d9e7a0b4477650af8c0a183434750558af2464a824c239046a0ef27e4c57f0a760d741de4bef833a2fbc0eb4f87859645227bccf271e6215046e54efb9e4e3ca42718f2c97d715dc7e44bd181322fac5e84edf80ba00fc0514df1a0da0fe26d9c5350bba2102043c8ed11d6009a042c17f230500060428001010d33660f191aa999306748bf4ca3872e0e3c36f835e9937175c1074c678bba47ca1a5c235069508fe147823e83a30f440e84c6583c648a2631c5e5218d31862cb905498bf064489f4c5d8b3a42ba60bc5c3182d12a62c984a8980f16746034c5b87fe115a62bc293256d31561b38cd898a30dcc95c4c4f85924842626d20116a908060c98200988716748994bfb8bea2fea1fbc64107ed08460cc8210988301ac9504c3f81763b7a61ec1a522c930ee2cb9158986f17d4824424184560902437c03710dd30d61c6920a985f148428f849524b530ae391871f208a40943ba47938a6e1e4a613cfb50be21d3480581e30ace219260dc5db182f030c89b4c0b872e0e3c36f8702980f1c4c1e98736980b08640cc81d7203241e25fdc53908c616a438c858e97ef3d7469384e91ead2fd62cb895c97e33d741b38f7897df15e41de4beb8c2218245d5868e97d30ffc22e4be78e324aea5f2c4610c2e18242d18557207205fc3824be38386163a5efcda91bbe0d8c6d94bdd8b56163a5edcc9b19452f4623084630b4e13025e5d2431f512f1634482b097832eec77d82d71dc12eee16482d11e412ee694782f6976f169c23084630d163e1a5dac5f50a72118c5cbc725172d2ece215918e975b3c9c6c283031dfd2eae23084630132169c25e4ba588ca118c8e744bb88c2118c25d4b9f83c2221a5cec5a10aad2e662d4853908c61c745cbc19d0b1d2e560cc9020972706941df4b91886e3fc25c7c24505652e362d291b8971705bc2f08fee971316a485c4b8585ae3c6a26bc10d09ae14721fbc55309010fd61fb85bb07e92e0e90681570016060a5bdc67922f5221e2cb88868d37193c34d861a96f303045bbc69f0581120e025863d09052dd6005800d02412dae15e82bf001a2daa5b9c061013d2dbe00880f496db01249404b6b8c0a09625b4c0bb05792d9631c804904b12d8e32a826c86030c0422480b108092d8631a868e96bb078c8724b1f8c720a9c582c04304b11076152841c94f31f7c3ce807c94db1e743ef47d98f021df45ac458783c241f22c1c1550699107632a806104e102c605885f50bee160c1ff8443083a16142c388e50fb20df41dd441d8bee107453c8433085229b253cc5f50bee29e42138b1e956f19641364a7582ea449a535c275175a2e74149829117720b9c5b045838b0602c2529c06704d528660a2845c9417196436a47d984ea30d4626827f052e0a643ec8c0492e32fa461982771805247e02080a2869719541a548e5989e25c448f88e5185d25c6627827517ca2f9c13f829717be0b9c5b1491f84ea09dc145828d17f60b9c5b648e584f20a4413a8c4f17ee0b9c5b5480f80c209ba3ecc26d04d619540308b768f1301841354583989630cc2c1827f1805160e13a8c3318960a5c14c8b6f18aa0b9e03080f78caa09ba058c2c706c202c407b84490b060b9c3c4891f176625c46198c4b067e23943f9838d101e2f043ec872b0dfe0fc40b38ab892e317cc2fb897091cb16142ba88e492e3282c0848a18923f03dc058845d0162160c3c48989028a02c407b858305ce1e2422482c718662dbc19f87f312e2203c48f49718b061f6248fcc4b06c216142ba872b0e820fc41c681b1178123963a087d9a5921dec55d47898be617dc09192c3258d0b9e05882e701960bf417a8f9d01620b9c06582f505fa1a642c180f708920b1c1b085f30bea239448f89710f122e045c986c9172a191c95f87e10fb220843f88a63187a18943bd86668f1311245f88c41257e049c3c44971858e239448f85f30d7a2ad248fc5f30bea17dc5298109156d23962248b9d17564afc3ec87f1160a0cfa2c1c0f701620b9c06582c706c2091417e82f50b06239448f92bf0fc21f6441087f112e22eec5d68bab14ea2ee41858a6b054a2e7a582c135176d) (ReplayFast.packedGroup 6 0x3e497d5079822641e29c3c30b074d4b7e02e924ea3fb079c107514782d6451c61d519f83a6467c0e7517785da2d92238c171270e11c2858c99523fa263a787c6350e721c125f7c017003a046a5e8c21f08b52a2e545821f01324c6c5f79177039d2a2e545821f17a23c3c0cb819b1e7a4b7a787c21f20f52a2e5f7821f01324c6c3058011151602642d38fa90b1612f25f7c21f216203e404c8f0f12c208d411c81cf27922fbc0bf8913127a24cc7c48940a81708cc11a82a89e1f2eac7875407928624fc4b28935243a2452536ca6d04813c3e10f80991e1e501c79e819b20f5502606082c4a80f087c96f50ad843e42b29e7c2b3055601841394e05a79e3812133c33104cd2f1e3f187bd178e17f41a652a78c46129400092a708d9501695e82fb04a9500e2ca8af8a08f086c0cc8719208d4ffe823857927fd50062d493ff83ae074c02e804102b14ff602193fb8c72096a9fcc21b08b54fde1308a9aa7eb030415e53f387a24fc6130832b1d654fbe29e853703114fb610d93e8a7d71b7c1ac53e9886a116a83cc1992032083c0a881e720f14f9e0f181930846080a96ac38d25a94f9602a802b024a02029f1c8610f9207b29cbc05d0142003408d5291a5224e5a2acc5a30ab14f867a68ea306c63d829efc343078a3afa9eec3c504c20d0c75f53b18bbe4ec28e3c4370e4a16848e353db84c20c9a9ecc70b173a1c129ebc28f25554f5605680dca7a739dc74882831cbd38166ff8e01053238129e8cdab06da3a52948d3d125220b5469a53d185b60b5c68f53979d3e4e5c94853cfa79e0a3c1458e44a79f38c41498e28a79b3f3442e46a18d420afa9e5c16511114f260cc821b1f5115b64248fb50ad94f1e29b853b0e15423e38983d1211d14362b1850d10811de639287788b771c9416286a10ee116d62c5820e823f16ec2da811f04054f16252846ca7870ec42d753c185ca482a9dfc35706b2005c3078272a77b078485d5091a122079c60253bb8e32462a351c6a305814ee610f8cc8a3b347641c953b78c6a1a6a9dacf990ee54ece0d383baa763059c44453af83c610440ff53ad92764eae0ce871d20914ea61e184508d031a1c88b46778d0219dc82253a7802a0b12451c6fb0b42228a0e8c59903a1305e2eb8c1698cf164c6334edf82823b7a963c6a3258d0c76471831ca4c7008c93145b38a5216ca831c52520c5068e0cf81a2a2d706448b548598b2621628dac7252369415e2cb9056907b149441e4531806214c28b3d1670eed4e963878766a7471aec3b353a187064e7e36f870a9f6315dc7d84b298de22ca29cec67b0e854e6e35986d6a7330bec95e82f4a72f0b64684532da4124cb412e53958d120aca1adc53d0a760d6a43ac3cf10e94e4e5bd82b2a71f01d49c753918b4240fa9c7c3cf03794e3600d802108c6045c28e46738cfa19cc30d5313848a027498944d18d6e140c26892c705f5476e29c91daa7171b1c9c1530f9f7a19149878480a3b347641c7532f833a4cba8a4c23922914e2615386d6a70f1ebc41a538580e207529c1c4cf0a3d4e06418887ea6ff3f0423751bf83c646fa9bec25105f90c960ff8325211a1f429bdc725086e1dda2b6c1010ad946fe07f91bea6f3133c61b53778d8e30ba9bac4930a414dce21681dd22354dc68219024a2e315e48b8536f82ce151a9b6c0cb02a54dae008802303054da681e855d0b3e3f3a9b3cc2b0ee54d9631e8a8a9523057c0dd49e1952227341ee89e095230f7c1f38a90a6c700bc3158242a6c311a4501535f9e7a05221fbc04f07ed4d7616d8e3287cb191424043e382be41521ecc3d907c60f944e3535b81f205429acc26f07794d5e11c82350781402e7da900aa6ab057c87953538d6e0bf2255c4870a4a12aa847c193085a423a9a8c63d0c7640e285ac193085a42ac13090b4a69f011c0c2534d8b8a4d2e21e8772a5ff1a2c97f534980e2054a9a3c19304054d160af9182a68710dc22d5341812e054a99fc18f1f2607ea99ed0ff07f54cee02e8026a673430c0f95187a30e13fa99bc09703ae4cd615982a9033647aa999c5e501ae07ca998c0891e7a053a997c44307754cb623b855ca6571be4372532990ce20725d9c1e317654c9e06881f2a64b16243b8532381f2032c0a7518d8a4a46324f9c5df13e54c860af9084a63f4874516531d88e612fa98dc0eb02a54c6605b8152a3431c1c2ea85c5234211dc31d84fca34b46944114c958aae325481e531780d2163a8a9c0d322a6318a98ac4690b2a17742a153138d160aca988c63d08f54c3e0ce917289b31a8c26c5127820213242f185f103c610443a681ff224e1f342b38840a61b3dbc2748d30a61715fc3b8449188c61242893c5f1224d4c263928770a24f13240808527224e07ec2b188410f994c1e34586d0a60b13246d9441f883e105c58d5303872e18ec6054267865a2a32045c027113e099c045811100df12540375301856a0bd297fc09b0985409e264884910ca158c81352fda5fa2c7420f8b2ca5fb10442158b3aa5f71b1c28f52f98c16186438252f78c0a1ad416282f8a5eb1ad432182f8a5e701248f951a38c06468a978ce8d1e7e0da46ed52ef8c12185c38247298c22185c39490c6a5db0aa466b82b2a5d70f4457052e9801603c2973c0b725c545662429158a5cb487458a52e380ba045a970c3bf076e)) (q (ReplayFast.packedGroup 6 0x1a5e43680d101aa2902310c7331c2d092e72982d31c3100ce16394a9295605cc31087af0c7e00cc7e3802900a2010c34b82cb1b36386c6468131106a38942a089a70ab6167c2d086b90c1a21b44c6824b0d1e385c4d0c7331c3d26364d080d70dd626324d0c6eb12e521b64d080d712fd20d631f838924f61ae413a8613256e1c2c39586890a7e52bc70f4697a95605cc3d786210066010c0288029295218fc1638cfb18d61a5c681838924f61ae413a8613256e1c2c39586890a7e52bc67f4697a95605cc3d786210066014416394a90dce1a5c20347af8f5e33c41648cee8f5f0b541658dfc8c4333e41658e1880670b1ca54863f04b209d490583612956529c1be803319ee340c67a86d90d2e3f3c8ba84990a7e1a2c67f86210e661ebc33646979a060df467a863f058e3f1c6758cf719f600ec2a0862d0f163f4c55f86b91a0633ec67585410d2a1a5c41a855b0aee146c67e852b0a4a268a41ac9a70a5633f2019d4a9058e482c31f8fc7294e09640b982cb1c4a366c41a86951c4600cc29f8541294920d6163863f0d7100ce0b982cb1c2e0df470a94a90c7e0b1c7e38d9b1c4a0d8436c8033106a3f3c70d862d0f163f4c2728e1c906b09d424c868b1c3e188432487330f5e19a20b9d4ab29520b1c7098cf3059e38ac6ff863f1f8e367401986b90d2a38d4a588e3702e63f3c7de805122ea12643458275241614fc718836106fa18843248e271c5219a436c87330f5f21fc43686f282e70b1c71582cf1bfe18fc7e38d9d00661ae4a588e370c1a38b42a094b3134e034406a8fd3106a1ebc0b98af106e638a20b9c36106fa05cc0aa8e26a96738dc716862d059e37fc71582c70c7e3f1c6ce85410066156c2cf85a12966482c1be8e271c521e2c7e980d501ae1cc44bf54b38c5a18fc7e38d9d0a82010c647840706fa092c7138e290d1e1e2c71884a5157d52c6309838924f6529c95b870b04ea0144021872b0d1214fc7168c8f1c6252be31184a508de52b69c0866ca9570b1c07954a9858e38cc07994a2a94f0e2490454a5a2ea386a719ce3305b20b4c7094e339c420b2c71954a399e634041668cf09f1f025c7c754a19f7a156aa4fc1671bb552768528450a8e710440f19472a373169438e91b8a36318c423791b10481526e7058dff04f6323a933c05124cd526661e85d91f6d40b620b83cd2059525e2f0816708222222894d1290b1d525624385290a25524e2e8918089df132427750a78e32429a3bfc77f15f952461968450a91f059c2a2548d885244daa45c4870f0d52262f0936ea45b1bfc81e5167a45a459aa43c6ff272111561ff8454a90b005407754838d1a4f12a40c6bd0ecd51fe7da91aca8fb16a484844ed8b321ba427650c586724312219c0ff086607faa3dc33108a151e68df8feb23bd51de15b8e18a8eb025c0ea513f883644fa3e5c4510f9602a279cc4691e7151ce1eb816b2405516e0c783e128b551c687f9444a8df10a435e874f0ecd44360ee910ca78b16942614e8f9d1e3b1c13b8f1ca5ab190c96a4d6d847208d41db4d598c464f12003c00700060e741a685fd045931d613a827905260a446ac8d6d05ce31d2239c5e908e613f223cc38106fa0dfc2ae84750c6e11e48b2539f8e3a16a488b87410c6a4e7a7d4c09d1f514f6e19993daa8db483c17a8acea8d71c747f054699afe3bdc18a8ec69607105c2088b02a8cf006400f811a9ecf11a47b354658e26064c21185990202078c2d98202950b1bac3788a849ccf33cc0928c8e80ff20e43cf807e972f17d45cb48a58336229259bc2d31ccd2ba65748b370de22bb2a31c19d033210f2a30c6c72301517e38e918aa8bb1c747f152138d423c5c3b84c4fa8ba484c6278ee2a8bb39e474f82cd1cd94a4e0899292a8b701d42cb8f9316b951660538c90a207376c8818f609d0b51641b383711d095166746836b1e7d4ed621b8725276a3fc2a2bc5f5086e1c942c785d10ee51a16295846910b10abe342824d055d4786243852902024782a2ad2bb0c6a2e22401c3d702d6200c61d545383ba43c485b900b8ac2402c3df50b78bc242daa28c02d0c4212942a0846f270219aaa27c71d0775445680d911500820622980c1e123be0fec0659300a89b0bec8908392a897477c1fd80cb056a0bea90dc48724355126213917b21fe44da9ffc4390436066410893ff04295006a008214a88f179c9e5513783c244daa22c74d226d510e3a681d8a8831b9c1ca543f85f60e1c17c543d80da09baa1dcff90ea646020dcc19107a606e2192c109064950e6359861aa86f18cc39f54358e321ddaa19d2430aba40f427c859f22bd50c66d08e5706e638faa17c637090150b627184a308d91e962a08abf0f4a1bcaa15c6b70a0150a64a6878112c9509e0ee90b4896f12dc83040b981da02e41075425802a00340514ea385ca2c7a1bace2b04ee383a1b6c3751b5a3a8c1b68e8486eb0dd46ea836b1bd50dd61ba83691e99508e543877b15115086504877b140d507e3bd89aaa83b0054006809ea8373c9c74c82771da15066a0c8039007a378aa0ccdad00763a62a0bc6d90699505631783750072090a536c03114da0202a09c62504852f1e1ce8bc6a82309e41214779834a1de4a07c5d9042d47d61e691f4a81b1b1c83291c2a0c318dc34744918b364182047c5a70922009c04784bca793) (q (ReplayFast.packedGroup 6 0x2b3c9ff8a5503c61d342138cfd13162afc56d93e70f9a1f3c51087c120da20248ef908f01a60fec5468ad3249a04746ba8d7f05fe04c439a8d6118f60a946c84665925624b43138acf27fe29542138cfd13162afc56d8437158e3e249f38ac50f9a1f3c3e0906d1012423c546866508a6288487991df2886057c069834115a60e3c926811d1afa35cc39a81311b122c7c63c46658c4e2b3c495892d27fe295456d8abf27ce1f3c404908f151a1f343e08713032633f44c58a2128f243cc069815f15a645e49268ad10cca2b5a67ec92b125a189c56793ff14aa2afc56d821f17a210dc5638acb1f124f9c56287cd0f9e19bc404908f151a460c042815f13e62b6267dc42703c633640ff8cf9898e4f2267ac21f268533c638c943523921dca675c71928764aea670c42d288d323675a8d73062a3b8a41ec46910792f2e2fa8ab729264b225e3cac515962954a398ad8959b013c23e4a1d9f26458a41cc4310e2a06443a7883089ef20e427b8a1c959306449c743a7a0e20e9a561c26d156e196c3bb4abf81f2042456b86c725f614842ea932494af1ae43674a4f842a084c2c685d92449287e40c8809074d273e3899426934318d4381860f0d1d1a162ee8684933701d4874483982ca20e24c6d1a508a1221680181ba90ff078c99f487d843a30f241cc167158520c61a190768ff307740c7907e8f5b2b744ee8ac7144241bc565479f82be3e12379c6f315922b348078a568de72b1c52a921d159519ae0ee92028ccb16642d946278f022b6a310c55f20e517f63be8adc89ef05ac0b28a1e898b4364568447180aa129404092310cd9092e1b3941682e333ac12582cd02e237fa1f2c51d0d91094e39a866c82e718dc8af417182e6092c1668e2d09ee092c16682c70c8a01447de8fc704ba529c13a836106fa38a471b8d9d1c4e055471782531c620a9c1518c8f1c1606c401687b100ae1e643d6808302e2126429f83e484a7055436c862704ea1ccc1298c8f0542382c325839d0cce0d343fc887e84a71ccc25381b10cda220c4088fdf07e105ce12582cd19d605cc6ff407f80aa00c431484a3285a04b403f417382e6092c1668e3104a613dc12582d3059a1a9ca5182c70c723f1c0188629009246f4a53836106fa38a46ce8e371c4e06c42a081550d5211c2129c17304960b341298c8f058e2c7c718425399d6092c1668dfe82e705cc250824b059a38ba0b9c4f704960b4c1668ceb058e05cc6ff8cf300923f74a538361070e38dc6ce8e290e6613120b9c24b19d605cc01882d3059a37fc64782a10c420c54705417389ee092c16982cd19d60b1c0b9864b1bfe33cc70580490542529c7148c8f04a638da0b9c27509ee18a412582d3059a33ac16381731bfe33cc3108049191e529c7148e370e6651443358d9d10fe0e1c37941738c52092c18a85fd10fe2214418879d08da136c13a824b059a33ac6ff8e0b02e60a840918a4f191d17f613a85fc8c430b1c6ff8cf31a8a010c67a45fd8c5219a227bc24b059a38aa262c03b0c521e7c3d288370bfa221433242538e6618a4018829d295a1aa4236424b9c2e131470d862904a612646758dfd0d4e0b1c27b824b1c4a3864310825504ae013402186391b3632345e58e1f06e60a740d889c684970b1c4c686430c420964024824a89ef38646758dfd098a386c31482530932188413a86a7058e38cca518049294e38948de86391c3e1ccc336887f10621e7c6cd84f7191a026c04e94a90aaa061a3cfc03b157d188631083870076366a262c253093233ac6fe82c70c8a01447de825d04ea0d8470b879f191a2c7c1508e1f1c12187c32586691c3221f4a53837d0fc61ef47128e150db213123cfce1719d637f402882c70f3e3894a538e188f3f33ac6fe8051058e19147de827504a61264353879f1c120a8c7198e1f29461ccc70c866d1f8e22146cd879d005a06c44cd479f99d637f402882c70c8a09741b08fbd04ea094c24c80570f3e366c01681b101061e643d88e1506fa38623d8c155178d1e7e6758dfd058e19147e38e188de720c427b4621870e0e246cd8e25157e0e24712854106fa38543c58e1684a733c46468ceb1bfa1a9c1638e331c26528c0248e1904a645dc7de82551c3e386c1c384a50536366c70b81cf0362273a129c2c719d637f43538e332946012470c94a71c4a189c6788c8d04ea094c7e383870c72191470f8e1b094a13dc41b88850c4219b227bc031094a11bc6ac853f09b6062400e8ce084a709d41638ceb1bfa1a9c71994a300923864a538e250c4e33c46468d9b005a1e7c70d8fcf07ca13dc29f932d06c20df470a8e1702aa1b640d881710f5a1ec45e382531c121bcc15189a08f3f00b413a82c719d637f43538e332946012470c94a71c4a189c2a08cf910721e7c70b81b10f16266c70a84a506fa387c31c91bc99f30b1c6758dfd0d4e38cca5180491c32529c71286a91fa533c66758dfd0d4e0b1c0218b1f1c3e187c7198e132946386467882a11c120c246a18cf582824672678c2c70086529c7128b1f1c3e3ef412a8e1b06c20df41c38e151b36385c36c803b0e661e942508e1c99d70b5c1688e1295e30284520c01501d9266e041800100aa048c8ce8d42931b0b1c32191bd1c66528a125c24b19f121be2a080370f1621ba436c045235d20d601584e51ab11ebe27281331335) (ReplayFast.packedGroup 6 0x205e0f08f9f21a91eb638a874f21aa205c3b343af8e9e109438a905b20da22dc3b3881d1fe62064404834303264f9c18f83ae85cf0a9417345fd8f5a0abc8eb85fd159e29ac7188a21043e086c4c58a5516be2b1c0ce871d077a0efc1a0840b159646fc7bfd0ff28852d7e3d682af0bfa2b3c718821b043e262c5af8a8d14d60ccc1308add14aa10c41cc84471d6d3afe7668e5f06d63afa718c2af23ae1eb471890bf0e2e41542d4905920123dfc5628ac716be2a3453593dd159540263d682af23ae38c42d49059158e2d7c5468a6b125a24ac8048a552122433c4c55009855e475c3d68e310b5217f4567905903f2400a718c2af23ae1eb42fe8acf1c62406c81081992007111c22d4fdf8d5a14027c9ce5f06d23afa7c5cdb904ee3722718c2af0bfa38c45674e398bbe366a717c19d18fa0ef2535ca6b16bf0abc496892b1c5d29ae15791d70f5a16a471b8e391f162b443438a6a95a3067440781d694d72b4415785fd159e1eb48eb85a91f161c740ce8e390cf62a3471b821f0436262c52a807904de2a34005806700c201b412c80ff14d62d7c2c74f8b855e475c3d68f398b5238dc1364e39855e475c3d685a91c6e445c1364e378e3619c43a24e33871249ea718d00908b938be8eb915b0d121eb4716d18b193f1c6c38b8ad38dae46ec36a4a9181fe07ea0dbd031036d21d60c8887490730f1c41c47bb996a329c13b8c9e8f5b0abc4ee85fd23ae2884716873f22b61a1c5468ad10b361eec56283db0ff2295454887ac8f77277415791d715ba38b439f868715a2166c8ad8a8d00f628843dd8a5515a61ecc7da916315952b4e0c781b7037a059c1e78ad928d62b1a3ddc2af23ae2b74716873f0d0e456c510874b0bfa2a4456581e10f752a46567871d086a3f8456947bb93ba2b442cd8a8d00f62b1c0c88715079e10948398341151a0f3c0c88b6304c221d4653880b163e1eec54883949c5b1b9c51085e7055e27748eb8e2d0dfe46cc56c936f02ce4172716ca210bce0abc56e89dd158a05947168a55111210ac5654e2d958a0abc2fe8acf0f5a101c713c43508ad38964028f8a9c47202c3dd8c429c3f183c3938dfd86ba0eea6dac21d08b5356621593ca9857087c22e46ed8dda0f249194c078892116c5e884ae95a712bc22d4abf878e38e2379c3cd03221996871903120bd189e0188d5888f3087c8bf44018d7e1a921d5c09704490abe565840115b619944ee892d12560eac52a8627159e10e422b845b095e087423c8ac707a606443898a211316101c2108f1d06661bcc54687b5100e37f490f8c43075a30ac568807104be0aba379c42103c21d341e981910e261f048368c6321e62b4c0af8fd515a201dc62187b307f60bfc96944798e4a3edc0d2924908f217646da83be875710043138acf0cca2774495892d157e063c565874d084e078c10187cd0f9e1f0483688690f6e20241d584370e4a45a470a845b0ee612bc2e283f906820eec2bd84070e0228849aa903c87572b2c21389dd031e07e456d8ac70de61c4c1e9908f158a0eb41d58a8d04be0d0470f8c4324c201c40af82b1072619843738c069c3f078c21383fb05fe3c7470ec4531c51385621b92490d8646d2704c67d273537f621c8457244a1ddc203875322261b0c812824d279d11e63928fb7034a0eec92484070b8a1d4c23c90249b6b4b0410b4ad78aae1bfc0c144c5803600940d490c68803100439f8689098919de378816b18760f1c90c4513886e0efa262ca8d080242e42d2873f0e323f8433289dd125a24aca1d86c70cf619c43658ad7098a0cc456791b5158e2adc1e782611d961d7476644c593ba2b44546807b15b2144c58f92950cee2b4c2628f388cef2a3456c89dd2296029403092851442059c6d38dc904f236d2289ccc30eba32fa200c66513ba1c64200898b0a2601d403b8a8d171a2b42289c6770d7610044c5866513ba24b4495871920261b0c36386bf15a240a456b859b158a121c08185290a26212c426866f107e30ec8608ad90cc22f1e2d087448cef10044c5866513ba24b44959435230219dc568859b00ee37f47049045158a1bec56c816b187621843ca9161158e10dc21d8bc7159d37f633289dd0802262ca1a8719159624ac49691810cee2b4420586e70ce21d142bb85a115b237f419a8e1514aa10ec5638191079a386ea4e84909c2b112420581f928b610f48ab8a8c9bfb2b644ee8acf087229540f78a208cef1c642d286770e891006200867110071b0c36a4401925a24ac704880308022b3c5658ac5080e37f2705cec9051e3aca6fec45722d210e4563900f14a91006546866513ba2b141ed84490662100478d48038cca2774496892b1bfa2b3c34490f50b422b6440182b300e2382456283d7228d382637e86f7208a40948c048038dce24b4495823b0c86200c8228ac523021afc8144dfd8e32199422486890e8a1684257845b08ba10dc9e783892412002c04982730561366e2c985468ccb199438c90bf257618d42d4892d125617d49dd889119d6404c7fc8a8d158a4f1c36386df15963644563819d077a2e5c03693cc9b230e6413083c506862f2c75f4cfd86623aca332cacb19fa24ac4968627159e4ffc52a8abf15b6109c3328d9b158e067439283bf24921dcc32c86c7208a04746bf87350e62364431a8d949b371994495892d0c4e))))) (q (q (q (ReplayFast.packedGroup 6 0x240635e8429043a240421a8e589203087435e8617004a184400d835f04e624fc7238e3d073a3842285c98b118a3554285821b208e009430b8c7507320d7c4c589590c2a0084308801b058a09cc08d86c90206219c6a183171a81219e6bd8d81073a358a285cc7510ce142c6aa8399088e115a433c98b0a16006c010811912b22f9c9dd868710ce23044808103066635ca433c0130036028c462892312a6040403c8c768a17262c009850b10ce2f9c4828917080e0e2c2d493bb0d0e467a48bc0130a162414a53898b004203b44338bfb1aaa2f9c00d811918ea114c0e294350d96185401082c1004a185c1cc835f003644b42108e68920b219c5fd87191aaa142c2d484610c2e18241ff870b120a114c0e087730b8a155a482cd550036262c010811918ea25641ff80250c2e0e641af8917118224141a181031a8d245e807893490cf142c8638d5518ea0e644c5895910ce400a487c6870145219e30b86150eae1d3448b8021004a07ac5cd839906be17b430484531a160ffc38589350686311c1fc8c4523b6207443385e91fe613248b6890e9a17004c30a8021058203b4a5385fd1a2e39ec73782cb1a15142e6aa909b0e7e262c28584531c5d142e6aa8b890e9a31d448b8b9b218e009430b839906be142c1ff893506860fe47a08f53103a0dcc3e38ff303e245b4470450b97120084012873f18ea245c00d898b0232185c1cc835f12b2004c30a8611058203b434482710d92142c76e8f631cc60c1477b450b9ea235e42858f4e9cd30e64308801b04e2004c304825928d217f47348e638026182412c83990c22006c138839d0bfa345c7314f639d6e0e7493a4edd9dba0e747b149178846109448b4e2f8b52004c00d86890d0e028c0eb4d558152253263acc7528be24fa63ac98b127e16a400986110036067438e901520b2028c1378e2f03a92e563a6913693172564054894d043e004c30a8617004a0084308860900361174893892325a60d7c49f827113160ffc160892d04b24bdc1c58b95122a048408482b70656355463a8d66a5ef2564054894d043e184489392d3004a185c1af893f003609c44c5845d07fe24b430a80210582248c5c48969056e1af419586c91dd5262e49180130c1224d412d898aa5a716a438e901b15a238bc82c51278b52462c2c68478a18f179c47c4b9b83c6078447044eb8a4a13aa421c719269502a69698915015211244ac84610a72118c46d85a9173613243be89690e322e5c49f91270bc623145d58953269614942e284eb12ba2e7447c815f1fdd13ae2f1853508d2164c66c884310ae13ac3ae854297372e6c4ab4d4d82be51025cdd2d3122a23e405488db03c6104422489590042006c86382250232231408081ff1a9a2e6c7da8b99104624fc22093bb12460f2c19e8450a18f16a429c846317564bdc49f8b97218d4bde2f38449002611941cc916d1fde403c3e6815f126a1f04a4391df0efa032c4b491870e324d32969c0a911b612ec863c77d12d13e3e09185ed09b613242f28c6301a603bc3df8b7d10c92b5e10c8f8e897706645fd40a9815217dc25d818d032223e40f0893f0e3a431c4ae88870dce1df44b48fb7087617649248217077e456c96044bb91f212ec30b8959015206ac2248013004a25743be85a112d248241af893f15ae1bfc0c18403126a059495bc3431ba92b5e38c85a10bce1d340f085ed08c240e42ad873d0b8a17a40af86872302255c87989530d76149481387be897723e40f088870cca1b9c1f0873f0d12248a054c91512b202a425d89530a4a2b5a054c95901521f4442787cd03c61d349698ad792ae2b5c95b895c95af06ac2308013004a16842f48ad720714ba619a8450a5a717b426485e31082158c0848510a56f525c47c50c78b421c74863527d8b42482293dc6ff21152b961ff8ae4a117168c8454f4586863d125efcda917be0d941b48e94a4cb0a9c9fe524b8e16426a919c0d103ea48c63df88152889486610e93e8a4131c742fb81a5218d34862c990f08b9717442e5858e9a2f345c16a82cf1dc9345e69082c91a2d480e34c92b2a3d7103c59651d787fe17f28e4c07b21d13a9e7538b588ff316741ef87f89e771aec3694ea78f022cea69cd26527f534b6696872f0e623c7c74882d51a5134b679d8d390e6a3a5416a8d2c9a733a9c16a8d389e773cec39a8f228e8f1ad43a34255809a0e1c12a51b38c864e82429c6df27d63efc0d0802510a5326622b845d028a133610492e28913121c24484cc910b164c4428c6698d7049c635483b816e4ba492744ab890e11a426484ab1076144243bc1e10b3611a4069816710ed325e64b875d193146960bf90829a1f343c68e82791a0d45fe39f91210d9d45e635b86d289034bdc2405175a496096a8b0cca105023982896c2a923d60aca7c7c1991f1d438e0898520a1b31a2436b50d38b6645b245ec2791e3d10ce45e8432a1831d3c831501f83220d0c80f508b82fe156a83fc17f290d41de9c2927c916b22d406c489b8a56434a256c0770b32063c2568735113541c638a842f20c5417638e9188a01310ec924489b820214a4243818f11361242276c0d309d92b36566912d039d366639a87311b313e7e11a823305553a0e2f0908a9c6314d42b84b5f84120472563cc4114d7225c9e64a5583ba221a4c5c3c506864f7c74182771e21) (ReplayFast.packedGroup 6 0x46ba425ce910e5e3a52422c2d705b233ba3b1d49b10821d8c6fd4841850209fc3dd47a7942a2a4c4c2889b15291d8e1458e0c8eaf1d5c3b18f9705320a5c65647638eae329c759829b1d911d5e3ab876305020a0c66547638eae32d41448f1e8eaf09fc143828519791ca63ab872927a609fc1438e7c8eaf1d5c705828b05263ae23abce5f1cb60a64732472984ee09f445e41e9a7ea0af40f482128e2318ac95844ef8a4e13ba335c1a525c11886252862326fe1fca30bca830dd22a1a30ac5a9043645ba2d6c3430846078c0c983c7279619ac2d686208c23042420d81fe8b8f0b2c77a45bf8e2606444314599a5de060c2ae458d963e0e522b6c16f1be9158e0ee81fe872310c438a83911f0502a60548942813302647d544ed8d1245fa157c689108904662c6918a815302a408c8964823f1f1c8794119823223e40098021055e13b44ab811f01da1adc46d81e108c2119483e895d0bd213f208fc1e111b61184232907d023e2572276c2af118a23e408c88db12b2004c01084db01a6149c07784ed0a4e034c2f284c903c217b43a691df22a61efc3e186a7204e21943db86bb0ace1b3c62e868b124513b646288db0026006c050895300ee31c2157c8f903c2046446d876312b21d342f3907d12ba0abc48a818f084e2d743e687c123be032c27689570992158a276c46108ca047a157c98b0b8d047e2f484fe82331d8c08c8bab12b223e44a984870b3213b42b6893f0ef625a448a819308461c4c47c8763043e25642f6810927ce3e2408f87cd126a41b45f49137055d15b64ac8763023223e427689151756254c23086150042184400d8bd1081610dc4b482c502421b243a7871102121af48318d6f12ae0adc2d9892c89db087c9f4821f09da143621c845a89db24fc21087131756254c23089690e9e51bc83188b712ae41b42d991370bf904663b181190042006c462821b0ada046c3b1821b0332256430a80210c22006c10a82c50d9210d408182730b7d04662768957118a1d8c05489590042006c08c8915020214322e3c77b12d1143648a86170c12109c286895d0e061ba46c78d5308a636522dfcd411a860c5c6a8456d8042006c46044ed92b2008400d84ed176e16fc0fc811903c6004c01084db01de132447c88c51246034c29381010ada1e9c8648ce48b7f23142df84ed0b4e004c01084db01de1d8c05486170c1223e448a80d30bee1ca42e38be50e0625743748d028e531ca4108c439042116fe3b1821b122913b63b189590042006c276821b02322454009802109b603bc4628527020233a406988f88a231aec9bd44ed92b2008400d88410ec616fc4ac890d09b62314293853f099202a42f686150c2e18242f5870309da1d343ab85f723b6076c6d9884b0a22040c3748d968a23256407c8511090e254a486c959118a149c010801b09da230621c811b149d16fe2df89590042006c420c1f9023223142938d4e8b7f1d8c054895d17ca168c48a85c70b7e4574394d01d0e5113b647088c109da24322b1c1f912b217b430a802100360b14090810904061f343e88841109e158c5d08ba7060a1452464c26106563aaa3b1c7630f022532433c219033241ea3bcc5a7172d1d8e05489648e53066439447618bca454a2d9c0eb285514362f48be488e71adc239450b8196477a262c43b0ef10d7e21d8fb7034a503a0fdc38122b502a61af871920261d84091835f0e3202a44a689590a1607ec21c92250bb2131449f88db0026008400d80a112a601dc08d8103084231ea262c0210036069408d821683f7236c38c85f50246004c308801b122a078c080818f03f61f3c3db850d0d764dec49f84c50b221694139938f01422f14491450d922a236c0c781e3020207ec3e8884f0a1a525480a89528a1b236c48a818f03c624fc26284230b4a47844a9435f8a16236c46489590ec225a43a781230026008486388f903c20d7c110850d1f1e166c5fa895712a61bfc2aa435f8152142c3b088c90b660d7c904893e8b67236c47c894d0246004c0128021003616842d2895d030a02844a9816700ee321463f83ff095e03b40688c6886bf1d844b48617004a0e641af812312b2185401086110036040c35e86c9023609cc433450d8a16236c3b08959122a078c215818f1766143449f901512a647843b185b291932564285876112d2236c49a88f903c241bc439893f0f7e1f0c7da885b176630ec48a927d12b91d863b0896911f2142c6aa85570c2e00945cd88c906ba245a464cd5512b2142c4628557173610dc90c8013004a0614010801b0242115c1ff8c071192244421389149223185401082c5188a24440b382b71b8531169d8895c9193185401082c511922f7e2138109056e35aa2abc013004a155c7f481829737142c6aa88c5218e236c4ae8167127e10844448915131710e46da49178e32185c304843724960eea482c3c70686374a2abc7190bea11842d085570b8a1dcc9128437098924065ef8da906ce0dac9e8476181521d844a6450d8e2a063c21581e30e9e17b48b1900f0f9a1f5449a87c1117e1d9c286890117ea38c44ae490188c2168437f88f926aa156a3b0c8c50ec2184430a86c90042256435e8429003624040908905122e364c2298d8c922f185401082c5122e3c342298f06922f0c0c79a84531e5d241635e861500420b146a890eb1c69)) (q (ReplayFast.packedGroup 6 0x1d0c0278733183a13042528aae81072e1c0038bf3046a174c2e785390a6e14f403080ab01b2307402280270192051404189a681b32e1c14582d518ee02be2508c1e815707945de81ad0366189401a802905160b5411e87e110421f7c7e287d70f7a01640038bf316b614cc0b381610fee2e8c0a280ab008a30742a08c290702303406c8c250c9208fc333849b08d20f4c39680df06920d343c880af0ea20c3c40e83fa81b315fc2c085af0776082489940ab806a00a414582d5047a1f7c7e2800717e6018411a85390a7a009c05580d9010704d460f40598052001c5f985370afe15cc0aa8bbd01062d9c02c8c090516127461080fd18521d0c3998afb02ce28a207ec155177a00e402c8bc918120a2c014823b000e2fcc0418b67093a3084a0987df106e1f5c312835b0356018411a822b0b9e14e429b853d1ac6308c16b84bd007e35ec0a3802722ca2e8c27b80ab0932039407e925b08de307207ec16702c225cc89a8a2501fa23a43c144bd9ac606ba24ec537054a2a640b38a1480b3020c5b38155177a00e4014800717e614ec29b8c09051612741529295083a2a6460e83990c6215041218c290fba18d440880590e1112760aa8c0905162ef401c80291842504c3ee88111812117e61083f78e6a113c1f8435b82aa2ef401c8c09051600a461094130fae001c5f9808316ce018411a823b0456173c29c85370a7a246c54c83f71ac6308c16b8a8d05f23cf401f8d7b130a009c0518ba3142a02ac89a816306b62a5a1fbcc210afe15cc61487430e662a721adc0fd0f05020e0aa8bbd0052001c5f982350a7614e429b85810ae601c414881b103aa271c4f28083185250542a087df183a1e741ad86550c6e30241f7861b07ee2e1c09882d50002276424c86b125ad0fde604823b18460b5c17c89d887df14dc025942f09320e1660f813700010d6e614857f0ae630843a1873313d1020e0148155177a06c41488039000e2fcc6b18c2326c61f7c41b879d06b62e1c1c28ba300aa020c03e4385984608d429c853d00ce02dc013804b183a31a460f435b9ac6308c11d80cb05b606be17c85fc82ab00a429b8187035614f40c4804116ce0a440278c1d0c620c1c5c3803504861f7c3ce8c090262092c000402986c20dbc1b88363177a30a4606802918420a4c1838b870a7a1e140aa8c1d035e2d9a183c04727dd06be6b18c230052308425282db199500a631a93c6800f097c0038361174e0d6a003c2790a6e00a43ef879d000e18c4315862f0c4a30746118c291842120c94a8b8716ce00d402b88c1010201f424c81b107ee2ef2041c12b1811001e0038b870052020c60e803d0fbe1e74183827904be08ec0d78b6700ae2d9c60e838518120aa45b38c1d0afa15cc60f84bd094604dc4c3438582460204125c4a3183d06be60483091746305c1048bc8800f00a40418c1d007a1f7c3eb87bd0fc60c1c13c822b000e06ba0aac5370a7a01041c28188800f30540038bc880b31cac1f7400788be20dc22981e5177a001c125822d1851001e12f857f0b020ef4606800702aa1e3402c8c391745092e29d853d07020d72116cfd309ca307a0f2c5370a7a01046b741af8052020c60e803d0fbe1e743eb87bd0fc60c1c205827916b614cc29b8b6700ae230453c807d01022ef40d5859b035e127460a818707160dfc6148c0d073a092c62a822d03ca19343c8881d0e9a0fea460c1311811020e0418b87006a09e460f88c1008a013c5b38bbd00ae04cc53c48c1983e2e1c3f088210fbe1e742e785370b822304610864b0cd212648c3847c918314dc94a942f16ce126402b8cc881071f8441087df0f3a09e429b804b1832308494a942f16ce12640178057010623040d58d6b1779306629b804b0c9619a433384990e6646446144029805209e429b86310c5630746118483170e4afc16a8c0880535044014802f00722d9c5de8d7917910d6e1b0836306b63032183cc19060e30226bdc03f0a7214f405b933a9af314dc29e8d6f838e06126b5c5370a7a4d3a53cc27b005e0dbc0d88a79282134662f485029a1b3cb468f82d31dc5341668282d505b20b2c7384d059a0a34341648d189a0b0b3416b8d049ac718ec9e34d5587c22a726a9c01b0042045a6a8c72b0ef63a9a6a7c59320d5351e6a38b388f5f128c3d74d478efa3a9a68bcb4b1a171e045984c51a20631446d683711bd529263788a4899df3a149f04ce9802e007408b4ce5887a4c242214ccb89d2226a664c133010132f63749314995b12942374c7f843a49b263dc031254d226e01e889a837316740dc44ef8bc613ba3d6c4250f5910063aa8400949f10e45274c77807a46c263ac597291d31c6392921298d318a4a164c478e325152622c2d527ad2e9e29e8ba6982f05049734c078b2e52225fac6db1e1d225e232889696db173c60b44d985e22db2063c0c709b11a8e06386a2914717a44514ba5974a02a25f2c335065e2b3a5dbccc9266d002622f8008976717b48134bab80a24c3a5d3c5811f9127860759352912f4e3405443d987b22782035d1f704e601ac44b4ba1854a203a5cdc71b0caa4aea307c6030c1e1c6c33c8a95978e1c2a549c1e3237e25662139470925b07749934917807e4672488c2b70656384a486d29105fa17f2460c1b1010522f671994a0913718c491b824090c7012c24184f924ae) (q (ReplayFast.packedGroup 6 0x1b5a225c44908061c1c22586eb081e2ca2187c5d9034a0c3c10b453388921304111430f8e4a0c3a183c4c10986102c2ec83e9034a085c3928753060e0682261c449044513061f487250816112420187530b8a12f426084c309361c1c6f585330a731e045aa453382de14163c08a4a88973d842258f3089871d4c20583e90e4a12f40ce93570892100c3aa85d10bea16a45cc81a11fe207547e6861b09861bec9cf44c389861d0a260c75308161c9425e819d0dce13042d4874303aa130e9328c5089831bc4375875308161c9425e85c509362d5225ec19d093b4b3c1dd449b8b463252241c6eb0de22c5a237ccc71ec2337c382914d0c6a18ec7ab8e8d1eb63d742528295170a31da1f4c40f07d1117e0f090b7211227b21fbcb7b1fa10fd6012801308c2060c5ce43ef8ea640921f4c41516010e162278f2486b70c141888ef5281235f21a6c5a906933fe487a433b86360fea187c3c1060f4b0492442f585ea483c2fe428985ee313c2fe427d8c7e18ec628425d87aa0cf478d425398be157c80f423f868608fc7a5424b878638fa121c31f062e35dca048eee847f10341a18f47041235dc188831b27520fd440a8822847b32dc1448f2a845b16a482c422b878607961a18f3e83671d340f0932907f506b612c800d037d055611b853b0a721a6485940fd8cb2037e13780d9802a3e52064c53b0a724712057c2ab0e522a32055c3b100b1020e17d85fc80b3196413940558a7614e48dd404f8542203a01cc209044500b62e8930a800314dc0008be1182a00b401c8b1f24ca4a5417682ef07120e1c1be8c1d170e308c6148c11177a3034316886e807300045f08c1500b230a401c8c1d009e2e1c01b8c210c4630440418055070e0df45de8c0d0a821e2c116408380022f8460a805918523084608873318120a642b9857f0e86013c5c38039183a173c2e0863f1846141416c84e91566092456a405580022f8460a802d00b230a46108c110e6615cc2bf8743009e2e1c01c8c1d0086173c2e0825d05de308c282805509d230341b38af480b314ec29b857f0ae6190c1c487450e11013e027800117c200b40218c1505da529c6148039183a308429b857f0ae60c1c5de8c110e8615041b9873315f5013e0008be1005a010c60a82ed294e30a46108039183a188c1b0838706fa30445de8c0d0e6600ec36c80af0f4900e6610800117c200b40218c15181208cc29b857f0b0215cc7e58645183e013c1768d7b237a0964a538ba306fa0a8404d8c290e8604bc01c404f8a6e00045f08fcb005a307c32292db1842010c60a8c090b9e15fc2c085c10ae62e1c281813505de40bc12c94a706fa0a8404d8c290e8600e66088c0d077a2fcc399839d132500b66088b67182a00045f085810ae6020c5de81d5036200b461080ab009e2e1c02482ed00720164a5389e306e630a2027c02d00022f842b985370afa013c6048b67026202ac0168c2100022f8460a8083177a06c42b9858103aa0a5c2be8c1d098231ec25284e913c6308c1b98d63185102ae0168c2116ce00045f08c1501062ef40d885730b02075429b857d0afe0e2461487430e6628142a08c1d009f130c7e5402d96ce00045f08c1501062ef40d885730b02075460482970466173c29d85390a6e170431c802d170e013c151865513a6186c05583891852150460e92db1f7a1ac428140ab970e30540008be10b9e17048298fd105de30742828c2309d22742041c5370a7a01341c38188809f2fcc02b802b181204c414b81b100fa1e640278055181a0d943d840558a7614f41ae404f98120a5c60a800117c20d841be87b1181900b60008be10c722d9c6048297182a15fc2c0857300920bb48bb825d1f8e0a8c1b0837d177a07545f983bd181a00b40d887b100ae0e743cc880d13b601f419d83e8807315f42b984c2805301149b240078c4a09f43258668800b35446a34001982230545e48c09051600a40038bf30a6e0004002806103ca00fc0a38bbd0072013c16382d701e6308c26d8483183e307431882430fbe20dc23684990942028c1528c20809f07945de8039000e2fcc14580290a6e08f43f08821009e015461082a5252a2a3460e82f31136308c2718c1e80ab0a2c129404f83ca2ef401c8029051608f43ee8811000e2fcc030803f028e126405180a1054a06ac22f400580023024145802904762d9c02a800518420acc0278059894e307a027c02f00520a2c11e87df0f3a001c5f9823f009e30949608ba280ab00bc29b82c705ae308c2418c1d183e18c425182430fbe20dc3ce846d009e136c5d1814301e500165b3802f051600a40038bf3046a14e429e823d0fbe1e74002804f1746019c05b8027008e2ef40d88384809f01540958080800b2d9c29b8499009e2ef4023942f0009013e5b3802f00520a2c11e87df0f3a06c41f7800584963072000cc0905160164014800717e614dc5c3803505aa08f43eb87df0f7a3f143ce808301562d9c09880010932092c60e8637285e11ec02784db177a03740d8800300f9000609893e5000202045d181b1000a2ef41c5837f18523034a0b839919ad02ae32a8c09170e0b5411a823b0a7614e41528a8d0e8e0be2041cb87006a00a4604828b05aa08f43ee881118420fdc6108c090516016411d85370a7a15f42bf85730356020c5b382b303622ef41c581851852) (ReplayFast.packedGroup 6 0x17d41ac939f070a33aa187c40304561d542ec8223045210ec0d2830f042e3e640a19409001e5014a3643f7845628ec51387530e9228cc1fb83590aae1db421c869a83cb0f1c0f2469b881628b450883c70686078c7a183f910323c4440493868aaf1a6ca1a83f70d36289c51987190bea23e447a8a2d070a19dc52343f7886e1a6c38c937b0ea6068432c8a2714660fdc3248a1087ef078c21b8d6d0e3206ac3a4842722f61f34836866f07f230ec1a08557289e0fdc82245578aae23c2358c7530c920d6421c9435204a1d542ec821d18fe084c91384592812429c20380e725e91a6e51387530cd21a6c5258a330dd60f7c358864906b23d1451646b18ea61c1431d86350dad1a6e3a9869b23461c1431a88f911ea1d4c569469b8cd228cc5258a11243a28b421b83df0dd6109c7b24669845628ea326c16b147119269bd86c70c6f10dc39285d910fa069487c821717de3e621fbc57b07ee426a317c753286a2f9c623869a8c5b33a4304c42723e115fe9a886cf098718dc31a903888eb0d0c3899072870b17642e285a11fc21d14327889c838311845fd81c117390dce30185d10b8a497c81c801702ae11d442e433b87be4982183c5890eed092e00780a284571e04115824b06e60c1c22484030e9217442fa8ae7144e2b8457e93bb03c216a49648a9b04c23b3c3b6843d1db2098476790071c1e208c10488150676357a183c22b0ea60e145738781144e279c49a893315fa3fe41e681910e32199418343858456092c5704373881e105456f435b9ebe0d6c78d424b849608ac3c08afc8497092c115840f15cd092e39287530bea092c1b99435070a4eac5cc9117276e42fa1c2d4350892100c392822b0ea6176426181a5042e4d5c54f8efd126a1b0c7fc92390dae1d1c2fe4373849611243b6843b0afe088a125c22b0e4a11243a985d9187a092c3b6857f13ce24d44998a5f144e4ec47fc8307978e2be2125c4031c9508fe7e6806a845711242018307049608fc115875306e60d641c2843b04450e161c28f5486e711242018307049608fc115871906e6088c21d90f88b030b1417a453387de1a2446543ef8ea63fe21b9c44908060c1c125823f04561d4c2e2837307de1824009846127b20db48ad825a87df11242018307049608fc11583730e321d4c2c083ef04660db42998a948b03160439f864325e20f0c1eb89ee8b0318e429943f78c6a1d121f7c44908060c1c125823f04560fbc11187530eaa186c38c85d10bea50d410390bd0b421c2c8f643738e321d4c3aa85d10b8a17d40c3936b0b420fd47f086fb0c361d143288cf1040e2e0a115c7190ea617442fa85a906e61db42bf835907ee070485f92bb17f6194431a9045127a08ac4a043f78ea61db42bf83590e321d542e28b89257618d49ec84610a6608cc1fb4533a5e20f0c1ea8ff90d122472260caa306862a9a1b9c4c11bc214cc7b683731ea914ce3a987550ba217d42d48f5506de0d9474b8f470466190c1ac8853173206747e6861a89831d4c9678f471eaa0d9c1b18f6d1d2e4eec96a423f860e11242018753047e13049678f471eaa0d9c1b18f6d229a3a5a260c7810982292c11f83070892100c3a985c5093637840b78b54898308fc3c083070892100c2608de11496059450344c1847e112420183070f0213041258223034a1c943a9849c898327ec7aa444ba046495211fc78104960c1c224823f04462cac5258a070876059474483e8847f1db43c0824b0892100c3a984c10876112c1ac823f165513061258781149613043ae86e70a661dac183844908061d4c2e885c50bea25945958a8712c22d5480785a309362c640af92cf03820ef41f48e851f9a2fc431f904489831d4c26087050c6a18ec2bec76d0d9d13062248403098114ce22484030a7e1bc438384c19ec2113c798444b88762c621f4d0f3124e510a125c7810892100c183824b07d2112c3a985d9187a0d6451a822b145d112e3a985d9187a0d643aa87490f02112c88c876d16562c6474483c320b63d2c1218a1e889711244fd8e3e87d31e042248403060e092c1f48a870bce1d4c3a485c50f020774a238e4b0eda39545959453140e2d5424d815f03e21efc7da8815067647021f4c50504970c1c224840307d2092c51987491c961db472a8a11201e078c516857f136e45ec1eb87cd1f6a41b441184c084971124201824b060e1124201844a87d31124201853303f20fa412545338892100c18387531c961db42be83e928a6511c80785330afe235c46d8a031ff2168487a457f8bea4eac5cc8cea8a67392c3b685328afb1c643a9894114e2250ca238ff9257627d2125c5d9187a092c58043e9860e112420183e90897112c3a985d9187a0d647258e3b0eda0d0c299c93d13de24fc67543e983c2179c183844908061d2472583e90eda0f5c8448e550f7e1f0440a882509830fec182845087d3392c3b689c31226245467543078892100c2ec83e909820c1c61e8533081e29c2299c41113ea112e1eb8e3e860f13041f487250816112420187530eaa17641838533034a085c9ab844b281206841dd82691f324b3c012904516f608a413e8143028a0bec9c98fbb0e7d112e20583e90e4a14cc0d28753093a102c1f487250a6606949ab83070ea617142258c950aee2e94889857322ae1b4492190448ae71d4c2e290252486)))) (q (q (ReplayFast.packedGroup 6 0x16aa1d4c243086e1c9408f81c1036a1d4c2e284c3030e1c1c1d48511884e511a1d4ca03084e0ea2261c59f093a325223cc1e120fa2be2237c243023e06d423781c0878310dc39285d10bea515c53584970782005c7cc446f93ce10dc39283bb0682109c7bf917a86f30de452f43a784864dec3a990250d8610dc392944f1ff23e640d0873f002e18ec86c826e86f3090c08f81c1036a078454384370e4a270c375816507be21cc3e187ff20a20de21d1c16507b6266a1a6c42104c20e9a187cd9111fd070e35b80eb0a05047e3a9811f126624d41a6811f04862bf449a85d90422297c49981c1036a07842f385d5084e070c0af830f0b4605dc9da8ae107e6263c10f83a327ce1f343e7906d101251148478ac51536444c5db845b08ba0bbc2be43f383c23fb48df43a381f2042497d8af6861f2bf40f08af92806485c80041c3836a176412182110b8a047c52f842715fa07042f387530baa126c57c94030e0e485c0e1830f131e46fca3c8a930f9a032c0698ac50cde2bcc2a186b7234d0c3e10f8ae12306073c54d878907a2098476641c394be10dc67a93b5131e33a48f8411f848617142ec8211036a07043a9811f02be05bc0e183a309361c1c1878b55086e33d49da86eb0c5a269a1d1c7530e322f9c2d4918b07462e947fc82391b2224820e1c5c50bb208443a9891512262a0c1a6849a823f090c2ec8211036a07043a9811f122a244c1a685c50bb208440f08753150e070c5338725086e06741dd92cf09360ee454141c38dd61d241e48f850ff62054287411f836a403c12181c1036a047c3928437033a0eec1a0842707d1047e12183a3038206d40f085e716321bac1f9811f0a222c542d181c306f60f74551842703e21efc7da91bf235a26440c68478838708ec2e283a30ea617442fa85a3093611bc55182ab05664f3c0e18fcc823f047c400446f84ea168c2e885f504764b2439443f38b8a0e8c58c86eb127a176410894070ea6444c55183dd07e6144458a85a309861c14237451183c20ee2237d1130ea617442e285f50b46126c261904516c619440e18ecd10823c8a1f9cb1915460f7411d914d27f63b0c9338b1487471d4c5f38ba51ff20e169d5893c861f2d549728a82848711bc187822b04864eb41c28b0a84871444237830f0b521c6420181b50ea61d542e885f507320d0c1ac83f303320e8c3b68f4b047e090c76043a383321d4c1cc835906861764a1a8f47042e16bc76083a31e7d0fce0da8511061e11bc115900f0ea61c64484890b07e50e162fa8b9907090fce7fc92ba870b0e14675876d1fe10c3e1158aeb045627e42a9846f0e32100c0e081b503c208ac2e2816510e60fcc3e1885b18760fdc0c38b091b420c3c13e90d88aaf09a41df43f3838206d40f088730f86216c61d822b0806154c0b283f30ea61d54237894d0c36155c2d08e368aaf061c5848da1204a402411143f3847208dc49d936b1b8236846ea83f3044610ec6f04553836a14443a9839906b2100c11581e513f114461158aea897b05bc0b289f688e7003489d446f838208ac237847315d605944fc4473845611bc5758b390382179c0da81e103e21f0c3db87ff080608ac2ec86eb13f20cec3fc83df0372063453b837b161630f421d9009042e08ec1148a9f028651b2237c22b038206d423987530b8a126c2d192cf08dd11ce5748aeb166a4ef42ca8b3888df08ac0e081b5080611bc4a785c50ea62bac3a4851108e61c142e2875309361c9425e876d0afd11be2f381e10b8a1d4c24d815f03e22bac3e488b10f7e14fc3a485110dd61d7c4a484730e0a45342a984c30aae1a6c2378f488aaf07843a48bd517b2393443284e12342342a237c49b0a7e071c34d846f06c63a72239cbb5033a1c943a985d10b8a17d481c84731f9a33bc32290448a230d642888ae90e0e3d345758343161514460f085e70936057c0f887bf102a2bac585850f8842416a239c19d09364b3c1de41b584562c740da871915ce07043a985c51282250c7fc92bb13ea11cc5808ce114e210e4a1a9025200a2c9c1fbc5a107ed11ce38c89430ea625047fc92bb13ea471c3248b2714e21bc452a41b583822b9c2ab8b2b0b3a1fe4538898b036a45ac3248b00836b155c59587f902ca29c421c85d5132a06d4363919b22ce40243bb8b2101f22c042c4807703721c343dc8b230f5604e20dac55702ca2cac1ef87f9132a29c42ea8b25036a2c8431b8b01037240143da8b270f8207b40fb80d308e62c8a0dac5b90b6e16c42ce80770a52121c0da87b3109216fc28785111601155e59589f50dd6179c2ec821114e207742ab9277164d155e2ec82110b8a29c43a9849b02be05dc9da8b0103ba07c43df8fb521550fde26186fb0e79070651986690ea6176451381c106b20fdc10887090c5e1c642d4855711d6462c6c888e28e1323b480788e08c5f292c98f8a108c13229c8bf41c18cd210dc22d8a270e1219a48078a2d086e1c941fb8669033a0eec7cc801d002e1c2480781c10b8a1d4c25e849b0e0e087c2ec82110c5e1bac304897c8c5f25fc5248609822e18220e0c7530b8a2e245f386350e160704396862f275623aa396c5c50cd22e243a98be70c6a1c2c0e084370eda23ac67547098bb219a41fb821114211b6612493ce87ef0fdc4db469b838e1cd423745578ea60d321c2c7190ea6) (ReplayFast.packedGroup 6 0xdbc1248e8686e700941a48243008a192404181c1036a05947448b1908420fa2012c3490ea6090c022864906b210e408f81c1036a07841dc83790b3a45ac58a8349036a0704121811f008a10e4324875306b21d241bc8165061e020c2e2802513160c4c301837286f327bc1a1842107923d021b9c6eb03c2179c87987bf0f8620543ff88690f6e0dcc28789ee86e716740dc83df067626441bd856f074608ec39b8aa30cc24f3a1a4c243008a19240418439023e06d40e08db50692057c87987c30f6e2bf44f381b915c10d2657e89e70ea617642e28479192a15e42bd859f0eee085c363939715c22bdc4c78aef08422dc2189c7530eaa112a187c7530486011432483590106047c305822b84664dac38289011265020e12180450872047c0e081b503c21d4c3a4864906b2020c115936b061e21cc3df8815127a059411b82350686416c6db83131b7d0c3e4688343194908ae2e287190486011421c94350ea61b1c054902507ee1ac47fc80830d86192408f81c1036a07842f38749061e08ac43987c310b630ec4d383a315710c3e8ad8643279d08ae0f0830e83cb47fc8784083823e279c12180450872020c22b4157a33a002c9274083823e171438c8243008a10e4a1a87530d8e02a4041902507ee1ac47fc86490d8607040da81e1080e1b6455b90130e7e029c3738757110e2a62041c243008a10e4a1a86c30c9206d411a8233125e020c48c8689279d020e21083cf1d1d011608f81c1036a1d4c1bc804502ae2e9411585a103ca0dcc915808312060d22041c1e10bce1d242e28427235a22243e6815f0f8241b4454903d03e60fec37380cb056a1d7c35382d301050dce5d28753119e0d220f2c157045616845d28379023e07040da81e10906055c11580450ea60de41ac81c1036a14440f285a1174a1d4c4838348845701143a9837906b2047c0e081b503c2061c115837302ca37541a185110aa50dce1b989c1137605bc95b437383c2179c80789ed08be43c4213835b8f7e1584a3f430f93de12c44ea422b823e279c0ab8ba5008a07040da81e10bce1d4c3a4822b084e4ec444490e512621f347fc87c120da07cc1fd944501960ad427b925105f508ae5d281e10ea6240c2378a5c82af0de408f81b50382055c0c383a882af01141bc8243023e07040da81e10ea6055c187822b06b621cc3df8fb522190d6e533822b06b20792187ca5f15c207843a4842322da1f3483683fb24722b120abc11f061e279c121804506f20c3c22b876d0eaa055c52c8a6107a60d6a0abc243008a047c1bc85c5004a0c3c22b840b038206d40f085e70ea61d2444490e507ea057c3e6870502ae15743e0906d08e6167c98086b724ce46ba187c243008a0de408f81b5038208ac1b991d3288d01161bc811f036a07041878045045614441b9ca6703c21d241a18191078e2a1c389842120e508ae4e1900f13dd01162e2811f04560c3c012804513cd0096012801308c21662022c30f06f208ac1218407038206d42f387530baa17141b985770af2167c52f83f50e0a109c444847302be50cc17786b70aba11fc005800d00220114812877708a644b413587631de21e9a239c1e10ea61d242e2888916ba057c3e6855d0f8241b40f983fb01960ad417c82331fa2409488986d487eb179c1fa86b5084e07843a485c511122d740af87cd0aba1f04836864503e60e6c1fd43f58c061d4c8a68635279e09b43948a9a86e7047c18783790456101c0da81c10ea61d543a485c50bea32540af8473058a055c2bf87690d8e0dcc373914d21e6130c3e18a5914c21edc0dc41578b8a1d4c64a811f24c617442fa8705204a411492f81570ca21b52187c22b080e1d4c1bc8359023e06d40e087490b8a0fd42d0830f0692008c1198237119e497c3738903098707842f3842716ba1f343e088a903e61d7c06586a705f10c3e0f0830f0a22120a187c7190ea61d147fc8689061e241a241c4c321e908ae203875306f20d6408f81c1036a07842f3822b0e92061c1d48ba5090614cc2b989c11376130c0b783430842416c6eb88150eda18222b9c1e102ca24142a9ca650de2221a299c51103c2130c21382c70ea6179c39f870b0c3a1ad432086430d9e1db480789ed02de0fcc6e68def1bda36bc147803d2239130e3a987491ff214cc46884b1878a12761a1834c89072e943a98483093a233c7fc873f119e1d4c385860315a512762138ba50ea607843a48b5d27621f3449887c120da3fe40f983fb01960ad439f92f50e15120e5d281e10ea6240c52e89b908df3fe439f86e7110d0ea638383a908de296452e89b914c20f4c37481671bbd11be4f3847915c62bec21193b087531d4c1ac87070752240411d846f09061274375921d11a627b40b78ec31d161cd48898df8890707840b287f90b5a2c5c2418886893b27c4502834302de1bc46ec446f8e0e2a1423789c513821bb44dd446f82ca37646ef83df1d610ea6119890107510de612184371ada0de21d4c8cf126e240c887893086f3090c9bd86c3174a10dc392875306f2069c1d4824326f61d4c812843708ae444c20383c18d6a1b5a1d4c26f03410de612184370e4a1d4c24e8378874f002c8a743798ea61c94121937b174a0e9c81283790d8615cc2e885c50bea444c25886350ab90de6121937b0d861b1c5d283a706f211bc1d483c1023e)) (q (ReplayFast.packedGroup 6 0x12f432689b4913b1cfc0024213822623a410943d98efa293218ec3d91139084e0898087063a162c28e85d7034a16d436388c104250c7608987b9063a16d43638087041e175c28e8589042a4124460414b810e044c3dc8219033216d410782150bae14740a5831d08ba175c28e85890d8e412421f414b812205f40a5927117d523a60a8803f029d17362e68aaa91cf239c1eb83c31391239e55083c71399068e7c98db880df044c0a680e71e7a068c03748e3956e195c29048e187960f844ef48dda482133c07a4087810e100a469c8cf1ae20c5475948cf85fe0c0c6ae43d987b20f5c1ea89d68eff2bfc3bf8aea810f044c3dc821d02a2053c01f8087063916d6089851f0a42175c2da431d8226009c0d18c9b2481021e089821d029e032c0a8803f2526048c4678199012e083c10a81db0bae102c28e857703a6057c04385e703ea1efc40a893d128224cc1a19442810f08d400c835711ce021c18e93dd11dd233e089821d029e054401f818325260d5c47a893311ae25040b289051279230622e843e913b0f644f48d5515d909ee13d8cb69043208474d487d843e460a0a4ca530f12052207ac00b002a03d2437c14708b9214e6ab8e79060639b2421cf07062235a2238c03108e11ee623287b890830c2c75748219e020b24794480d9c063864400c2c91c55146e23184650a3602a2166c2cd0bf91fde840920514cd1f8e1a18abe8fc31b4c5bc9279029d1f7e2ee8d4e8fbb3a3477a82c91e351f5e369864f0dad1ee6231851d01511ec60088023030a45223d3c01f16dd1d463a891d508522a223d2c5ed26091e767988d3705963c223cccf1b1b960d947894791829a2a7c36942cd9a1a0b343c882cb1a691e4678282cd85b20b3468a478d803a003c07a47058e0a369a3c5cfbf07791e161848eae8f0710a43b5c421163516b60b285ac8e13004401181888dcb0ed41d886e5069518b6384862c8397072c9f78be28ed305bc2f08fa521411d468ea8a708d6335b494980a91f5d18b63168e768c6f18dc358473382e2388216acb690e66211470382d51a011cce6ff935d19e51cb6089851e817300fc48b80b8859f34141674723857a4fd4062820e85b73b843988eec85a310ac9d842cf859e0b4416d8b3685a3341c1688d128d631ac473d470b9e422f0416d909905791c265e08e6b059a3a4a382c61d059a36c2370c74f03c610ac91e91628db31f0481d46518ca21a3a322c1650c890dbe7e686510e510d8e36c83631b920da4788436386de0d8c6e346d99cee4a746d346b19e660b44772469b838e01040c1466b833a513a334c1e3267a45b21b3c3671e3919261b28f148c8b0f6c6d546378c6e3a941648f0a8c6f0b3491f43679e6e0d9c78a4635a136513a317c2d11ba118b65dd8ee08c3b37146de82d71b49012e025942e8b7f180c89c445588aa16622bfd16d0f9a41b43e0840b07fe43cca21857f02be46aa2dcc3b70cb216e21d4c61d0752413c63e85be87530ea430ece3f1c760d8c1b383651cae380c96a8da08c134b54932873e8b7f38fc701836f1b4116e6136826f0e4a4eca1d4c5b928623efc00783a88b730134967860704b516de1e49068808b011486845b1a476069410a866b1c3e1e3a2ccc719004a1dca2bec21f0122073a2b9c88b0d55156e10d819928024462299ca51154e2a8c0c981f90ab61d340f184231242248c50d8abb0f0214cc3898aab0ef62af42cc815f0afa27545ae93b107a61f3455c90730f8241b4454834123be0fec06582b50ae61b9c82185b1151a0ffc98082fb04a21adc3a3902526d21c8c2e287708b63078ca2245738bce1d342b9457d8f022aac2f3842303c61d340c9857c8b331e0455585e70846078c3a68193111227542bec57d239a229c2b9457d8e261d3437386e90e622ae4839817f0682168c2be4573a23e16da2adcaa3154e07e450d85730ab6166421181dd0bce16e48b687cd0f8241b40f8944302be0d042d845b98b5238dc49189210dce1bdc95285b70e8e2a322dbc4230e9a07748b692a50f9a2a343e0906d07fe512a2d8c73f21360e4c1ca867b19760ffc5824599a01e2a6a2bfc74d03ba108c1fd82b50bce45b43e687c11152477c3af80cb0d4e0bea2bec393072a0ffc45e455b8846179c4ea8b5d288e4ec444487cd15362ae40af906d0b421bfca43855b28861cfc1a086871f9e0e522b9caa30ae6286c2f3892112462a9c5558fef02be1df455e8719269622442e289d5292e2ae42d0922c8ae72a6c551900f154d154e01288428a672a6c551921114a1143e35b85b301d6278417d8fcb258e346227bc6d30dae1b0c25b44c386b24fac37090be898303448624483a87645fa167cd051cfe3ba41678d2288f303fc0818a7e88e729ac1de446fa672114222fd0e1264d112e5818a69081a29ca1b8c4c115350dae1b583711e320d8c740437186e20d9c73a436b9e4639dc1b58f1087ef169438c910687eb456c64f874487733e8c63343a9870647ca1bcc629006e11b208dc0c102350dce31282951ef908362f4910880cb019410643498e0240f2187cc4d2402165c50341c18baa171494b41b58cee299a041c7cd06ca37c2022c7530e4a06849bd865904de005c0d38dfc804b020c12180450872047c0e081b50ea619241ac830f069200941b988dd13e20c4c1a184211e8e0fa47a084071d5a) (q (ReplayFast.packedGroup 6 0x140e34486d4892746748c341018202121c29491a885a72c9c4ad895d148e280c3a685e70a062d5449d8b5705a62a0c0ec8af9120a124c5a041d9a0de422458a87bf034a10d440a944f068210a40ec49058b3608744d3895d12b6241458a81910e2a2614229820913922d3c26793830a3a1b042c48577259527262f7946f0206121c45c8baf0f2d261638a84250bce1d3462d85fd120e1efc3e187c911661edc458876715921aec2768ab8920b179c0d2843518b6513c2fe8341120e1efc40a842928850b4e52385e70e9a0784501895d12b607e421591630dc2511c44482210f9a0d0457c815f0f8241b4454831d23be0fec2fe80cb056a0b2c16989050ebe1ab435986e7209a456c39f8393072a404c55c8453163e2d0403d8cb8927725744ad898512762a0a4c2cb2703f2261411088e30bf9271e38c90b90e8a193c8144513a01e2be2281c95d12b61dec5ab85030a26271654184391c120c4a289c77b16ae1cac593874d1406291c3fc851315f1140e3bd8b5724021cac52385e7164e1d340f08a0312ba256c5a085ab0a062c548b58af90a262a0c21c821d0626269c359921f0f6a1f0448391df0bfa032c1ff937c8a272c9c0fc8985044213dc2fe45038bea1c9421b937b0ee61b1c2e8802518b617f44c28a83034a29ac289404b8dae13f402585029383130c6c88ab8936b25744ad874d26864ffc58a8a831337108c4c3c2b70cd10c4e1899366930b280ca248a468f5307b43d4813e929f1a848c0439b8d4e0e6a492c64128fa249249dc43902951b462fb93ab173251f2287c6b70b6603ac10c86d1287e1adc2d9821921b6143a320c6b7033216cc075821912550e5e5d583970c82302a49bd39f08e524ae83d850f8da224aa256c6b701d612b428782fb012e4c1c54f814c9263100c1d446d182a6053c94a8a9f0da124be075891d02a524ae7e582f8924b087c203845c923b1adc2d992950dad246e7f591be922b0344a3c46078b524eac5da86068e670adc399490b924e2272484d1170d1216a471b92d2920f07849934905a1b214047de82ce9207316c2cc490188760c4c7db47b1880a24043d88223087624a2480c4050bfa31c4a3b48ff88063682477c437029523b682191ec8d9b1b9c37e86f70ebe3fe481286cc91cf0f34a4848e38d6e16cc07590110dae3f2c94a88c18f220be244ec421226d21ee89b8927264d1f7621c84568eff316c5f486c58872088227bc6b70b6603ac57283ff05f613dc3c8431d87fe0c72351c2af0ebd1a6e01291808caf10ec3928fd70332085c43d85d3012a05ec8be8b968c0f10dc2d491cb0b3114863569438895b16cc7e889e0892b148c05444938d0e404c64f873e891b063c20d91ac86bb10e4494431d8b661adc4f090111f950bf6826858e84fb4134809421388721662103c0d10672347a0c1c1e3084e48f48bd414b92521662057c68907e9021e29484ac80df08642da404782261ee4043814b04260bf40378047040e060c057925304fa1b2c159427d822605343dc93830a3e30bc26a80e704fa1ae2057c23706da02bc7d0868925f1060e08987b905fa01bc0c18207846647ec929814c830701bc0898213043a1ee40c1823524a60acc34488ef0efd060e154893324a501be08982fd042608740a580870f72124c037804703061b2c55b88ed063a0d720c1c113008e08743dc92590a42081c32b831d030623b41aeca9b18a2239c94f92f08307044c3dc85210cae0c742c485770a3e173c25a85f70c6619443a0929f06ba4bc41ea88e6808f060c34d804702990d7654d88e11e363a3413b8ec4863b08cc35192bc815f051c17a406f810e052c17e8493022602bc037831d0d962a6c476826f101e002c95e835d07c2279a1aecf5b18ae3a3218ec1a5022602bc2fb851f096a148436a85cf0aee162424a86330ca2238c3a040af8d8a4dd2037c0870296084c10e82fd0926044c0d287b900de148428e86c70d96175c10b80af11da22744908ad30db61e2a057c26f0762002c0c192bd0f32113c978406f810e052c10982fd0926044c3dc8495034a16248248027091a15dc10e88e304de1d041de831d06ba181c309868f058a1a8c3ee8c51015e1a6c03746a3a4e6010c0374493810e052c10982fd043a044c2fb86a3159e1ad446092590a3e12d429086d5040e173c2ea85770b121254249865121961d044718113087e4962471cfbf26b1230656786b502261ee436286cb11822aac476823504de002c0c1825b1f1a0ec44fc8aeb07b64bc2460c6cb11c62bac47688e7118123b6394875700864af2351c0870296084c17e821d02261ee4163927311da1b1415e920f028e237435148ed82264e0c28f86d509aa3eca466c04327311a8e1639273037e51b4365826f17b62a6c49089cd142e2a940138165056e011c6e042fd8426021c36b82fd0da62334089814d11d61b045dc86a30bf923ae02493fa919b051c932890c85fb1b5c109821d0296021c08987b911da051c34d925324ca4a4417e823911d6233456783d725e123b604388ed11e308cc11b8c4f05ee24aa476c113029a1b5c33f87b911da0a8c03791bc91df044c47748ed822623b4477c6c70a42131424a912c8d470b1c62786a31f72147a476c6d70d12084c10e800491d7051c929929105fa24921b6c23904660db2460cf1b1d8a19361848d7c897b) (ReplayFast.packedGroup 6 0x27d44fe88d914021b848038347068a07842f6816d1046209440a88650cde0fec05a84cb0a8611ac300485f974a1a247cf90250a051fee0b38887180e1e560f088610f2a47d4580477f8e32404c29f873f22b606143b0c67b23fe50ec678937108160d0411cc77f04721d843c7c3cb13a91dfe4f78b0102ce0fa23b0c23913ea27540f0874d069908e60b383e90ba62a9a0c2c2390022008c11981850729174e8fa90a5200d15fe94782888ac30f2c22844c5a08a4602039c1990bea01cc1df448b87960f0c54d40fb83c210342bf407380e6455426285d11f9a1e3a039c43b03321964960826f042e01b42e98b9680b7065413180fb00e6122c02d420f8ba6083a2afc34310e2217c3fd85610abe3892370d0352186401a303c1dd0bc207c480590008b1b4fdc570457fa16e430c9d4457d881e0fa22adc5eb183514e630887a50f99144e122851185f244841ca44f78d6a13b633f86d6898314e40748b348927040ca4a448f83c207ca1f1c77d16ad0c6618c82dc86bb09dc74d40e981d2291a108c689048a4f3a0ffc24515ca49a417b418ba6320542074c0e9164d04060bd857c81d30844080818b03fe03a45a4835d04363ff40af874d03c217945ab8b150f060f8c4d380d3063a07d42fe87bf17d2205486a8af887c7256c4ae821b033241ec83c8b4120e22d3a1aec101031607fc8f242d3865e344a108c101031607fc108424d9732156a108c4351ada25742ad91e483ff084421c85d90eea1b1c054895b27fd062e593818b134e03a45a480d328f22a0a0c5c101043e062c5ab877b16aa2424801418b950604040748b490e9a33d40c585e503fe093458a8b5518ca2be41578ad901ae511440c881d10121f1c84781f51572057c43e42af843e2fa2126ca8308462c52109c48f0d9107660059484831707740f08a6e8203291c5938a03020203a45a481d9162a062c541824d15f241bc1098b56849b2c540c58a83162a256c4ae835d16ae1c54212874d03c2179412689a718c61efc3e48815116622c41fd8767056a1aec5ca85fd07fe2fa462d917f04121a245b18305191909363a681e1043a2fa42fe9333124e44da0c5c74d03c217942118669201e45b444482b515f21f340af87c120da22a48ef933307f2032c2fe834103150766593874d140625744ad80e91692179408088ef16ae093457c8d5903b22a0a126d01516821d340f085e5049a2a0c21a8db518b6269c2fe8c630a561aa43e287c90f5622c4260875f055e2ae2126c74d03c217948b1842b0dc21f3444483410f8241b4454815f23be4ccc1fd80cb0bfa0ad40c5c3ff2899062601292a0823f0784999410181d22d245238a0316aa04040c38af90e0e485c0b2818a82032d543bd8b57164e0784501895d12b60c3c0808b15023e2a0c21c83131316269c63187c30f6e310c90f8ac900e22d0455c868b049a0aca08fc77b16ae040458a874d03c2108c8b687cd0f9e1f048368809266617f41ff9301048a423c55c41018e9a07849bd84370d8e316c5a785fd09921aa4a248a831316269c293876081d303a40808b27148e25744ad85e70e9a047c4848b1503fe2d5c1698425150624947fe8615134e057c020831d0bfa1adc5f4901115f2062486a87ad002e205435d891f114e13b218ec5e703c248ca169c909162a2c9c2898be90bfa45b495287cd0dce1f0485f83e321e507fe58a85a9164e25744ad90ed2776270457c411f81d22c9c523874d0bce04040f0821b043e2a0c4d380ff023e2d5c21581ff0f9a1f04836932723be510c1fd85fd01960d0415a86b705f6114c1ff8af9201e19ac58a411f81d2086c54181010b522c9c4ae895b0c0e43b42898b14820303a44ad895d164e2d543bd8b5702024ffc54141018ef62d5c0809343162a291c0f085e7023e269c90e916d15f21f343e08be9264e17f208fc1010ef62d5c074892f136a17f2080c77b16ae25744ad80e90436087c54189a701fe04042138a93237e17f43e886b7211a1f5c36b86d31c1246d434586bb162a4f6c55c410181d2086c541821f0ef62d5c5238101099e4e2c363870d26f6162458a91970eee44cc2e2811f0afe124a080d229168203a410f89a704362a0c07f877b16ae291c0f08b4f05a62c543928437023a04042138a931b06475c08f42d383261c4c86940e981d2291c59381e1140625744ad82d30bce1d3418e8a8309ee2d5c28889a703b22be45f485fd264e1efc40a948c8a2324bc2fe8429226e20648368809116e144490c8b148a231c5443a89050ecd0c765938a470e9a179c07481e114060b4c18e8b570856458c370944711121f341a08af902be1f0483688a923be0fec5f480cb056a17f40b8892d0ebe269c37381530b1a1cfa18eca03148e2c9c3a680e90a22512457c85fd063a1dfa27bc719244e10e491294350b321d544e340e994060b4c0748b41148e2d544ae895b0ef62d5c9bc89c5169e2d543bd8b57164e1d340fc87f92892042457c85fd09ee0ffc08e8d4a81d3291c1698b5512ba256c3bd8b5701d2133c363870d253616243b885c50ea64114290918f1f3503a65aa877b16ae280c593895d12b62d3c49d8a83149e10e418986050d6650244c28c7f01d2452c0a949858932269c9cb80771926325c39991d70e0d24ee5aa877b16ae2c9c3a687f9010e2be44d384f7289217f2482c6bb1572)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc8e19b856085770724011844b16322a1c01181dd0bfa2c343e6906d288a2caa15cc7231c31072612b802308921784226942916322cac0f0874d0952147c56d850f1352072455d83cb200e11bc41180cb01a620545a5823f87f61adc15a82f905f63c841c4875d1e4507262f0802304ae1124254942916322cac3a6844d0a3e2b6c28789a903c225840cc853f0a6a091419187bf0f861f0440a885b104a510c1fd845106820d1c1cf83a1073a0ad415d82b90afa0c4c0e4815f22e60e545a185bf2502164ca068f8129162d420e4c2450afa2cac3a6895f12c6066429a81c9179e3ea44328b430b26319c71c87870dde12220e4c1990a6a08240e486c7271612d45a58c67168507264b085f51f022d444328103098e132469e8d5b17522d2c0e486b7047e1004832457d8c06151e33f93ce864709140f08961091e40d463180cb02be2d2c8b986b7249a2d0c17c8b510a520ad408183fb10361eac846813d0646148e038825f0551143e0118b2b03c2258412b85e10a7e14d410c850f179e41e45a58b510f4a13244128865200e1efc55d93452069147e0f09445103a41b43e38825206a241c803815f13522aec10c9182895312a425dc32d0bf912a629f896112ca0cc419a8abb1352143c04b82450432219c83c8b4b0566073c5a18b510cc2057c24385250951113658c840d1655102616581f284af008c503825700462caca4b8a8684af008c503802304ae10ec2044257804617d4224853f089a1c940d290091f6e52649ab94290d8617442ec90450452085c12b81450cfa1b5c31e84be889b008c204cb2b0de62c621f7c57d16550db6714844d1c8109ae114949884af16ac98b42438582003412c411b80ba046a11cc72508762e4a118cd7320823b8a05ac093225901fe6638f5d1eae3d6403f8d7c8047008c05a40c982064f6a025c2f711d60bea011c4490046090c8c086bf0d8e1c642fa853f0096404c95d90bf0b5206749d580c9126d012e38c90130892090c8c086c30d7e1b1c2cc93bb0b5217d49a5946300960064008870903aa408410c80a280974aec365867b202642fc2d480c90096100c2c7806f01b2125a0f7c017032e21720d7c7611c7d01be17b92f305f5012e2048257051217f47dc9290804701bc0258ba5112224f40c984490e3242fc95d806f009607e49a58ba5112208dc11980230e92077437385e1035e1ddc20591ad0f9a1f0445481f103e6057c0658ca3080a447c17c41af83ba1db4365841b0c6e46b42fe87cd0db20be2037c5f527562e64448404b8a7e012c5d289131121012e2d48e370e32404c9dd84bb11220064008804b092e1b1c03791810eee028c2ea916f0412147a025c4bb112208dc1198011003e066438c9013257642fc2d485f50b1e172c2e085cf23021b2c02581af043207ba0d7c0ef059e06ba0f7d09d17ad02d6224853f0462048c11480b5030e090c2cc918108161b1c0f781f9276204744f3816f137e34ea0f7c449024608a40f794990dc107be09184490452151c1b640b5889208c409182290a7e02d411c8ba50c021b9c37e86f703de131438c90130246029c0fc8ba511ae27d44fe89d501fe51e4876807918e6034c2bb811d0e1a27fa11cc449016a07e438c934b0ea608c411c826b07de1e3c38c90130246029c224822919222754438807911a90fbe37e84490d123e7c5d2843d062509ae29f88db04d508e60fc8719089214fca4b902d03de1b9c0c2873f269624e41f740b5889208c409182290a4608e432388db0efe1b9c37e86f70f2a02d446883cb11951e5619a8e288c8f112411881230452148c8ad86890c8e1d84202880304211d862278e2a8c8f1a2413a83611c7e39142028389058e380410886250c8e4492291c53f2932148a11cc2390dce2e943bf42398b2e1fea118c231047214fc0c38599081611240fc82232762279c0b788fe847308c42cc823908761b8622482231386151e29f818702ce367c2278d9c847308c4370823906db1124201836d13ce0f0c4f7436d8a7e061c6ed816f13cd08e60b38719202647fc2f082390dce151c3ca900084731c64809873f22b6112412191810d8e02a429f818708061d8411c836d11c22462370c53f030e112411186e1137626e40b783c31b3d1b860b38d9f07ae0f3452c4231846214fc3708ba50c021b9c0ee8a55174a14fc30086fd0dee112446b89f512da43b4812874d0aee46042ea87b1239e238c500853913fd131638c86890e8a3e7c2bb902522ae1312370c6e1174a1bdc37e885f0dce29540fc8449044621c43c7c78f13dd21c637b8e3f0712235c4ea8ff91c091b860fc8719089214fc9a58ba50ea609ae0c291ec846314fc118826b0a472e9430086e70a4518060c285d38e7e19c433d8ff9208a4512291c9c3110e0784538426b889210f44898ba5125108c6118814b8e32069421d93572012052c36380a884730fdc11c83f7174a1c6429f88d713de27d44b689d50ec210540f0874d200e1cf441188250aee2054a2289dd11c627fc3d28a010d8e438a11cd1ff04722a8c58090df161d08e60b381910ba619945534231974a1dfc37386fd0dee217c38c901323fe1fec05a82351196234413083cb19f902d638c901323fe1fec494902521da3fe420591810aee08e43a485d5208a191c32f826b14a6014c291823123fe178429a89d513de) (ReplayFast.packedGroup 6 0x49ea303c2670c0e052c4c8460784ce26543a681e1118623141cc8607277622444c4848b21620d32303c995081a0e6446287191fc60f0224ed07f2515094e0118b5700462c9c129814b1629094e12980230e9a07844ad895d11224eec57c8ab909161272129c023081a099c4d38a03079a064412985a5168212443db882725d1094e1e6840d0046179c3a6895b12ba099c4d3833508a2208c4128827100a205445487b704a6510c57c83410d9a429a2e5d07f02fe49ec65d8ef30e7d0c8e03d8b20808f135c02342678efa099c0118b570bce25a44b3832309530664222c21923310c8e59685a114120c8c57f908907ae05943df87c3100a1edc2228b1b0e3a47ac239833123122af2222c40d04a50c8e59685a10a6e17dc224945d0dfe11148ad840d157a10fc25492c906623ada133c26706463fa40a58599081611242018ba507822b5c10c84891c7d0f062d090b90df6181a191c02302962d2458a83230b32102c57c8b2706860f0c3a681e107d20d340b28ab915ae280a191c14b00462c545d2895b164e1d3420685bf0bfa0c8c1e085a51682172c3a9876d1ff21b522e5c95b174a460486586bb0d861afc5a79029231a456c4288ab91056401a1e0c95b21d90c8e189867b07810ae61e683e11545099e011826716ae112431e8403165a2bfc1918a090332086425682b886472cb43a685e703c20f5c0b2908921d21f2403888b10b960c8c323d0d90d4e1a8a31ed4870dfe41fc8ad945d02be15545048445079a0c8e5968abd168a07842f391c884cf099c19146379c32380c40085fc84cf052c7f485990816112420188a3174a181c56b8219095a099c7154607804a46042d090b90dea409449988d7128224f4300c343073f05941f443238296256c4718b27162a17f40f0840d065a511483688252752239c1918af9073e280a2e8cb2d056e2b722e5c687263916fe89b8927023d095e2f082568957164c29284aa8ac317b48ca455fa3fa011a07dc1dd03c229ca011c02301f61f621d5c71d0b521a2499787430dbe4b3c80d8337875643ba08cc33d1c5103ee3be80fb004604645448b2d28a62bfa08cc02301f60cdc2af830102322e640ce93ab0e3a16a42f0853f08922cb4116911720264b2c3738661168a181c0af901b03aa08940388147252a3f7c5a68d4f08d2215c4308859184e1f2426f91de823311242f08b1b161a3fbc7da815f1046046480385328abf008c07d8a888a8f025c8774539a09a4b2a08cc1190b5251d411290208a3f1c6c38b87468773034c1dc448989162a8c1ea8ae0847f2af458d8b2d081a0f2c244415b89d23b4207dc337004608fc0ad877d15fe2cb40f083351a4203ec3408b4482b71df429f896912ce26ac56b815b157a0cc407d450f83c221ea11fc77d047e0cdc36881990bee008c5cc93ab0e3a16a42f0853f165a26ac8f581e123162af471b822d222e404c37386f70cc22d142c9807920021a140af8b4d197614844079295077a0d04a21881d0f8e123c065850088bf0984763423f80462c6c5968023066e25a44b3947d13560784206874d0bc2143c55e83cb067a114422f846f10462b7406580d3102a08fc5a6450f80460cdc344896912ce38b48ad40098c52002225ac77d169912a658d8261157912260f0846e8903059c9f18c0687730ee40f64473a1c240d2225c6bb0b6a280219bc0230efa112c5048b1b165a1c740f088870dce33748ad833688971df450486f3165911163be8b1a880309840f3cc2d25923aca07dcb2d15fe03ec58d415b833217dc2d48219180a056c0f391f8873f2b5c491947c872f005413941d7872a0ef20cdc19b0112075a1cac58f1f9a50f20adc1990b521c74368901b222a219c29e815b08e50cde5968a09168a405c55e42579ffe319a0e4c68b0dad008e0e480230bc2095c1cf833715fa05bc54383f316550cde0e480251f6e008c0e48afd02de178458c83c30de2157c59542578392008c12b8337150e2bf4a298b2a866f07240128fb684af07240118257150e2bf45c58b1884af095c01184490392100c10c853f0e0e395c3788afc857317f415b82b8857707745a5891b18c507261ca82bb04ae07240118b2b081e0cd40f08b4b01a61d34a3c833708762a1a1cac2bb04ae072401185e116561124207833503c2048c3a6833708760894543913f01fe0fcc3e8815f0f563fdc0e785770b4e01c43868b43027a14a45a843378e4a06747f883bf24920d0412f86bb0d8e0fe45a8881b02061fba192cb51056e0cb419242bb8046112415d839f066e50a45958a870392078412b819d0e4a412401184490bc214d43a68b4b072a223c1cb85d50bb21efc8e792fb14ea07c42bb810d02be11121cfc02313510cde15d802316560e7c0ee85e10a6a0cdc3df8fb5072e0d1e3088b50866f0724011839f03ba095c22485e10a7e07cc0f883370196057c1a3870d271605148be4347833a02642248b2b08222d4430887cd20da51142fe86b7123a0d1a1cfc023150d0e5e7da8cd919f24eba1cac53916a10cde0ce85e10a7e07cc0f880cb02be4d040e78091066e1adc49585b2868f14047e5834705f205340608b7509010d1e2028396866f10141cb85010d66096498142bb84ae07240119499043226a20e4c023163207245438b0d1f6a208c4b289610576112421e900706262aec30182510a8d)) (q (ReplayFast.packedGroup 6 0x8c5aa802702fe2bf42f3815f206a1efc40a834f004a0cf21a7c0c916562c64226905a867b1efc7da80c916560784127913f1f6e2a1a192c7c50f5641da180d32107e5093e06489a906020324013802316aa2cac12783a9150e103c0f085a30a6e112420180050e4a2e5c01284850ee6223c6728b51067a1aec08487cd0fa20c948d487c1109e2b6c8ef8515095a137c5a543018192009c0118b551656093c1d4819d081e07842d1853712c22594180817f21ce51d43be81d516b202440a2872503ae0d041a79443103a3fcc9bb833c875306744b089650889093e0648b2b081e07840118b55004e2c641d48a87161a1f347da906d1046401c55d8b19201e511457e824f15b50ea6013802301922d544b0896509510db60cc9198865b1b9c95242b989920db2127c17f0b460ae20e1d33528e9046670c82ff1c1d009e01380c90fb1009e0648449140e009c1118a8703ba106c24687cd1f6a1f0483688a91046070c4d483350231070e0648027150e281c2248223091a3ed441187cd115241b43e0841b03ba070c08cc11908a22bf41f08abb165638ac2f3874d21e6477ca21840507f6057c0658341048a0ad428841c38192281c224802704462a1c595844f01920cc455d848d0f9e1edc3e687c1031e0f5a013c1c30192009c224843b12c2259401184c11656103c7928403080a240435a87011e661d7479b41c38192009c21d83a8804f0324503802309822c641e68191082a009c4d48335165607842288825104e1f043db8c6309222d2c5a193551fa9009e0648a07004e2bf4744816507dd009e0648a0716320f3459584150386114441287c1104620540f0896112ca179c3a69445288643cc8ef83fb0bfa0d040af80cb056a442c1288313065a043c08581130412009c5a88bcd049e158417c86b716950cb641387b7140e2c640c883cd029a0f043c488d284a31ad412841c381920cb42fe833115762cac58c8415140e06441e6896112ca0ea41d5815f0386043c085820907aa1ecc3df83d787824db48ef43d5902a510c1a0910b1e7a494c0a941c381921d342f3832d0bfa0cc455d81e1082a281c0c883cd004613040e187b30f7e477c065814d078301c404d81bd0b362d0a0e1c805102a0fec17f83ad0ad2159443284c725f62d442b08b4b0bd2070a1d5c74d0bce078420a83cd206a1efc3e18805102a1edc1fd91f505fe428a1d4c96112ca0c4c198832d157613dc2fe434788c6119424a40738e4a067421d93570a6e168c5cb8bb502fe0754039809d00d2195a19ec347150d0ae6a3a8245012e4cd2133c71907821bfc37a8719004a4772129c0eb0299046687283d70fa50326064802304a60fdc1338449044a0ae42d083a9067a097420b83ab0efa2bfc55e83d502310eae22483aa882f168482e85e703ba1df457f8a0907462af219ec449044a1a6c3638403023a0cf46a58479131d0ea615c85a104ce11241128a5f067b112482e89308573099c2248225134e2a0c3be8b570d361b1c201811d01fe352a133c71d04ce0774a2e9013134e25744ad83e31682224487685d31406164437b86fd00ee131407f933f07c22ae2133d45d150509763be89aa84a7032412982b904ce0fdc3be83a904ba067438e81dd0b4214dc2248aff08360cf455e83d5066226340848b530be60e5422183be87ef1df406482530572099c12e8b1b15fe403c59643c18b421bec9ce42678192099c12943a984ba112411182670efa077457f8a0902ca0f5c2f3887321d21efc0388fb526b644aa133c25d04cd0db62929130867b168482e42b984a6517412982b902971bfc0a542b98192094c12e86ff22b60ae4224822308820db215cc2b90f1d099e3be8a8884bb16845d28fe904ba099c9d5822d2202445a133c5990d361b1c224840304464174205826703ba0ea44f38a9b15ee0f8441442679386297c5288a7102ca0f5c19885e708e509762248fe90aa5052e84d814a84a70324011825315062be40ee877d16ae1a6c2cc86c708162d3ca23861114063ed49dd882315720f54a3d42538192008c1298a8312ba2c9c4ad825d140622441f1425d88221d342f3895b12ba48843e688a90efa2d5c36685d284a7112458a8a8312ba2c9c4ad877d082e2c342f3874d0cd22d5c3e68fb5056a1c6444887c11152208c9a58a03091e1d4c1e680cb08a20b2c2fe82530d8640943a3825184a20be2129c95d12b62c9c3a68482847f40a48ad40c98efa03220a5c6ff0b95032612980c90b42099c22489ab047e052c58d928d08062bfc82e825d1579052e596874d13560e64206814b15fe0f0c82d826ba0da2094974423f84a603242f38b2d03c2099c4d585a1141208fc58d945d15fe0e8c82e8abc847f2cb41cc840d0296180457f414b8bce18f437f8b4d22b6034c55e833d047d032638c82670c0e03241358199093a00940a593bb23022c0424483350d761b1c0f085e7081e11bc22884731626034c411815f02062c444248fd5292a2c3a135c44907ee09ac20783c087ef09ac58040c98c0e1c641fb8199277612742458335004a16648c0840b0d761b1c22888230fd2205433083990e9a510c82d837101922bda330caa701922c921fbc39907ee10341e0cfe907820094a3080a887ef0e644a189f5079a064419a841508a20f0441386ff0f6e0fdc2488b20893b168437f817f093a) (q (ReplayFast.packedGroup 6 0x1b5c1198ba50d861b1c38c86bf0bea19ec3438ff90626411429d810f0afe3f2c42f410f84662e94361867b208a3fe435f82cd102223ac5b29371228a0d4c55b843d1e7a043c3c2485f8ff6031e28085eb018d15fe37a8fe08a230f6436986bf0afd031e06385108e870bec3a146c5a7761b12428d11704410bee86c81a990a20bec42188330da61d2435f898b08ae11748b4876f043e2adc42e82cd153e0b1400a801d03521b5c5d286bf0bea08cc3c68673029a12e429d90fa90bb1fec42cc1430f09214617d874394360ccc4be42fb908620cc3698851059a0bec3a4872d839209265d286c30d8e17d434f82331316115c22e91690ede1db410f82c5258e3c5c00a801d018a091412481a9092e0d5c1d493710a761c1c39685da8a9f1e3c3a142fb8da61d2436380a910662144166869f153e17d4421823322d2115c16292c71e2e1db400e80c5048a09241ab83a926e214ec38385db0bd2153c36b82a702560bec4bf8975079225ca428c84310661b4c3fd885908ba050c42848599066210c3a486d30d8e1fec22b845d16be214636b82a30f09210e2828a3a90671b4c418c2890d3e15fa266c2b108ae133422e428f851e09dc1418e9c851f39841478ed490573b4c2718ed090533c0417f8ed2904f183c39f44bb89762f944cc4825965e11a459a48239b0a0c24768425d84ba2662408c23320524bca401c5f7225101be814806e900325a43be894c8ff70b8c7dc47ef8c3614ec45247d9898a445c37047d3865e1b32269c14309a51b3636689988a0f31c428347b18d8e02a436186bf0bea0ea483290450a762b1a3d2ce510506383a027c659009d1e163c28d6905fe357a3c2c3030f091e5663c830319611e3e09b81311a611e3632786390d1d0f9654f869f258e0f921b4cd571aee0da469f463d8c7a33440978c788dc30aac32c93ce898b131415943f187e20cc437043f193320ccc55543eb9106204413a836107060fc41f58f1303620e7465b82a11d691e1e0218b728eff227c1de476b89ce3ca225ac4b51661197e3708aaa84d31d54822925504d210f21a4c1930691027e2bb85790cbe470a02fc05f013e071422e415b9a22056c76b43d987b228ea3b0c3111db20c246c64749a46a292a3a1cc6f026a08ba095c12b18de049c63c472d8a92163a17dcd27198e2fdc0988978859b0bec166471ba83e26a2095c12b0262339a384c0a3014e16a4452429b85360a0476a46fb8df632a4382c27f198d1bee14086f3852e3b12370c78115751b6662c8c530a822efa368ccb105fe32a2366c78113511a8e3518cd3052e3d6a351c29b0532331a342c843060a0c0c6c646819e560a4c78d467d84fe3a32146d161051a09dc6544661828e38aa003c631007a11b49c0800686230c2c1888d5e81033ddc74f8137005e020424c84a302e63dca32bc4e31e4d18f609b812b1b0d18be0a18e0e8c5b050c22e42d79cc23ad416b8ed68c471d7479843219e5e0c84792461d906611b2308c03b08d9181e3c6840e8c03138c44d45cf80624aa41e140db815a04a425084e50c46036a2e5cb0b04c22aaa2e4c68b08e5107e20f8b3b08622c2a2c4c2b7135d155603a85548ad3036402c45658ed62cb22abc9ff26c227f22aac0771559154e4b6807913f91456084897a8a233314162450f9f7a45dc28044fd8e0a1874164862e817b491428084fd0b9e02f2269c1711ca5134601f8af0898b00fc8b244c182ce3682256c2c7080d12a64728394893b032c9a0449b843606647ed44959aa6147c36b449398c62c8a248c0eb029d091e0af8167272203a205ac00b048e02d2247c3db078e2a8a246d14b021e02921dcc1670771122e12791928913168c0ce849b207a1c8436f83ba849b10d46b685f70499121639385568907129c7944479901e0532239c245055911be124857c866f168c19b908488cb32dc79484a31e4d118e31c862c88a3091435b82f8889f02a408987b8889b32dc0928d72888b0adc59143d587aa02dc43c82a88883091415542638dce07420cac26303290ae615c831b231906560ca83ac8877119c1e5441ba662054220bc6b7123a03ac460441580ee01e44e5440f8a3630ba1fbc0e309a50fbe3118cac84ab095445e43d786fe40da1b9c02f06e50de6274837887ab050448b43cb8bc231d21e1c03118d10f063128c44875717245b643a98d861afc36380a90c350d3e363872d0baa16d410e888e8693108c418433d8182326219ac5e712590c966718e67025631aa15dcfd507161552135c5af0555093e2c487212285008e3c080228193040c540407380ee14a409f40278d7a124a011c0c908920014064807304d60ea4595802700462d542d1824f12ca25842248325150e10f415d83130e0240fa192c24f066a03241d48b2b03c2009c0118b550b46066419e8b4306922d2c631852b06490d26064824f004e01cc2268b2b0bce1d342878adb04d60ea40118b5512ca25842d185e9069240fc37c902522f10cf60648073089a2c641d485e716560784127802316aa009c7ea917316962aec06983cb08dd01ce135802301922d540138449049e048c873822500e64022135c0c916561d341278afd067a2c64226834f078609aa19ec0250892100c06485e7165607840118b55049e0cf4247890718c6032c56d8b4b0bd213421d4c0c9089200140648b2b0e9a) (ReplayFast.packedGroup 6 0x5d676a82991d89043e141827f1eb5017e39c873b00bd03664658e7880bf43ec384403b847a0a0c1408cd2806f1b5c06c803b00be0a1c93286391dae048c0258023055e0b3468886d31da61a7c27380370d0e02b4598845d043e217a056c50108c2230408740379a223b5c76984e70fae0b3458f82c70c7205d425b868f067a3b4424c8d5f006e0de405681cc855f051c7074287921a39840a3837481b3017c047ceb50de632a202fc2850076232c02f828304fe3d6c7468b1f24ca010c14382cd06421a1c04782af014a0364369408fa4ca2c7c7ae808f0eba3d82047c8f10096008c37b86ff252a24745fb808e86430b341ce8174850f0b8c0a0878480bf232c0918f2d1cf23c6c1438f2b0c722c7c93282c700be11741578145028e35cc1668d1f0fae1b4c79480ad0d3e139c190868710bd0c8625b868f1e4e126401b8379039b3f0c06e405f9e5a23c4025802300be188c9328b1f0dee1bfc48e86611a3e1dac047c4b5128a3fe202fc66102e900ee33e808f064232a40218c0317fe3ad476b8ec505323b5401d86870e121ce41c1403b8cfa023c1908ca91d8a3ad414c8ed50076115c5ff8c030c72010c02f845d039a1b4c25c84b30b1e1dbc199871a839b029c0e6865080773b5c01d8dbb25aa0e0e3ae8eda80772c7c16386391dae05d41718eaf0fae1a4c25b868f1da220ac24c862900750c8604786f31d69023e33e808f06420a141c1828304fe010c22e8c4918963d6c9328687014e1c240a581c70e7203a494a8ddb1ec215047ab4383986230cc142804308ba3c6c1438f2b24ca1a1c05387090296071c39c80e9252a3de2190c08f0cfa0a14190838304fe0b341cec33d0c990e0e68f87911e5a18e458f9265058e0d843eb8f29096e1a3c2738f27093218a41bc882f106e1ef444686ab0bfe1d7479892d50706372c78d8f13073a160a190c08f050a19f4190828304fe3d6c5b282e305fe3bd201dc03b0c3a1aaa190c7911e5a2d941718ee30d260b1c31c804308ba1f5c79484b70d1e3c9c24c862909c61aac4458fc1062a11b46b9803b255a071c6e5408f8cfa012c011808f050a1844190828304fe3d6c0218687014601746938d7d024e2662190c2cd050a23c43c88c311866010c31c868701461c2400d805d0e3a1c648268d730d3e10fc1904611811e19f41428611050609fc7ad8b650d0e0b8c76f87848c231e445b2868705c63b7c646408f850a023c0bac04b00461f5c36b84b70a2a1404598408f8cfa0a143eb86d30dae12dc3c68b6509320b1c171808f04fe3d6477a8f5d1eae1a4c31484e31c7e1aac11481c71116376c7e08610811f1b5c5b282e3058e1264475804311e23cb47948f271dc618a427186930d56222c7e0831508da35cc01d80b7255a372c0ba808f174a2002382ccb71e52347c09986cc850b0a141408704850b32dc1428f1a8cfb19f475a8e6105163b1233ec8cb0cfa39e2465c27904ee3c6a13dc28d04f639e2460c5a10b4a3f2a45ec5c5151d22962fa804323a21c22109c5a5278a403410943978cb60e5c15e48a38e8a1694053489b9006321a321cfb129050dce1b986428f031b3423ec47d0a522d443c08b3288fb11f4597477d8efa2cba23ec78116850bf633d85a905f911ee23e847b0016180c137464b86e63dc4321c4a7199d0dce25084a319a50a566738d5f1b12220c6ab42938c960dca148c2911d3a328414e8e8c85230a54148829319a50a567ad8295198d145628a8f770c8634d21f1c3e31669220e32586250cce491c95546a18d421dc243dc6a10ee921ce71b82728efb1df45a243738c4a0a54891837290e3209423483e28c8713947b94515a61a139c2718d2e818f2d343bd8b4a809f3b4c6548ed11056128c59e404b8dae031c02586d3106621ec50d85151e563c6c143829d1d6a013c65b451590f620cc438851500963cb4369864f0d0e21cc22b864308b921ce7948f2d1a3e0b34273869f147e1b24396c5110a01190e32788f900922d9439686c110e603ac3218a3e90f7436428a487392fa2d7c6b98103148521c61ec80c70dad1f661118e2a818f145436986c30d7e23c436380a90e32012c6188f2d186619ec3438ff9208a20c43ec82cd0afe3f2c06347d98d861b1c05486890d7e1cb640886228caf1f648dc86e08c8719ec3438f2908fe195a226c44d1a3d145641985151086012c79688f10da61d2436380a91436190c70a8ab70e591e4679582871e351cb675a82611459145636987491066210c02588f10f22347c166872d153e35cc28a86d68c87190c31140c58d8e02a436186bf208a385416292c71e2e0074062824506ae176c9b885e90e0d145636380a90d7e19fc88990651e524894094851512dd1e4636387fb0dae02a433f82a306261174646814316bd1d0e0968d728df734fc1848dba838b07340e2858e85f7394c72684e31c9d06a63c882cc821f08cc29c404b8dae1d0c0258ba50da61b0c08781a90e321afc419823318560bec33d86871c2a411455b92250a66217c16688eb16ca1bec0a38be890bf1fec162879102b7005400680a480971b5c3a1810f05f6286c19585fd02b60b340258be9028e050c3ca82971dea0c0c6be415b83521a1c369864f05f6286c419869f0ff6037c364815b0a233f3c1068fca82b7140451f8bf704fe056a087c2fb0e8606a436983d90a22)))) (q (q (ReplayFast.packedGroup 6 0xe0268ed71d6a012c011803704ea02b407282cd121a344416c80031daa187c03e8ec5067a1cd46af8a630fe61fc4440886b0cda199c24c80c50bf101f6026803701ca0ac4001ced71d6a344416c890d17fa3004025802304ea0a9c6548ec502620cfc3f987f10f361e8400190951da5000e01580dd0006077c05985e70eb601f42de81b10f9207c2072c22f009a32a40568eb5006e0aa422e80e502861b4c6af83030ff63aba072c0ad08ae1174024804d1d6a05cc75783031abe02dc0778209009a3ad447880371da6225c09b871b249a2d7a056c037015a03949c4890c81cb1b5c056803f009a3b5c75a804b004600dc13a82a70cfe1a2c73082d70c5617f4072812301d6447423f803d1da103960268037015a0a9c14480bb0d1600fc47880ef2852001492687811da502b601b82b1009a32a476b8eb50096008c01b8275015a2434688813105b200ac3458ec50bfa0cfc12287f30fe21e6c3d080c501ba1d740018b311db601f42808cdf036236ea062c4db09d23f3c76840ad806e01346548eb5055202b476981370c5e1b32056c04d1d6a357c1818eaf01760b8c15e404d815a243401b9389015a06a401b80ad121a4e2401b8bc5009a1b5a02bc12b0899013602680ad121a00dc22b845d0d16015c5af872d015a243401b868b054e3f3c062854f0a2a267a062c68b121a3f3c1538cb71a3e3c9c3d78f2880af00dc02680ad121a18e415382cd11e2015c072812b0e3617d43b0830917620312072c8f1121a18e415382cd186630c465b8d1f1ae6049438d80c5063e3cba02bc0370d1602b448682a70096008c13a8fcf00ae04ac072833f0fe63f041848d8b18f236141e18d8681cb0c246c582d919cd015e65b8d1f1ae6015c09280e4815b00dc1579389006e02b434482aa855f00dc5e280ad815a08be36b8037054e20ca056c037056208bc026845d015a03ac07181430da62ddc11e40e59e5a3ca479384650b9d02b605680e502e702ec171887881cb013401b80ad08ae1174024822f0cfe19d434584db055e039417e832108c250bc36981730a6e23c46198f2d1dc60c546b9806904122d7c11086c10b46186c44d86db0c450c86163804d08ae117436982fb02e708f45af86c70e3604dc0b942fb9e5a3ca47938ee30c520f0c3498fd8855f00dc1ea823c845f01340568c3f08ba08bc0a1823c850f2bf41e989e6845f02b461f804901de02dc11e41c9a2261dc20b9c2ff1e010136026890d006e4e240b9804d035105ce36b8037009a2434153868901031c142a786cc809b1b5c01b828703920abc075804d1f9e0b8c16381230096008c13a82a70102050c715833f0fe61fc47e0886b02e6394c17f8eff07863c020b9ccd51962333c11786930c52138c3554081855e0c84026c6d7050e0abc07582c7006e0724091804b004609d40b982fb02820dd419f87f30fb63f043cd804d00ae02043888e9b07863a6217dc287055e03ac01b81c902e60b1c02580230706051c17d8b30870707240b981230096008c13a8375067e1fcc3ed879b009a015c040871106f30c246ab404d809a32821bacf2d1cf232dc7948f2709461802157c2af0bfa0a1c269823c855f3ee436942878dae23c401b86890d160a1c02482af05c60dd405b80ef2852001492687811e020bfc7944375806e0124157832185c608f217ec321196d0abe1ea80ed017608f2143c0370d161a244788289017602b49179429000a49343c08f2925be0c246c341cd8e863ca2056c2a9006d018e25294ad0c4d01361208cce806f1b5c056803711e219c433d8375009a1c645d28e15208a4894299404d809a02b401b86d306ea19c434381cd18560a1c02180a500ba018c1f2823c850f21bc48641cd809a02b401b86d306ea19ec338868711e2029ca1285a908ba086c44b92e3039a499429c869f047b1e1464641cd814e16a4478890d051200fc34f8b81014641343f7406580ca1162056c0ad006e197c0328456825b010c8f940ad806e013a026c04d0dad019621b82fc809f08f455d404d806e0194769804b004632a475a8137039a26241ba863911e2117410e812d006e0a1c36980651da6012c0118ca91dae3ad409b81cd0d0e26241ba845d1d8a30ac31c864f13aa0de40d882cd1b761a7c02686c927f61444056804e850f012c011803700ca32a475a86d31da604dc0e6865f1312117442e81a8839b3ad476b82d7039a3982096cba5050d019601b82af0da601941ba845d106204b40d4837996ca050c1718784825b01941ba8f2d196e20c46158f1b025a2752143ce150a6504b60d882871b9501964788375106204b4032837885fb10e4299406586ea115c22e88f1106204b45b288eb05c602c434389890c7a0bfc05b806904122d7c032800105f904b665b89891c56115c7948c3118661a1c099812d1a3e35cc05b806904122d7c03282fda282088444b82fc86eb012c0118aaa855f0dd40d48375055e20cc01b8b6505c6197c42c845c86eb0abc419803706f20dd41578833006e2d9417182ff131204dc7804375855e20cc01b837506f3153c4c4437596ca0b8c190c2ff19610abe1578833035200dc5b282e30cbe11740a18c8c855f32dc7968833006e1b4c794865f08ae11741578d1f02662622157c78d16ca0b8c64680b7041201941108fab050f4b54311423d8ef62af20e6c02f21f9) (ReplayFast.packedGroup 6 0x7244388ed105fe3bfa003c0fd00020084365869516f20a6c00382330c7e010c9058259000a20048ad8539186a1bfc2d485a507c645440a283d9004613044fc40078bfa0bd49448821016e050401f80f10976136c27c8eb51cf23c9c2508006853b344417f8d1485370004010828f8d9600ec15885cc83930a3c68f41c5999e3dc42538f6e81fb000401b80fd02e70b9411e40fd800200dc31f823300421ee434a8005209a08f41608243001a462c905915b1fc630d41f183d9004627e40b380fc806f000401086cb055600da07ec6fb1b95037e2d086f50e79030614d8ce68147051c40640378042000436580e10b9900860b980011f3a00040b98699006e0afc1728237068e030400081730d3200dc0108237057e1ad41a3926f058a003400a90650ee21d4c21c82e519b64dec05180e10a65028e1a38673014605340a7821f0149028e05180df00ae2622010c17300020084172863f006e1a6411b8f9d037e0d1c006825901761b52010c17300023e74010800102e600dc11b8699068e030615580bb8c660722010c001004200dc0b98f9d068e08dc17586b7055e197c07080df05523bcc07e941b09ca345a010c00102e600dc34c8237037e008405d80c1053a0714157865e838b008401685f501c2037c3199065029e1dc43a990450ce6194c0e2815a853b0d1c2fe800102e600dc11b8cdb053a0abea1d86d4853b197c3668339055204a66b981291e51049e09381248537347c0978d3084bb04bc6a541ad802a47a2092c0e11d6a39e44418f2a818b003c1ab4037806e1b52048c021024a507201bc173006e000475182e50d32336c0998091057a1c6a048c2e50c661a240d64037806e0a740b9800101220b1c17586b71de6031413a8689067a055412e81230ec200d673c828f1ae63c9c01a82410f464f5212ec71b01b2081e09a81271b0d036614780c6818b00dc1038c2b02e608dc00086990a3618cc14e8037040e0364338861b209a05cc22e84570afe087420580e9018a275414d8a1a81b305cc02780c5867a031418880d8840f0a7400080910d6e3bcc0b982eb006e0cf40aa82071312286c0698ab0840f03f4a0d84e501b204d44cf41559a3e34441848ce6812300049068172806f001414e800102e61a6411b867102aa0abc4b880fd006e024417586b71de612d4a0d84e50551024600089710d3208dc319851b209a19c40aa86870d12336c1038091011206fc00e80c1081e053c24b81c4840f056c0df40378d0e1df4319851b209a1a24384803f006e1adc25a852b04b900de28d85fd07b2081c01b42a99a3e344413b8d08854f12f4575429d81be0aa4000863302e61a6411b86890ce2146c826861b055e0a9c1758133131230ac0a9821d011e286c4ea857f01d2061c14e42a782e60aa406f80010d320a9c66d82bda5660532153c17300021a241538988855f1a242e642a985520af2099c2af02663ca43c78cd0826704cc09a8cb6857b037c02742af9a3e1e3c63742a78d32336c16080c100ad028695d8b8d014109ee13a8f2b1e36372c1f5866c82e709ec0b9429d82ce36ec6f4830b1b95023e5e284570816023c7f189d5143603a414dd3b114a10a5e021863f0466096495a851f0e890a16344890e807700ec1428eb4851f3c9c2728f28851b0ac426c428580760a12144c2cb1961012602482f123390a1614d8ca884f709ec76c82ff1e0d09ee1828840811f0a14047423181a21d220bac04f021f08c4087817484631e4475a422f8a9e32dc68f81331e51077e36a80010c6e146c35781c9108607660118948839b49ac15641c9a0ca07220d8c20903b24b420d4c63b286d036606c8eb482e73ad477183171e5d03f6794835d1da503861478eb525063caa06fc27b051a3ad2062ced91d4209e47af404b8286012a058c3970d4101fe5f6845c80df1a14118404b80ce082496840318d463cac78d829d196d000e3408e788003000c3698001059a24347f380fc80031b4c00180011fce20c2000c003018a1b4c018883125821ee432c804b046a117422b86d7028e087c10e8ab7076a0ecc1d8863916ca23ac07b91690ff60b1c07080eb0162005c03680b303d6000406f834b0d924abc2ea86e526564b5403780e925b6013c0b98297293e01fa0b9cefb05f5037e309869d01be51742f54001976230c4181800081bf1e343c9928523b100c606f86d6805700c40158d2e826f35cc7958f1b01fe1cd454340df9066000c36986590546037c166883300060a8c5b288eb01621b4c062845d08ae2adc1738437086a0ed41d983b1044204dc65d92d5217d04de3c6804f0e36169c1998c3103ad031606286d681cb39e465b8f2701ca29b2095ccb71ae63c6c7938f2b0e6a11c2092d04d2575039679384a51e55031600186d3018a0a8c41840c58da6000c06280fd0599031600186d32582196411a80c50d7e2e9407b8b63101e03f4005806d06be0a249fd8639208a0ea48a2853b10221e343bc82230fb205441f840c58da6031405d8f94818b031400186d32582012c011828916ca23ac5b180e501d60014343945d22be12d44128bac81cb000c3698659101e4b040258023000a17344cc86870c7a1df403c8cb681bb18f40e68cb6818b19ec00240b38f2a32da056d117114501f688b8b9b04e501360058a40806f1b34a1d825c80071b5c0018689006d)) (q (ReplayFast.packedGroup 6 0x1c119800100422e9431f8313007e0034363811d08722d7c34a906500761b2c01780430bfa1f4c71540438002008400386c7001a08cc5d2863f062600fc5af81af023a10e454f86b700862cc40508527166500fe000802102e617f478b80f08077000401086cb026600ec01f82ad00d300344c4403f800200840068007174a1b1c119863f062600fc54f806596be0552021c233174a18fc18986c7023a082c21c83a90a761a5483286c3208a1b2c2fa86b70d9a037c2ad403f800218fc0108695040e08f41728242801b000403280930042003403480ed000200fc032800700422e94365800d00ba0a5c0a2802982ea197a006c0ed00ca00fc003800100421b2c02182f501c200a40df8015001a197c95a90f48053000401080ed00860bd411b86cb01c2019401f8007174a1b0c34a82c70d6a1adc3a382270cbe419455581cd0e56037c0118125052a00a441181f101b63442021c065007e000431f804302e60962076c06514320004010814f007e001c365810f0215019601f802100021b2c01d80651556008c50d406581da04640a180070042000401f86cb0076019208cc00101fa03b2085c21d22d214ca076c00100421b2c01d803f000e2e9436186c70d2a05340a98069046618fc8329045062608245ba825b01da197c81485d3269503b68da85328127050407e403f8002008401f8cdb0252050411e403f804203b401f8069953e0bd201fc0ed007e001c0008021174a1b0c34a82330c7e419482283a90a76081c04d809701260514034822f16f2482c11f81190216494c4018353265616aa117c001004206bc31f86cb0d6e0b942fd8b310142072414e84e51c99081e000802102531b2c15840ed8002008436582ab0042000434a80ed02e6000201fc02100021b2c0948207055a051c0a0803e840f21bc14641298002008436581290002008436582ab000200840a6809b0d961a5400386c3040e092411e42279e52361c1848ed2840f2e945e2915b05563e7c094809320524f0411e41d983b223d20f8c309052907367958ed5061236220d8c14125bd05567078e2b05fe386209ac2271c9e0974715411982321f62050c8291e5102464fc83d31615023e111814e806b00d468f402f85561d1495d80430b4a4542009cf7519a212947b74007804200043658007002600bc047845d05563e7c22b873f048a183c0488129043a1ee428f874707ea1b7c2bd83bd088d024600086cb05562f1402184571f3e1174048805d041212540504091800205cc155408f805e000400380210d960244047812988ba051415841279d3a09047b840d99a120904697408f800200840098007005e024409386b70e36023c172845d08ae036414e813510510366104871b0266347c110809d10da0362047c0010042023c01741278d6e1b2c17881cc812300bc13a800100261adc163800708920244060871b02aa053404d886d02e600d419f88230fe61f6c12083791cc1030606082070251024601780010026008436582f1055500fe6a58e2b0612383a017c00100261ad400380210d9600fc07c802f024e024461581b113aa07c45f48153153e08ba092c1251a3d07c610e8a1b0bce294489581dd0f9a1f040f8816502ce2a6c7d380e8836300ec0d8814517d1024609380010042004c01792c30d6e00fc1d586b5000e1b2c34a809103622624099833d045f233417a41b181c200ec021825a82eb1e947154127800200843658174805f00fc0008013058e001c22480210d96136417580e1009e1cac0938123028206c4368822f05fe39840178ed4845f39b4781802f8c4a00bc88e41b19d6a39e47958293196d049e00080130d6e00fc003845d0362115a048cc5b08ba1cfc5af82090dee4a6c44b861a807f000400981730002004c16380070892008436580e1009e1cac1478295007e0554092833f0fe60c243ed8e6107823b5201fc0e1052a049c0604013800e000401086950bfa004c22e8091007e051415f80f0822f3cac794827b09423c9a078c155191a0b2c75783091ad100fe00080210d2a00fc31f8091000e004c02182592416115c22e82330bfa03c402e8209022e2d7c44b80c3253608fc38d832f0462347a078c00100421a54076c2bf0479035638d832f026d02460038001004200fc31f801300860964365886f051e02dc266403f8002008436582ab000200842fe803f241e2de43dc82370d96038400980070d2a013c0488c2b14360354359904d0582404c0ad40d581c217f455880d702a9024601080010d96038402785fd007e483c5bc823700261a544c480d50d6602440df40d581c217f455880d502a900fe01f80010042023e36582aa807f000401086950d96004c070808f0d6617f4027803f028e336c406403f807e327404880ec811f1ae4155863b0e7e013a009c00100421b2c1588012806f3c0c1658d32802700040108695006e18fc3658007051a08bc119803b24e60964027898908ae0404009904d029a054c104808e806f000401086cb007617f41568037241e04cc5bc814d131100de01080010d960ab401d85fd006e13e425f80f1051f000407eccdb047903c65bc928910420dcc55640378002008434a86b90d960ab401d81a9009d001e00080210d9603f400386b50d6e001440084b5051e017401b823305e20b9414b851f20261d142fd877d0b42) (q (ReplayFast.packedGroup 6 0x47ec36a86f70cb20ea44008ad2806b41744394013805e1a241598003000e16bc099864320ba2674460864b002500be344802f0da900c61729202805f1a2415980070006019c03e915b001a16bc0a9905d0b4246cc01c92b8801b1a24003800300ce117403e8457041200341104029807e32da010c64b0cd9002e65b8f2b00163c9a006c00308ba001c22b804b0412456c37386890566019c03e8001035211243958275046a048c00680e90daa190c7e591b323fe1a5432c85af00aa10dc86b8f9d0dba15d40108245071a045c2fe86b9006e136c0174021830e00843cc802909b61adc2fe8037005f00bc1658c6f00c634ba017ccb100c63bfa014c6950d72156c16381db067e42ec3f989b71f8205ac6428ced1bce379441a8de2802b115c19e845d00960bd2006c73f0b421bfc86b882704e5002e0e48062800700340058007002a203c3c486590cba000c014800500de00b42dd941d0ef25092014c007001a0054407865b00c203dc3c4800b0159000e003800d002a203c32c806101ee1e24005800126f600a4027871b00de0ccc01d80028053203c32d806101ee01f44514015801a001c15286d5001a001c15082a5001600043708015005e1b3400280c10d8e0d7c66d8135013a11f40148f28805f00540008007001a0a9415086e100c2002c22b916908ba389c055871b01aa04dc06085fd19b61adc110809d038e0e3c01480c7025e14ac1b48aee80533c041818d86802b0004003800d054a0a8434a800b0dc2445c8dc8657035a1602006c015000e0004005800d01ba2624037869900760a449d380f6802b003400580010d960374014400d8002005466d806f000200540058007005e003406e86cd0d9645a4159805905e20132017c0070cb2000434a8015001608d436587b9047e47ec32b40158016001c0008057005e00c4366871b26f601bc00a80b105ca0aca018c02f00021a2403782b305ca4832017c0570016001c11a80010d2a196401a86cd0d961ee411f803d005e17f4283920f205e014a017c057001600d4366803d0e3200043dc86cb000e196434a82350e8e037c159800100161adc3dc86cd000e08d417292db0062010c017403d80021ee436580070cb21a5400582130efa00f425d8cb709063caa01ec77d000e08d400086b70a3e1d1c25a80df10e24c440e2403580ae002c0038235000200d438d86c70d9602a401e85fd0a0e483c017863f06263854205843900ca1cd493f85c71e3501964c98983132e1d344c34053805e12fc021cbad225e267201ec6c701521b2c22486590d2a015c13a8235058e1ad43a38b8f0626419470a853b00d615a49df802f01664dc4383853f0a9604ac5d6802b0c420cfa01ac449000e000402b8275001608d439581a90d960acc7d887b90c860fd4460812b006a45a42b4802f01662eb4252899c806b1a54655851d099e1ae416382e5067e1fcc440802f01662eb4252866c805f00bc79540158caa0a8c13982f5002a4b62018c1a904f900a60188988801b037438d400b801600a401a800080171ee4000800b0052136400382350cb21b2c55b880f04de0a44006804f0cbe385435a86b301e9003600086cb0016001c32c880f02a22adc88b800d06be45a4111400d800200a400580070cb2203c365826f00da218c02984d90522336c0918cab0b9a112400682c711b900a6014800b000e00f436a403f851231ba01ec65508f100ee34c82e50c7e090a014c00b000e196423c400b800200a4005803599b601ba014c00b000e10640a64021944e279c52a888703c2296a006c853175a00f401d80e4801700043658275000e003400580290dc20acc04d8097006a00fc2fe85070146008201fc35f0002001c3dc8123046a0b1c35a86b706261ec443683b10b56023c9b8854d19b6051ca0c8853175a1f640d7803b8c62447201ac0010d9600a41598097001a1b841af80070016196434a87b9046a08fc8ad8ad30dea023c0a38187035e0a9c6d040298002001c006800b0bea1b2c32c86950f7209d409182350c7e0a8401483a9062641140a68151048a14ec7dc86b909b613e42798bad025608143ca8223035631ec017cd8906063c0a005c5f50d96196411a898b08ae45a43b693cf04e618fc15080290016005400b83a9029a09140f5853b09f5003600086cb000e196434a87b9046a32ac0178005047e456c0d4904d1f621d1495d802915a61b7c37a851d09ae15ec15985d7001a494a017c0010d9609d40918449005e336c78b82e5029a0b1c35b809b10da00d419f87f30fb6036409383c11d363a6425084e5167900be22e84570816087c10e8007000232ac36586590d2a1ee413a8123046a1a9c017823b0c7e0a84014814d048a08fc06585fd0d7223743a484db01c613e40558179175a04ac074879500764ec40b381ed0f861f1442d87e7180e0b7c3738303056e35f46cc8a728077281c63d9215056e3c0a017c07f05e900a615091fb0299008690782a1029900360c3815c800f000401080070d8e0034014802f00761ad4359883a8077001c01086c7005200bc000800d28ce336c5d28065062500be00080fd0053003400380210d8e00ec01482f50236000401080290d96038406082ab00d100a601d800d000e00040108ba50d8e1b2c34a82330c7e0ea483283130a7600fc08e8b5f087200bc4528028805f) (ReplayFast.packedGroup 6 0x2864a08ba508a608741898a710142077483e80e8813f1d340f083ff20fa03a404f80a308b610dc21c80ab14ce0adc1e98e17015b48343f040ab8e9a5122051cba508a6087405083132892244a050c5e90d6611dc38081c1244640e204fc74d2892262c53e403d8c0a34ac7b482c308c500ce23b8701207215741bf92b880430ffc2fe8033140e00cc1ff802109b603cc04f89f48067008401989a91656047c3a687bf0f8a205442384ef16a21b1c9bd80a2806700841ff84db01e600cc04f89948067035c1ff84db01e61aa401e80e9013e0ffc07980a11a0202ac35c8699006502ae38086331a061cbc67f40a19282250c22983130e020cbc69287311a39027e35480d70bca136c08f874d0f9222c43af87310e5e33dc049c4531a5634a436586330eea1d5435c402187fe17f4010896d004227fc503809f0bce27d40f080d123be1efc3e488151162024c2059444812727d43a688d711b60ffc04980e90dd21d7c03e8170813f235c46d89f501a2114c8ef8029011e0c4c3e189fd14021acc41f909f09da2752010c021133e26a44ca81e10e9a230c462907d01d2024c21c94491301024e2f483ff0bea0c4c359870108ee02f42ae408f8d8e0c1c3864029857638240148312810f131c61b402181a2023c0498087165625944b0874d23be1efc3e288150f5602845a180770042027c70a80a3913a2c6204fc5e9168601dc1ff86b325321c0423b8c9716a215742688073070e2114680402183c22d54443803f0042185c0c8809e8143034459591df0f7e20547da874d03c20aec9bc8b5516a2221c8db8617113a027ea4c8b18810f024c068803d01d20aec04f80a1128625040438e1516020f4c1978e28810f17a494c870108ee2c9481c8087244e29c2050c0d1007a03a415d809f23be1efc3e18fb50f6e487c22d840b086e10e45ae8a66813f03444a98951164207843a691df0f7e3ed440a809f1c2a2274587409f8bd24a643808477167e40e48db922714f5024e06883ff08a608840498b2b12ca25843a691df06261efc3598815113a2c649bd8fb706be1b1c0ab88bc8127114c06883ff0bce00f407482bb0bd2024c03b809f1286250418992990e0211dc592855d065e14a40af87a8813f01dc06889070f861edc90f809f1e2e0adc1978d1309a232ba04fcba50da64dec3bb86b30d5a24f4832409392a625445908313253201f459f82b7065e040c6b281571a25023e06883ff0bce03cc5a58b23007a07843a6890701d21efc3e18fb50f6e023c5be8b7f10ca131c0498b3d243e4d0c588409392ae2554591859f186e2d1c8db8a7d0872457418981e926a21cca047c3ff01e6114c222807d05a5022e81881b880c7018c65e4081a1fe4f9a03fc5b926f501f678b887a80df28d4549897e80db3fac19a40698e9a01a2035c81d0f8e241a034c1e110c9018e7d18c6280af2b0498886d680ab10c49d8405380ea0f6c8a34051899213aa025c4050b663f2c20b404984d2027a021c18f00ee318201fc1dd031e00aa01ec16703da1f0c42d818080770b643af4039879a06442068e1a806f2404804835f047213dc96040358e9e0fea018c56110ad00be0c8802b8b2e3a0c0b381b68053182c30c8703030900862cb8167036e43ca00ac18f03ba17840b3903320bd004e0b385e703c21994874819100ee2c1a006c7132209002e1bf83ba800f177441e4003915e1f7a000c0070006019c00092c101ee1b52000c007000608d4000800d00160a8400a8f9d05ea06c40029429249a49aa005c00d000e000c03382350002002c01080131f3a0bd4968924f000a50a4363900904e6180c937804b1c3238ac1828e548027008400580070006019c009802925a1004e005800300260002010c00b001a000c003800100563e7417a80b70286001401086d50c66077a010c067004216ba015cf9d0c5a0bd2014ce2725d9002e006800700060004151800b05e202dc43c80b700ce050c36a845d0b5e0014010d4990d8e0482005c00d00160204005800700060a8c006845d08ae2d7c36a86c702661c6a005c00705461b540068021000a001c11a80010c7e50a418985f50246000c01882a304ea019c34a85af27861b1c1d4876d26e2054c48081210a76030c05f85db005617f435c802909b613c40058039006e06ac63d8d2f05963bfa015c2450e0e15242a88547007100860008007000600c4151863f001a019c07c823504be112422e8457043e087420586d50d761a5432c85af278610dc1da83b30e9232ac2f9810d0a32145c01085fd0d7200ac230846700a213d481781790116461c074830f093200d47958f1b005e1cd461a827a806b17842fe8037005e1b9c61a854302ba215c43081db0fd21f242048328805f17843ce83930e5e057c07d8fff0a8900ae85484ff0b8217a45ee40218be6142431f82c7048a1adc010846125b6122c2fd4021824609d4854800b067e008429f81870e0e16ac36c858e80173cac78d87350015008613a87f3110200ac7b88f571ede1cd4010402b8fea21543f98fc1006a00ac1f78d331eea192c017403599a631bc668912f005f1394296400d800e000c0338689001a0a8403e80350b4a00bc0a084c4805f00040038003001a0a84009cf9d05e9003634486d5001a1a24159800300020124009400d8d120acc8ad8001035200340038235005e))))) (q (q (q (ReplayFast.packedGroup 6 0x1be41d486d28133078463180d30a561efc3e288150f560fec09f83030271014645087e5053d00c6048872b00ca01bc5678a3b163a07842f385f5006229dc05e8725033a02ec555809b166a1ba42ca900102be0264597805100962cc2028c535197a014442b8b331f6a33ea05dca77163a25344a48245012e02ec1598b350d16444c597888f1666014420b8b30817b2c7453b84270e9a28ec4a68949161610f48b6866906261f3415a82510f82142a018c72b00ca01bc5678a3b163a07843a685e7016e219c1a78b350c822cbc5998535166200c465e409b833a14dc2d1817f072a075c04c838106fa422c1b790610e510246395806500de2b3c51d8b1d03c21d344fc809114ee088c213917b031e1f343e787c120da1edc8ef83fb01960ad404d899918c6317459884511555026e58e874d14ee109c51d81e122f61f3483683fb056a1f048ef80cb0f9e1edc45481830682179c444815f031e16742898aab07ce4d240de40918e5601944fc806f159e28ec58e81e10e9a026c4cc822929322c2c04887130842064405e8b2f243e1ecc3da8805102a1f041d683fb23be318c2e582b50196114459840bd9616064458e84210e2628ec0f0907d166a0aec5988c630f7e1f0c40287b7075a310c12f85cb00e2172204dc72b00ca25344a4806f159e0d3c01b872b00ca2ccc0378acf14762c740f089f920fa2cd43a685f516160244210809b165e02f42e58aab001a01ec71140bd965e2ccc51d8b1d03c2091405e8b310bd203ac35b83f722f23e5417c40bd884202f440c884d05720fea05ec1910e261edc40480bc81372c745858421012217b429b89f9147607843a685e70576167c598809b0992172c964800d17f2224a04dc09b25fe1a2c7d68472817b0eb42918c42817705fc2d18245012e0cdc0e140b7843202ce0cc91a48117022c879409f8d5e02ea047c023108501f635485e30ebd01be163840500cb0ffc03285fc80cf087c43e8097070e4bb40a8406580420ffc033806511f623f451a93ff1426078c0378101043e33d45e88a2f0816511440e8ff327ce03e4084807d148901960338b2b00ce00841ff80651316087c67a8bd10816023c534874d113a20743e391df01964d042998149013d023e0f09445103a1f1c7f991df2646158a032c74d03c2179c058808f00ca260c534890b264d0196549899308460192047c43726f631c4363811d011e260c06482b7065e3592047ca9317be269203ec6c72716181c0a74067804201f40338a32810b1b8436a406791ea23e49ff8a1103c6019c10f8cf517a228b42059445103220744048ff3211e4f9c50d80f9012e0542033c8f511f24ffc508806712fa28b4040c42303c603fc040944480fb008403e8085016229c2042c07d0042023c4c58cf5043e1d341ff85f514ce227440c886910b602cc074853702fe168c0429055259214cc12a9213015502ce533821f0dd227cc0af90ad230629ec0e88532811f008404780b188724fe2047c02100ce01f44c08a670e9a179c485890680fb008403e808f17a2102c10f8cf51602064c059815f02fe02c407440b39602460c0e78aa70f124fca058c1dd13e6215c4308fb50f92080c8c280f902122c8c9c58b24811f019c0ee899516020cd40c987bf1f6a2a4203ec1f900420ffc2fa807d043e33d4047853702fe168c04290ad259214cc12a8729215e0afc055c2b706563aa477082791d55023e010807d17a2102c67a81f9011d0286374874d0bce27cc42b886110b620543e488ad07f64a8c0fa408f81d21ba410f874d0bce0ffc15b91371032205442d88a713e61d7c0af86a7215a460c299832b0dae1f844d08eec80fb0084033874d13362a4c4c8406787fe10dc5c88d6d25424dec638838106fa0d442e283a90ab203a43748e730d661b2c0798d2c8053479c19a402187fe17f401089b7014200840148a13131625fc1978a35056e0ffc21c807d11fa23ec1898ee5084228bc815823906be40241be80670d8e493c1678d130d661a5a014c021014228444c5802111ea23e40508a1108720c4c51983ff12fa00a4523870100fa0adc19782da80531ba4010897d11ea23e40508a1108720c4c51983ff005201f415b832f1dda18ec7744029804225f40508a11087228cc47c83ff0d5228fc0478029148628f403b807d056e0cbc0818caf272e3592050c021014226da051c427288902860108a33007b078c4ac917a80430ffc2fe803d0042281c050898b138502864fa874d03c22e941ff80a1056e109c1fd8819103a20247f980a3268627ba051c8d7174a423c9f389d501f2042450086c725f61b5436984d5017502864fa874d03c2235c2f38453062601f415b842707f616fc772881d13fe1f1c3598f8703e500ce2f48032813f0cac866403d8042027c01e86a90142262c53840a181ae077499987bf0f8a3ed43f3922122560c3418c403d813e00840f0874d007a02843df933281432054a24889d150e2c6410e9498807b00f404f40938476353201ec74d0d52035c26d8ba50bce0ffc08f87c911621d7c37387310e5e00f422d840b0b7d00f622980930f4e0c4c302803d058618cc31f8f1f1df20b24425409f8042027c595874d2892262c543409f813e2c8c2ce80a108b610dc21c8b0114e206441e9871326e617c400a8bd31c861f3c07487970f6e0aec0de849f1641) (ReplayFast.packedGroup 6 0x32402884530c69032621588d711b61d2c1a083512886207483687c71fe622dc08f91ad13fe15bc9d1809880a30e64028406587fe17f42f3874b043a36d49f480d90816019406d80e90dfe032206dcb010322059c06486e7071243dc82b8aa700e24e52064cb0122b61cfc5538b63019101463a589f507fe17f4a46881b0fce0adc8ad89d5065601444ff86a901ae0b72028c3ff0bfa456c4ea832b0e7e1d2c4fa948d102a229c15b81230bce008c395836109b602b40288eed1dc21d741f68ee910261b2c42a8eeb0d7a14ba06cc9f508b6102c9f489ef291a1c5483688b70ece51bc22540d582ce3a0c12b87c31662216c21d85b2819b1adc98d848d092100ae015890881930f3c9f840c387120e1c39f909b163e32ea060c6151ffa02f402e817b050902fe0018446817b4aec39f838b20a902ee0ce91710016073a051c19d070e0df482a83bc81370b9c505826e81331b4c36a86710a41023e3a682b7288a0ff420583410c6901fe1638e13241a0b52032c2c70e9a44dc00385bf103a456c84d87c70e4643cc48882471561018e5b1805b8e462322028c2b7058e1d340568ee70656191c4ea404b9466008c58e4049845a445c38e838b070232ec1de8b9b174100e619c8c808057114c010c22d070219aa009c43502021ac2004c40b0639001e37386ff173e03a2001c0090006008c519400380260024011844911ea23e444889b700062844010841114360f8419887ca80070024011801311ea23e444889b70892101416388f711e61d3438c802b1fd228b45238191079a165c0018a1b20260cc451e803900f625f41a7804b1486001c51f40038bbe1c648ad82110d12404c37386c3147a1b3c35386b70ebe000c51f402ba05607ec02d40218d120122009c00900461412004c01300120194010894112862242010c01300120ffc0328b890dce411c2fe8ba511220e1447a92a5122500260098009167225244a68890802b3af43ae8eba802700ac0098021174a00540478437070201fa00ac0130042018c7f480e900560054009802100c60ffc01580510bf901be0848a0080a3014401083ff0a661d340378589136226b4048c4230cd101be5d28fe907fe01bc048892908a62442048c8c7030a0cb4468405180422e947f480e907fe01bc29980911252102c2298051007a283c1e782b71c2d01465cf816700a102460c286e7173e00f446f406387fe01bc7f48719244a10e44c585d9286a1b1c05489290466519c64e8a4f042e12bc2bd82cf0d9643d200acaa713ea2c04519801514e1004e015800900262ce44a4894d13f2174ca2e805b0dce018c59a408f8e4a174c84d9048807f01ec01f405b80b608e2043c5370b420e5202dd00925820d7a009cb1d161627e40158aab079e016c38c8fe920262cd40438999002628ea043caab165e01ec58583cf03222cbc59a8a3b0096059c4428b3080df3c5c4a74015879e0052003c4ab110a001c083810502d2058445a405187d21b9c1a088ec805700ac028802100de10dc392873f0e8a0e0495c406f80de014203cc1e301450146028805b00f201268ad8f9f21ea1bdc37e8ba50752012203cc05b00a200ac44c902a80b7002459c405180121a2459c402b805600847f480e900de1cfc373838900a2016c48988f514aa235a02dc02100de016c39f406f8d120082031ca7714aa28ea024c049230100ae0048b3900561cfc3738fe9166a2c744fc8b9f147500ae0048b391fd22cd44fc894d12921a0c678840b005629dc9d88a3a8057002459c8b1d0d1a2cbc7f48b35161627e40158a3a80b71bdc37e83a90da9014638c87450af6489421c85d9286a09ac10b4037946627d452a8a70805710140f08167032200ac12b803700e201dc5988b331332044c129403783c21d340b385350b36064433290f30f7e205483383a1074a0fe2004c72b00ca023c0044031953e0be2004c72b00ca01bc5678a3b0bce2c744a68949012200c44cc8009033a01445558333006e29dc11291bf01fe51e41f987d101a6057c3d58b3103a6073c2bb85a700e21c3423e813c80a328ec58e81e10e9a25344a48245006e29dc21391bf28f21f3406580d320da2cc41fd86b705d10026395806500de2b3c004805b01790026395806516161c4c0378acf0062266451d8b1d03c21d342e58aab06660f441a6834500c62cd4374859500122cbc331807900a20742004c421010e2cc43a685e7128e12649bc8b33020602643f587ed0f8219bc454880923be150c3af81950011026635b8f3b064d021e29a81e10e9a179c63187bf0f861f24402885b11620eb42a1875f0ad61384034406387a21cac032803113320ccc58e842101221d3451d85a302fe018c597866300f2026414f8b310fca40fc450826280c71cac0328b1d08421c4c0188999147607843a685e705762cc463187bf100a0eb42b585670ac201a40438b3280b702440cc872b00ca01bc5678b1d161610840188999147607843a68947129625344a482450afa026c59a86e90b2a40040af816d02c645cc597806316621adc9268b3308fa040c02d91df0f7e1f1440a88490f560feca4a83050275016e2f68535084207843a685e70196033417c82b507f606cc40c881d102a132c42d805b114e150c132875f08d615ca04dc94903322c7451d85a302fe20b48b98071165e026459886b7207e)) (q (ReplayFast.packedGroup 6 0x1d3452683ff15ba0874004801310ce02dc58d8067168a2d5c44e8abd0dd2206443481d08013000c1ff80050ba2001c5ac8a4d165a07843a68add1412486458d91ef0aca0f4c0c8889d20e6206c40e881506821f9c3e388a700122d3406b86a900fa461404982de80130ffc00280032432282458d8565000e2d641e98b2d149a1d3456e889d10322024006885b030203a440f819123de16742e8821d057602b45a28ee11826303c18485711ace121c0898b52800f00140018a4d0bce2cb40f083ff15ba002c4d580091412241c00387bf0f86456c39f88150f6e2af43438b450b362b240478b1a801717dc001800507fe2b744b38969043a4864a3e85d11636282400580e90a6e1bfc2d0915b21364b2402d8abc801700140018b2d149a2c6c3a683ff15ba227440e87c71032216c2e885e703c2059c1e58c07230a07d423386e7169a032c7ef915b02920afc4648abc800b002c00180050016000c1ff877b0e9217f45958039150e008448a871a80431dec005803900061d241ff85fd0042087c22d800b0ef62cac2f383ff0bfa1d2c0018447291a20743e3821f165607841ff80ad007a057c1c381f50196054c9a080891576026c055403d843e2cac43e81cf1576022404d80a301550086595874b004100e6005877b16560ffc00187490e9600f401c403f863a057c0e780b91a2500e61ff85fd0ef62cac2f3874b007100f62fe821d0852523483688b724322c6438a876728de1aec2da8b50807300fc4d4402f8006087c87390028043281ca248a86801700bc025800b000600bc0108039005e002c0018405007a10fc1ec80231332008c21485a91c6e08441368aab0b96424a01ec199009100e60058003005e00f4010c443004200e42d48405009a0f643a5802314ee19a41c88317060a38dc75b821104d901365858023145900f62d4844f03b24242017c02f12862504005802b160228cc1ff8acb000600f44ca832f009a29c40368f82809b28cc1ff81f7018600ac10d8615033202f420e80b90d12343c553403d8b522f448488446805f0ffc2fe800b007600ac1ff803d009a28b40408a1104363ff41c5802e809b002c01d803d029603a42ef874b007f01aca46400984363ff40cc80c102be002410a403d829603a42ef853500561d2c2f7897d13220784a468429056e1c5440c881d20da06cc3e38ff3116e131ca37876713461aec8cd899d0b2600f44c0819327ce45643cb403d92fa086c7fe80c102be4e0c8c2899e807716a471b83ff018600ac001821f00ce2f440cd8271088e17f4227819928fa1c8c055892080734bf42098a76801700e4005800307b100e600583ff136e00ec01e8a2d007e0e245108a33056e28b401c8a1b0d12021201fc97d136e0ffc510915b0e7e00fc50d403d92fa28cc1ff8a21007a2a4c508403d936e25f480a8a3d00ee23e447a83ff1442069421a944f07020d448ad873f1436029c338867b0672330c30d8cb90eba1d9465f8695198100ee00589b7007628444db8a3307fe00f4510403b91f223d451983ff144208749f48a2d056e00bc37b86fd071200e450d8689279e1b84306809914ad00e61e7832b1cee3b84906870a805f288451982b7145a456c39f909b00c6286a005c023001627e40178b0b000600e453b81dd083e439402a87cf166a202437f915b10ea173201cc00b00462c742fb8023001627e40178b0b03221d2c00181e1084a00e48ad85cd079e199459a85370b422c2c2128715087e172c96488751d6e201c404906d11724b3401a4039880a07842f3874b00061b9c37f838907c6059c603885710c2216c40a87c9115a00d40fa839b0ebd00be011800b13f2000ca2e901507c62cbc017822913320ee403b8b31080a2c7435b8b9f0dce456c0538c96805f008c4fc8023202a2cbc2028b1d03c20352005c3ff0bfa00bc005803900762c040fb804d0dce1bfc24080e8809b26548ad873f154e00fe34383cf067201d40538cb480770ffc2fe802f001600e400385e70e965234214881d0b7e1f1c48390f3048e267a01cc5e713ea25b44f781e1084a48c4483400b805e0ffc2fe800328ba03a400587510072059c9d88a71063a260201cc9f512da2a4c4e1400b805e517407490150e3a0ffc2fe81a5086a513c005834107020df48ad873f014e00ec0b3803f16422a9c4ca8415007100fe0b385350bce1d2c2f781e1173e43cc1f486ef0f7e1f0c3b2881500d2216c1fe83cb056a13f43658df7191613742aa8530807740540d28435289e0e048ad80a70e7e1c741df83ff0bfa25b44ea80d10aa60ce4636804d01ed00be1ff85fd00ca00ec01f802f0dce1bfc003803701d100be8ad873f0a661a1c0178a7116022c840c78f83079e4372017c73f0d0e456c29983ff0e96000c01780e90a6e16847f182550b0a02fc3a892c91d1e0f3ca248a66805f07841688a7b14ce01ec017403f8e9627d44e189ef0856261a01dc06528ba03a401d803f0dce001c01b403f80765174074901500ca0ffc2fe800322b6426c0288453289e0d0403f8a71164200fc553407f82ce1d441f4405188b6102c9d88a7114a2244419582b716d601fa01dc71d00ca0ffc2fe874b13ea270c06480510dce0e2401d8453289e0edc95c81a720ba03dc3a2403b93ea179c03c82b7103a205403f87c7114e00ec8ef405187fe17f44fa80651386) (q (ReplayFast.packedGroup 6 0xf480a80a7017e01d41998c8e817f2604a23898e807b02ec01e871a813325b4a1089c3202a154c04c40938076006c00a845d000625f43a489b7144e01d41ed901528b100ee9a1801a805300ec0c4401b802a006c01489d51546286c020cabd154e41bc0248a9a8053006c28685328037005400d8a2d13de26445f48ae11602078404d401b8052006c00a804117d201741e7805f00ea324405386871c0a04b439f405f817e265202ec9f503c203ea020c029003600544db8a3312fa29341e78be9144e19dc06d80e9142214dc2d085f72592425a014c01b002a115421c802913de26445338075013100a600a801b08aa10e438c8be908ba404c012869b014e465c55b8763023a00a4062832501ad006e00a801b0e9202ec38d8be9007b0784061401b8a1a00545f4845b0816028c050801b01fa03740f0810901ea033a00dc093150d005601e8909002a00f422e80030a663ff4823815f14362a8c5538abd1536179c40b4019932a03fc5384015807a242422e8003007a16a40648101098600544c88ae1066638dc1b5845b06c609b4223872903321854343873900b9005601e845d0006032426181010b5238dc22d88e504da111c394826103323ff430a868700824fbc142805d00be006400d851f01ae0ccc00a40d7820a2652064c0c908ba000c01e85a92172411c38c8bcb004a4fac06b8109020e26448cb833301fe4b72084c10914cd041e8678105a7ba263a080c5a900f21cfc3a0926522e10326064803d0b521174001897d144e130c71b845b04da111c8fb81991ffa1854199804127de1824394805f06d5032601e85a91796117400184c3019228b49ee8a26807b040401e845b086e013a080c03d033a040422d8435086e1d244d48b2b150e179c19980ff07e6057c0e781d30b4e3514a1292e2820300f422d84370e3610dc3bd800100060ccc57f83dd1c5100f601e8533124624849ff804e807b040401e893f127a299c58c93ff010900f6082803d16561d340f08001000612c457e403d820a04041e8845b23ee041c08484390e360ccc130803d03ce168c38392171c9104260f0874d000212c40018a5e820f485421c8a70820b04043a480b1142104060fc85330202024e58c80931351040e8df8a2a820307e45f480a101fa0ccc71440fd87ba4baa07dc74d13de12c44f340f5831e31747c881fc819f27bc0c9908f01fe033a050c0a1135103c607889f481e707848f7808506860644059907481e3270c4f7921d140d03be5388b2b0ff227d2076cb190b5a2a1a062c0c522e9036e3a780da81cb01ec071c5250b3610a435e9063176615bc3d981ba81c3037459540df8842109c53340dd9602273c53840db8e2a0d2206cc08b16b1035e4ca90cf160102be878835b216d007e13a80ae8023007c0088233046e4b0c07786b705ed03564d98a2b200a288a068c97712d625d433b8972819325dc8678a2a815b02b42148a308187508404d80c1a4ba2bf205fc96d1356263c8378990817302e4199899512da26ac837898e817b09d44be8a2d015602be1998261015d02ee596877b165502e613a8261016602ba05bc94112860c4a059c42f0ac902be75b8691156e294c7728f35063635d2056c421085e28da055ca2d084228ca051ca11145a28cc513921d149502864ca898f130248744c8409b8bce0e8a04cc33301fe323c6a2941d25c5024e07f90cf0666294c6a2408f810a2c62044c77b149502163bd8b1a80b71c7402d408188a6000203fcc7d1f7e01fc0ea403181d61adc2d9917909224d047e8803080ff005c125407d86661002010c0250bea1c6434d85a917122f9c9dd9013232e1b0c36580210b5230ac10f819b005e01e479e8031083501e696a812d039d017602085f7123e1c2402e820e80ef108422f407382be420c074403d97d200f2036c6891f3e019a035c1e10e9a12c2034c6ed01d1019e2d480ae807b00f42fe4065886a16c201ec03d0001018e0d284350bee168438e905d00b7021c1df40558d120114028d3cf05de4362023c0510b16067c0234051822640642af404d8e2a10bca40404b956e2d8c367404980060002022c679104d00fe0018ca2801b0f4c006403d800612b201dc00322d100e6150878680671c5c2bf402f8006101a015c003080500a60018fdc8047000c0ff40218a7a07ba009c0410395002e21b80448013000c7134007885200d2002c21f1212111c5e84003800e001400180231499001e001800516760ffc56e8007151200244d58a931659002600180051676002410f800b16b2001c5448a4d0bce2cb40f0874d07fe2b743a8802f00f22d5c40a86e90142229c03e875f02be2d3435390ad10fa02b436b850f134239ca005c009000a000c0038a89167629341ff8add165a00ac58d8029007626aa004c0050006001c5448b3b149a2cb43a683ff15ba51245044007800a000c59d800716b20024005821b01662d5c3748199043629341ff8add13560344596896712d21744391832f0026159401f40138332086c1ff8435093602ec95c80b90702346a005c00500062cec001800507fe2b7452685e7165a00244d58a09120e1f143f387ab0f7e20540038b590b0e03a406881e10e9a259c4b485d1065e2274a2283fd05ba2c6c20583410d5206941dd8b4d0e4e0aec0198b4500e6093c5a94009800a000c0038b59165a) (ReplayFast.packedGroup 6 0xfe059803f06861eb47a083c71411016621c89028083005400380450d124f3c11d915b27d61b9c7cf846f007a007c001845d08b60bbc20584390d9e1aec02f804115c224d45738aff13ce009e3a68b9f0e2a03a43b380331176186c42786c115ee009c8088aee8083179c0208b01163627bc3a68043973e422407487bf0b4222cc9d28744808300fc3f187ad141100fe59689f50e961c540b283c70ece478c1bd403d803e000c0038015208e0004022868900da4f3c4a18969127e24d41778039a2221eb200fc003000e00543448045279e007c110845b006e1c64223401f8d12006c9dd918b00021c3c17786cf0d76007c01e803915ce297c57f874d072100f600d8a6716022c6c0ee874d08661d9a01cc03914e21eb4544403983ba446c80787d5165a22fc3a58766806f1cfc3a286e70b2216840748037173e4ef44f3401f932226044ca900f131d006635d851f0d9d001e02480030bce005400c801f018202ec0f08039034a10d422d84850436508484481650f7e1f0c40a88b30ffe21a43db803d12ca2d646b6874d03c2001c21483e906820eec38787210ece1d1c35d83050d9e2fd41b3403d82ca179c375859d07be0cec874837b0ade01c411d8ff50e6d00e6060871b0bce508c01c942104424f2c205845a80730004a1180bb03c203042f380390816114c057830101d100e6a1180bb03c203042f3875107e651e4057815f01a603a424485e9018d007e0c480198006005400c80c10176023c00f900f2846086ca10816520de036200fc0bb0e9a023c06085e708b6102c82d8819103a41b43ff885b0f8e22dc00f80392112508201cc74d03323ea401c896112ca2d645a1804d16a2045401d80e90b4645bc0e9808d012a421a01dc5e702de1bc46cd40398dd60f2437680731f09007e8078023007100660018015004a11bc00c801f044210e491287750dc61c7c11583a8803f116c20584390142007c01c8ae113ce297c57e82870b3a03fca3c8e29026221fa01cc5e701e24f2c07681650116299a00fc0ef15cd006605894070142006400f803b007a403c4998038807b24f401c403b922600e60408312803f020405b4019804a02c400d85e7004600645708afd15ce0fcc0af9055039e465c04e8af728ca2bba00cc1dd0162006c2f380af01d2168c00c874d237e03fc1f987cd02be41b482a81d328860fec8cb8c4106ca047446792dc8033077400d8b011282006400f911b1a921f3408e87c1249a124a00fc01f1601008e5438a7114be299c37583c90e261bb40f0874d20b60d0c83980e9103206342d187ff0f3e074a00fc3c916550046570842d14bd000e00a80110006091400f868908ba2e3c15580610a060164004885080230054011801f0d12456c00881a5086a40541268063289e00b67df91b3001e4592008c015003e456c37386891f3e011400888f9149a289c5198a2d00ce0d0c2128715136e407c1e388070ffa0ddc11d93ce8047005400f8689142225f451380bf20ba405488b85a1147a26dc02180e8803f1d24008c0150bea00a401c800317d2316c12280110fba08843628ba512fa4c4c51e8a2d142228cc5259465003e290c3e6924d0d8e19bc51f802d197a03a40bf85a3007e005c00781972096008c04f8440807300a401c843912061b8c5168a330156292c2db8a26807300940148015174a028c9dd86890e32456c02282211f3e4f3c8cb826727d6117417082ed023a03a406880d5064a00e401d80ff1a8a350c17f8d408077283c50687e31359007e1008102802b01d40208029003e005401d85f7007a10d40d2804f18b6016c5538a9b01d21bc45cf403b80820054110803b003e0104014804e80eb007c50d40539fc203a2020c01f002a286c029803d154601045518439154e316c2108371073e2a6a029c01f0a6500f610d89d4803f01fc00a801f044200f403b8435202a316c053806301d2061c03e805303c207944f38aef00ea059c5cf88770eba2bcc35b8c8880a727d40298ae680fb26544c781e103c901de024801500fe007c01e80ad0002114c02f807703c203ec04d80b915c101de05c8b00807b005400f822100ee10d403f802918b600f203bc04900fe007c00a82210bee0004229803d004a1b8c56187730af2020c03e81e101f6026c03b8ae080fb27d458083cf00f9020e4ca81051321007e00a801f010600ee024800108a600ea041c01500fe026405d800108a6086c38d85e70e9a000c06080bb03c21d441998f1d07ba2a1c1f98083237d007e03f8099002a086c2f384470036316c06185a9098638dc136801f1322299c5708b0106660fcc3248f1c803f006c00f80d681871c6c00f808e817b1cfc3ab812d0e51026600a821b00fe00a404c80ad817a000204cc099003602b4000800308a6009456187750d8e03fc08e8d611aea09fc6bf40ad8092028204cc10914e101fe03f8099002a25f4000800308a6289c056803b202a08844db80a700c601d41ed80e9030e05ac64140ad817e086c51389b707b625f451980ad06663c7205fca27146628448078a2c817b000c229859880ef0f3c03b40998e9201fe00a80290002114c05e403b8b520674335822d202a01fa00dc0df14e2037c2168b00802b005400d803b08b62fa420584351536024e4ea8a1b288e294201dc01b002a00ec049845d0006116c20584350132)))) (q (q (ReplayFast.packedGroup 6 0x1d340f083df032211d2007c00b000a235c4db88db138627d43a6800f14125084344915b008a004c2d0803320ba1d1c01c89ee80271b9c4fa874d136e179c5018013237227f401d801590b622b43af86a721b1004e4fa83af13dd003e4db89f5138600a4012801b13de03c48c0905b0d8e20740378ff3003d002e0028003043e21f404b800902be45c498d918b1516002c3bd8b4b16862a1c525845b001e2d542d193b9088d003e0ee85e518ce21843e4849d03e9002e0018005043e025c8b8918b001229345ac8b2d1512078490e8b1b2772168c074849d0ed100260028003043e025c8b8918b28164c6c43e85f5174a33d4012845d0ee211bc05a83d727de4dc438385510a9a05dc0cd935f02b2306a003d44720de299a002c003001600140048029202a1c740218751000e297c4998a27126a279c57f8aef15ce077491082d10e9600dc3e68af90cf619c43e0906d0b4200cc8ef80350e8e186c06582b505f23f4469c85b30b86171457986a5009e1b0457b4007801200a40218751000a024c005800900521d4438e9015000a010401085e7000200f40f0800f08a6001c01b80e900663f840d080f7002e069c7df944e801f0014005800900521d4401080270bce00f43a681e10e3a010480a845b001e05941ed944714f601ec00985f3002a29f400e83b3010e061c074805708d2377200ec3db0006002c00480010e3a40540028ba7017a016439d801d02a60bb43dd401d87b6059493288ab250e3e2c322401394f6000c53f80e3002629f2007c00300160024014802108b600143a880270bce00f43a681e100021c740209015138600c42f98015003a003c1d883b3010e280c0c380570aae05bc5e18dcf1bea075c14c873b1be5003e0058015000617cc00288db11ae0024000871d017a19ec338800f031605440a9811105e6039c79e86d30efe0d5489e400f801602f40049015000a3bcc00785a10e76280c0c385570ad9003e00580bd24ca00245d3871d202a001482c88ab250e02940078fbf06c60a2c13f8e5d06ca368a00ec5f311b6235c38e801d0766021c501818700ae155c0b78ddc803b17cc38e8ba7017a016439d801d031605440a982f301ce1b4c44f8fe4803b2e9c455801d014a0634007878a806327f44e180031402013c00989fe804f179c5048165004d00860058009202a00a400289b7146628445268a3d07b6063c2cd807b143900765d381e324ca22ac94380a5001e23a47df80f903460d8c10182ff2679005600180eb02a61adc106891c802703ac0a9849102b64b12004c0050006002451389e715362b840098aff0e9621d4217880b10123fcc45c9221009a297c57b821d008d004e0048ae1153600144f383cf0b1a002c34d8ab7015a3832004c005000600244ea8a1b15463384528898b157a41bc5534009800a000c0058009043a262c023845d009602f434380cd0026179c00a8b0113de2c4458d8b0f162607843a6848f02ca039200ac00b017a1a1c13083c500ba05946dc83a7206e4a1c9ee8323194d004e5198a2d149a290c51e8a3f0e9a41c2004c00500121d4401f8a33145a005450880db14990026002800b0d361c6400d8ab7008200fc00e801527d60162002c00b0006087c4848f3900622f440808005126624d454d8ae115ce2bcc01087290e9a111c57f8687008e2bbc8388af6800b002c001821f12123ce40188bd123ee102c2d48009033638dc08080051316011c4338ffd0c2a125c009870f00a6017c55e8ab1155a2ad4554907080bf1ca413083c50e723afa029cb0116222c6c58790c1162500160058003043e242479c85a9001200142998ba500420e149ee8940803b286c5138a3327ba28b200ac3db078a26c2005c01d0016017c001801500a6008e060942328424754a23401d8006002c02f821f08b6102c54585e7002a4fb40ce80bb2846030401881e10e9a008c4b2896116862d2c5ac804f16a2007444a870701d22b3429a86f1007605bc234885710c23dec66c87c909be07d2027c52520c61af42b7921a803b0074086841a8047000c10f800b08b60054018804f01822a2c3bd86eb07ba2d345a28061076a008c38380e908f63d9a011c19d0006087c29b85a302fa2b4490384a8802b002c02f80bb0182013c035808e8017017c001898b001614cc00a802301c20784031801514be2b8485a871315f9018e00d803e8047000c4c5805f001614cc00a821f151630ac02580610036009401181dd0eb2018c57e8b2b09622c62031c75d0e5e1bac2c68ec91d963fec35a868e8097012c179814880c301648d1807916c21ca202fca4b00be00a491a405f8146016e001898b0e9101667668f2304ee0a041418e95199a49947b54053843a0192021d2190005010637386f100a500fe2f3803d03c204249e580fa807b27d49e58a70805b289c51989b70cee28b2013ca0911122a2200fc1dd268d005607e8afd078a2c62004c35927d632ca003cd21110e02bc4de4003800e007c00a80270006002438e81a5086a0eec8dc868900c600b48ad4003804e000c003801f0e3a00541108be90d1200da013c007003e1c748c58014803f01240018007002a007c01e868908de456c0228f9f279e1b9c9f5823b0082016400082ef08a6017c36786bb007e2b8449a8ae715fe279c0598026807f179c01f8b01163627bc3a687830085) (ReplayFast.packedGroup 3 0xc10e8047131600140058ad7008626dc4f78a091402003c4fa400b8006001c4c5800b00264fb4a104013800e000c10e80471316016c05d877b011e2d44007c6bd0f59002e0018007043a011c054898b149a2cb4504896716b24fb41b680690109001e002800b001e004c00b915b0dce00743a5800720ba168407485df002a30ea003c7f7003e179c003803c803f284451988391459007600280170d12004c0058a4d004e1fdc00dc71d006d005e009800f0016005c0118088802f293454487f916b1004e007800b000a2e94014801b00261a248ad8f9f04ce03a401685e1288e06d401e40138146511c0778a8714ce)) (q (ReplayFast.packedGroup 2 0x260038ae114be24d45138933000a0024573801108de279c3a6916d06264ec404887cf15f22024006826722b500364f38afd050e003400082ff1c39002e8938002800f00140018007043a002c344804508ba010c028400b800e000c10e93e9001606ac00380031316016c0098b2d16b227ac079400b800e) (q (ReplayFast.packedGroup 1 0x116c000843500aa0302004c007144e0014004802901821a24005801a8013001c52f8935144e24cc0028ae100122bfc3a580c10d12002c01b80190721) (ReplayFast.packedGroup 0 0x1005600bc02480050006001c004821d1316)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35167 : (runProg 6 (evenMask 217) (s35167,get4 s35167 0) p35167).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2073 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2193 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2220 := (m.upC 42 0 [46, 58] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3159 := (m.upC 61 0 [60, 63, 57] (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 30] [40] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 15] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6117 := (m.poolC false [6, 20] [40] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 23] [40] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 29] [40] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6245 := (m.poolC false [15, 23] [40] 0 0 (by decide))
  have Z6247 := (m.poolC false [15, 23] [46] 0 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6259 := (m.poolC false [15, 29] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6361 := (m.poolC false [18, 27] [40] 0 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6365 := (m.poolC false [18, 29] [40] 0 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6367 := (m.poolC false [18, 29] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6409 := (m.poolC false [20, 27] [40] 0 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6411 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 30] [40] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  intro h16 h23 h30 h48 h62 h64 h78 h87 h88 h92 h93 h104 h112 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s35167 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3569,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z749 u16 16),(R (R Z5037 u48 48) u112 112),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R Z1567 u93 93) u126 126),(R Z6367 u30 30),(R (R Z1567 u93 93) u126 126),(R (R Z1567 u93 93) u126 126)⟩,⟨(R u49 Z2505 49),(R (R Z7297 u16 16) u92 92),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z164,Z3795,Z164,Z164⟩,⟨Z995,Z5295,Z995,Z995⟩,⟨Z1781,(R Z6752 u88 88),Z1781,Z1781⟩,⟨Z2668,(R Z7432 u88 88),Z2668,Z2668⟩⟩,⟨⟨Z309,Z4192,Z309,Z309⟩,⟨(R u23 Z1150 23),(R (R (R Z5658 u48 48) u93 93) u112 112),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨(R Z1992 u104 104),(R Z6928 u16 16),(R Z1992 u104 104),(R Z1992 u104 104)⟩,⟨Z2992,(R (R Z7599 u30 30) u104 104),Z2992,Z2992⟩⟩,⟨⟨Z505,(R (R Z4779 u48 48) u112 112),Z505,Z505⟩,⟨Z1340,(R Z6040 u16 16),Z1340,Z1340⟩,⟨(R u107 Z2234 107),(R Z7134 u92 92),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3613,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z825 u78 78) u112 112),(R (R (R Z5097 u48 48) u78 78) u112 112),(R (R Z825 u78 78) u112 112),(R (R Z825 u78 78) u112 112)⟩,⟨(R u23 Z1583 23),Z6430,(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨(R u49 Z2524 49),(R Z7328 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z189,Z3862,Z189,Z189⟩,⟨Z1018,Z5353,Z1018,Z1018⟩,⟨Z1849,(R Z6784 u30 30),Z1849,Z1849⟩,⟨(R u113 Z2725 113),(R Z7458 u30 30),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z352 u87 87),(R (R Z4294 u48 48) u112 112),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u23 Z1168 23),(R (R (R Z5720 u48 48) u93 93) u112 112),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨(R Z2047 u104 104),(R Z6974 u88 88),(R Z2047 u104 104),(R Z2047 u104 104)⟩,⟨(R u107 Z3041 107),(R (R Z7648 u88 88) u92 92),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u107 Z554 107),Z4880,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1364,Z6117,Z1364,Z1364⟩,⟨(R u107 Z2271 107),(R (R Z7179 u16 16) u30 30),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3665,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z906,(R Z5169 u78 78),Z906,Z906⟩,⟨(R Z1621 u93 93),(R Z6484 u88 88),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u113 Z2556 113),(R (R Z7354 u16 16) u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3984,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1091 u87 87),Z5435,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1887,(R Z6826 u88 88),Z1887,Z1887⟩,⟨(R u120 Z2816 120),(R Z7513 u30 30),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨Z380,(R (R (R Z4534 u48 48) u93 93) u112 112),Z380,Z380⟩,⟨Z1254,(R (R Z5802 u48 48) u112 112),Z1254,Z1254⟩,⟨Z2175,(R Z7054 u16 16),Z2175,Z2175⟩,⟨(R (R Z3101 u92 92) u128 128),(R Z7689 u92 92),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨Z592,Z4931,Z592,Z592⟩,⟨Z1412,(R Z6200 u30 30),Z1412,Z1412⟩,⟨(R u109 Z2314 109),(R Z7218 u30 30),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3715,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u23 Z941 23),Z5244,(R u23 Z941 23),(R u23 Z941 23)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6632 u104 104),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2628,(R Z7402 u30 30),Z2628,Z2628⟩⟩,⟨⟨Z276,(R Z4124 u78 78),Z276,Z276⟩,⟨Z1126,(R (R Z5593 u48 48) u112 112),Z1126,Z1126⟩,⟨Z1949,(R Z6872 u104 104),Z1949,Z1949⟩,⟨(R u113 Z2934 113),(R (R Z7568 u88 88) u92 92),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z463,(R (R Z4698 u48 48) u112 112),Z463,Z463⟩,⟨Z1307,Z5960,Z1307,Z1307⟩,⟨(R u43 Z2214 43),Z7087,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3211,(R (R Z7739 u30 30) u92 92),Z3211,Z3211⟩⟩,⟨⟨(R u45 Z628 45),Z4981,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1430,Z6298,Z1430,Z1430⟩,⟨(R u45 Z2336 45),(R Z7257 u30 30),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3575,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z758,(R (R Z5050 u48 48) u112 112),Z758,Z758⟩,⟨(R (R Z1571 u78 78) u126 126),(R Z6402 u88 88),(R (R Z1571 u78 78) u126 126),(R (R Z1571 u78 78) u126 126)⟩,⟨(R u113 Z2509 113),(R Z7307 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z172,Z3811,Z172,Z172⟩,⟨Z999,(R (R Z5306 u48 48) u112 112),Z999,Z999⟩,⟨(R u43 Z1792 43),Z6760,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u120 Z2672 120),Z7440,(R u120 Z2672 120),(R u120 Z2672 120)⟩⟩,⟨⟨(R u23 Z320 23),Z4214,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u23 Z1154 23),Z5666,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z1996,(R Z6937 u30 30),Z1996,Z1996⟩,⟨Z2996,(R Z7603 u30 30),Z2996,Z2996⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4794 u48 48) u112 112),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1351,Z6052,Z1351,Z1351⟩,⟨(R u107 Z2238 107),(R Z7140 u30 30),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3322⟩⟩,⟨⟨⟨Z35,Z3618,Z35,Z35⟩,⟨(R (R Z829 u78 78) u112 112),(R Z5124 u78 78),(R (R Z829 u78 78) u112 112),(R (R Z829 u78 78) u112 112)⟩,⟨(R u23 Z1587 23),Z6442,(R u23 Z1587 23),(R u23 Z1587 23)⟩,⟨(R u49 Z2528 49),(R (R (R Z7333 u16 16) u88 88) u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z193,Z3874,Z193,Z193⟩,⟨(R (R Z1036 u88 88) u92 92),(R Z5372 u93 93),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1858,(R Z6797 u30 30),Z1858,Z1858⟩,⟨(R u62 Z2754 62),Z7484,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z357,(R Z4328 u93 93),Z357,Z357⟩,⟨(R u23 Z1174 23),(R Z5740 u93 93),(R u23 Z1174 23),(R u23 Z1174 23)⟩,⟨Z2056,(R Z6996 u92 92),Z2056,Z2056⟩,⟨Z3047,(R (R (R Z7654 u30 30) u88 88) u104 104),Z3047,Z3047⟩⟩,⟨⟨Z559,(R (R Z4895 u48 48) u112 112),Z559,Z559⟩,⟨Z1382,(R Z6122 u88 88),Z1382,Z1382⟩,⟨(R u107 Z2278 107),Z7191,(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3393⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3680,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z922,(R Z5180 u78 78),Z922,Z922⟩,⟨Z1625,(R (R Z6534 u30 30) u92 92),Z1625,Z1625⟩,⟨(R u49 Z2576 49),(R (R Z7360 u16 16) u92 92),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z244,Z4056,Z244,Z244⟩,⟨Z1096,Z5451,Z1096,Z1096⟩,⟨(R u45 Z1892 45),(R (R Z6842 u92 92) u104 104),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2839 u87 87),(R Z7526 u92 92),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4570 u48 48) u112 112),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1275,(R (R Z5823 u48 48) u112 112),Z1275,Z1275⟩,⟨Z2193,(R (R Z7058 u16 16) u92 92),Z2193,Z2193⟩,⟨Z3105,(R Z7700 u30 30),Z3105,Z3105⟩⟩,⟨⟨Z604,Z4940,Z604,Z604⟩,⟨Z1417,(R Z6242 u16 16),Z1417,Z1417⟩,⟨(R u109 Z2319 109),(R (R Z7228 u88 88) u92 92),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3722,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z971,Z5255,Z971,Z971⟩,⟨Z1742,Z6714,Z1742,Z1742⟩,⟨(R Z2651 u56 56),Z7412,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z286,(R Z4139 u78 78),Z286,Z286⟩,⟨Z1130,Z5611,Z1130,Z1130⟩,⟨Z1962,(R Z6895 u104 104),Z1962,Z1962⟩,⟨(R u62 Z2958 62),(R Z7574 u88 88),(R u62 Z2958 62),(R u62 Z2958 62)⟩⟩,⟨⟨Z474,(R (R Z4708 u48 48) u112 112),Z474,Z474⟩,⟨Z1315,Z5980,Z1315,Z1315⟩,⟨(R u43 Z2220 43),(R Z7098 u30 30),(R u43 Z2220 43),(R u43 Z2220 43)⟩,⟨Z3248,(R Z7759 u92 92),Z3248,Z3248⟩⟩,⟨⟨(R u109 Z659 109),Z4988,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1434,(R Z6316 u30 30),Z1434,Z1434⟩,⟨(R u109 Z2360 109),(R Z7262 u30 30),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3585,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z773,(R (R (R Z5068 u48 48) u78 78) u112 112),Z773,Z773⟩,⟨Z1575,(R Z6410 u92 92),Z1575,Z1575⟩,⟨(R u113 Z2513 113),(R Z7317 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z178,Z3830,Z178,Z178⟩,⟨Z1003,Z5342,Z1003,Z1003⟩,⟨(R u107 Z1819 107),(R (R Z6769 u16 16) u92 92),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2681,(R Z7448 u92 92),Z2681,Z2681⟩⟩,⟨⟨Z333,Z4232,Z333,Z333⟩,⟨(R u23 Z1158 23),(R (R Z5682 u48 48) u112 112),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z2018,(R Z6950 u30 30),Z2018,Z2018⟩,⟨(R u43 Z3005 43),(R (R Z7633 u88 88) u92 92),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4844 u48 48) u112 112),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R Z1355 u92 92),Z6072,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2242,Z7147,Z2242,Z2242⟩,Z3327⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3633,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z5137 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1591,(R (R Z6458 u30 30) u88 88),Z1591,Z1591⟩,⟨(R u49 Z2532 49),(R (R Z7338 u16 16) u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3879,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1040 u88 88) u92 92),(R (R Z5392 u48 48) u112 112),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1866,(R Z6809 u30 30),Z1866,Z1866⟩,⟨Z2770,(R Z7501 u88 88),Z2770,Z2770⟩⟩,⟨⟨Z365,Z4446,Z365,Z365⟩,⟨(R u23 Z1206 23),(R (R Z5763 u48 48) u112 112),(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨(R (R Z2075 u48 48) u56 56),(R (R Z7003 u30 30) u104 104),(R (R Z2075 u48 48) u56 56),(R (R Z2075 u48 48) u56 56)⟩,⟨(R u64 Z3065 64),(R (R Z7658 u30 30) u88 88),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨Z579,(R Z4909 u78 78),Z579,Z579⟩,⟨Z1397,(R Z6134 u30 30),Z1397,Z1397⟩,⟨(R u45 Z2305 45),Z7198,(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3420⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3688,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z927,(R (R Z5203 u48 48) u112 112),Z927,Z927⟩,⟨(R (R Z1646 u16 16) u30 30),(R Z6572 u30 30),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u113 Z2603 113),(R (R Z7365 u16 16) u30 30),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z261,Z4074,Z261,Z261⟩,⟨Z1102,(R (R Z5476 u48 48) u112 112),Z1102,Z1102⟩,⟨(R u109 Z1924 109),(R (R Z6850 u30 30) u104 104),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u120 (R (R Z2889 u88 88) u104 104) 120),(R Z7532 u30 30),(R u120 (R (R Z2889 u88 88) u104 104) 120),(R u120 (R (R Z2889 u88 88) u104 104) 120)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R Z4602 u48 48) u112 112),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1284,(R (R Z5844 u48 48) u112 112),Z1284,Z1284⟩,⟨Z2200,(R Z7065 u16 16),Z2200,Z2200⟩,⟨(R u45 Z3124 45),Z7709,(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩,⟨⟨Z613,Z4944,Z613,Z613⟩,⟨Z1422,(R (R Z6248 u16 16) u88 88),Z1422,Z1422⟩,⟨(R u109 Z2323 109),(R Z7234 u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3464⟩⟩,⟨⟨⟨Z141,Z3739,Z141,Z141⟩,⟨Z986,(R (R (R Z5263 u48 48) u93 93) u112 112),Z986,Z986⟩,⟨Z1756,(R Z6725 u104 104),Z1756,Z1756⟩,⟨(R u120 Z2659 120),Z7419,(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨Z296,(R Z4168 u78 78),Z296,Z296⟩,⟨Z1140,Z5626,Z1140,Z1140⟩,⟨Z1975,(R Z6919 u16 16),Z1975,Z1975⟩,⟨(R u62 Z2965 62),Z7580,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z483,(R Z4752 u78 78),Z483,Z483⟩,⟨Z1322,Z5997,Z1322,Z1322⟩,⟨(R u43 Z2225 43),(R (R Z7108 u88 88) u92 92),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z3258 u128 128),(R Z7777 u30 30),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4999,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1439,Z6340,Z1439,Z1439⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7270,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3593,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z808,(R Z5081 u78 78),Z808,Z808⟩,⟨Z1579,Z6418,Z1579,Z1579⟩,⟨(R u113 Z2519 113),(R (R Z7323 u16 16) u30 30),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z185,Z3849,Z185,Z185⟩,⟨Z1007,Z5346,Z1007,Z1007⟩,⟨Z1837,(R Z6777 u16 16),Z1837,Z1837⟩,⟨(R u113 Z2714 113),(R Z7454 u30 30),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z348,Z4262,Z348,Z348⟩,⟨(R u23 Z1162 23),(R (R Z5699 u48 48) u112 112),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z2041,Z6967,Z2041,Z2041⟩,⟨(R u107 Z3031 107),(R Z7641 u88 88),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4863 u48 48) u112 112),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1360,Z6092,Z1360,Z1360⟩,⟨(R u43 Z2250 43),Z7165,(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3641,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z5151 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1608,(R Z6468 u88 88),Z1608,Z1608⟩,⟨(R u113 Z2552 113),(R (R Z7343 u16 16) u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3883,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u23 Z1056 23),(R (R Z5403 u48 48) u112 112),(R u23 Z1056 23),(R u23 Z1056 23)⟩,⟨Z1883,(R Z6821 u88 88),Z1883,Z1883⟩,⟨(R Z2785 u126 126),(R Z7507 u88 88),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R Z375 u16 16),(R Z4472 u93 93),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1213,(R (R Z5780 u48 48) u112 112),Z1213,Z1213⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7029,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z3080,(R (R Z7667 u88 88) u104 104),Z3080,Z3080⟩⟩,⟨⟨(R Z588 u16 16),Z4924,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1408 u92 92),Z6152,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2310 45),(R Z7205 u92 92),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3436⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3708,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z932,Z5235,Z932,Z932⟩,⟨(R (R Z1675 u88 88) u128 128),(R Z6594 u30 30),(R (R Z1675 u88 88) u128 128),(R (R Z1675 u88 88) u128 128)⟩,⟨(R u113 Z2614 113),(R Z7374 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z268,(R (R Z4103 u48 48) u112 112),Z268,Z268⟩,⟨Z1111,(R (R Z5494 u48 48) u112 112),Z1111,Z1111⟩,⟨Z1939,(R Z6863 u104 104),Z1939,Z1939⟩,⟨(R u49 Z2902 49),(R Z7536 u30 30),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4656 u48 48) u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1302 u93 93),(R (R Z5867 u48 48) u112 112),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨Z2204,Z7082,Z2204,Z2204⟩,⟨(R u64 (R u62 Z3159 62) 64),(R (R (R Z7735 u30 30) u92 92) u104 104),(R u64 (R u62 Z3159 62) 64),(R u64 (R u62 Z3159 62) 64)⟩⟩,⟨⟨(R Z617 u92 92),Z4953,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1426,(R (R Z6259 u16 16) u30 30),Z1426,Z1426⟩,⟨(R u109 Z2327 109),Z7246,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3489⟩⟩,⟨⟨⟨Z160,Z3769,Z160,Z160⟩,⟨Z991,Z5276,Z991,Z991⟩,⟨Z1777,(R Z6739 u30 30),Z1777,Z1777⟩,⟨Z2663,(R (R Z7425 u30 30) u88 88),Z2663,Z2663⟩⟩,⟨⟨Z300,(R (R (R Z4172 u48 48) u78 78) u112 112),Z300,Z300⟩,⟨(R Z1144 u88 88),(R (R Z5638 u48 48) u112 112),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1988,(R (R Z6923 u16 16) u30 30),Z1988,Z1988⟩,⟨Z2982,(R Z7592 u92 92),Z2982,Z2982⟩⟩,⟨⟨Z495,(R Z4760 u78 78),Z495,Z495⟩,⟨(R Z1330 u30 30),Z6020,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u107 Z2229 107),Z7120,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3263,(R Z7792 u30 30),Z3263,Z3263⟩⟩,⟨⟨Z724,(R (R Z5016 u48 48) u112 112),Z724,Z724⟩,⟨(R Z1489 u30 30),(R Z6361 u92 92),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u49 Z2490 49),Z7285,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3570,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z750,(R (R Z5042 u48 48) u112 112),Z750,Z750⟩,⟨(R (R (R Z1568 u78 78) u93 93) u126 126),(R Z6368 u30 30),(R (R (R Z1568 u78 78) u93 93) u126 126),(R (R (R Z1568 u78 78) u93 93) u126 126)⟩,⟨(R u113 Z2506 113),(R (R Z7298 u16 16) u30 30),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z165,Z3797,Z165,Z165⟩,⟨Z996,(R (R Z5298 u48 48) u112 112),Z996,Z996⟩,⟨Z1782,(R Z6754 u92 92),Z1782,Z1782⟩,⟨Z2669,(R Z7434 u92 92),Z2669,Z2669⟩⟩,⟨⟨(R u23 Z310 23),Z4202,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u23 Z1151 23),(R Z5660 u93 93),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨(R Z1993 u104 104),(R Z6930 u16 16),(R Z1993 u104 104),(R Z1993 u104 104)⟩,⟨(R Z2993 u126 126),(R Z7600 u30 30),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R Z506 u78 78),Z4781,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1342,Z6044,Z1342,Z1342⟩,⟨(R u107 Z2235 107),(R Z7137 u30 30),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3614,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z826 u78 78) u112 112),(R (R Z5116 u78 78) u93 93),(R (R Z826 u78 78) u112 112),(R (R Z826 u78 78) u112 112)⟩,⟨Z1584,Z6434,Z1584,Z1584⟩,⟨(R u49 Z2525 49),(R Z7329 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z190,Z3866,Z190,Z190⟩,⟨Z1019,(R (R Z5358 u48 48) u112 112),Z1019,Z1019⟩,⟨Z1850,Z6788,Z1850,Z1850⟩,⟨(R u113 Z2726 113),(R Z7459 u30 30),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z353,(R (R Z4296 u48 48) u112 112),Z353,Z353⟩,⟨(R u23 Z1169 23),(R (R (R Z5727 u48 48) u93 93) u112 112),(R u23 Z1169 23),(R u23 Z1169 23)⟩,⟨Z2048,(R Z6978 u88 88),Z2048,Z2048⟩,⟨(R u107 Z3042 107),(R (R Z7650 u88 88) u92 92),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4884 u48 48) u112 112),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1365,Z6118,Z1365,Z1365⟩,⟨(R u107 Z2272 107),Z7188,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3671,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z907,(R (R (R Z5173 u48 48) u78 78) u112 112),Z907,Z907⟩,⟨(R (R Z1622 u87 87) u93 93),(R Z6488 u88 88),(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨(R u113 Z2557 113),(R (R (R Z7356 u16 16) u92 92) u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4030 u48 48) u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1093 u93 93),Z5437,(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨(R Z1888 u104 104),(R Z6827 u88 88),(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨(R u120 Z2818 120),Z7514,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z381,(R (R (R Z4536 u48 48) u93 93) u112 112),Z381,Z381⟩,⟨Z1255,(R (R Z5808 u48 48) u112 112),Z1255,Z1255⟩,⟨Z2176,(R Z7055 u16 16),Z2176,Z2176⟩,⟨(R Z3102 u92 92),(R Z7694 u92 92),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z593,(R (R Z4932 u48 48) u112 112),Z593,Z593⟩,⟨Z1414,Z6206,Z1414,Z1414⟩,⟨(R u109 Z2315 109),Z7219,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3716,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u23 Z953 23),(R Z5247 u93 93),(R u23 Z953 23),(R u23 Z953 23)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6656 u104 104),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2648,Z7403,Z2648,Z2648⟩⟩,⟨⟨Z277,(R Z4126 u78 78),Z277,Z277⟩,⟨Z1127,Z5595,Z1127,Z1127⟩,⟨Z1955,(R Z6885 u16 16),Z1955,Z1955⟩,⟨(R u113 Z2937 113),(R (R Z7569 u30 30) u88 88),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z466,(R (R Z4699 u48 48) u112 112),Z466,Z466⟩,⟨Z1309,Z5972,Z1309,Z1309⟩,⟨(R u43 Z2216 43),Z7092,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u64 Z3216 64),(R Z7745 u92 92),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R u45 Z634 45),Z4982,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1431,Z6300,Z1431,Z1431⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z7258 u30 30),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3578,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z764,(R Z5057 u78 78),Z764,Z764⟩,⟨Z1572,(R Z6404 u88 88),Z1572,Z1572⟩,⟨(R u113 Z2510 113),(R (R Z7308 u16 16) u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z173,Z3813,Z173,Z173⟩,⟨Z1000,Z5321,Z1000,Z1000⟩,⟨(R u43 Z1793 43),Z6761,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u120 Z2673 120),Z7442,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z328,Z4216,Z328,Z328⟩,⟨(R u23 Z1155 23),(R (R Z5667 u48 48) u112 112),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2006,Z6938,Z2006,Z2006⟩,⟨(R Z2997 u126 126),Z7608,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R Z511 u78 78),(R (R Z4808 u48 48) u112 112),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1352,(R Z6056 u88 88),Z1352,Z1352⟩,⟨(R u107 Z2239 107),(R Z7141 u30 30),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3324⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3619,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z5127 u78 78) u93 93),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1588,(R Z6452 u88 88),Z1588,Z1588⟩,⟨(R u49 Z2529 49),(R (R (R Z7334 u16 16) u30 30) u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z194,Z3875,Z194,Z194⟩,⟨(R (R Z1037 u88 88) u92 92),(R (R Z5377 u48 48) u112 112),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1859,(R Z6800 u104 104),Z1859,Z1859⟩,⟨(R Z2757 u56 56),(R Z7489 u88 88),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z359,(R (R Z4350 u48 48) u112 112),Z359,Z359⟩,⟨(R u23 Z1202 23),(R (R (R Z5744 u48 48) u93 93) u112 112),(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨Z2062,(R Z6997 u92 92),Z2062,Z2062⟩,⟨Z3052,(R (R Z7655 u30 30) u88 88),Z3052,Z3052⟩⟩,⟨⟨Z565,(R (R Z4897 u48 48) u112 112),Z565,Z565⟩,⟨Z1383,(R Z6124 u88 88),Z1383,Z1383⟩,⟨(R Z2294 u112 112),(R Z7192 u92 92),(R Z2294 u112 112),(R Z2294 u112 112)⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3682,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z923,(R (R (R Z5184 u48 48) u78 78) u112 112),Z923,Z923⟩,⟨Z1630,(R (R Z6536 u30 30) u92 92),Z1630,Z1630⟩,⟨(R u49 Z2579 49),(R (R Z7362 u16 16) u30 30),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z247,Z4058,Z247,Z247⟩,⟨Z1098,(R (R (R Z5459 u48 48) u93 93) u112 112),Z1098,Z1098⟩,⟨(R u45 Z1904 45),(R Z6843 u92 92),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u120 Z2867 120),(R Z7527 u92 92),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R Z401 u104 104),(R (R Z4571 u48 48) u112 112),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1276,(R (R Z5829 u48 48) u112 112),Z1276,Z1276⟩,⟨Z2195,(R (R Z7059 u16 16) u30 30),Z2195,Z2195⟩,⟨(R u62 (R u45 Z3108 45) 62),(R Z7702 u30 30),(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩,⟨⟨Z606,(R Z4941 u93 93),Z606,Z606⟩,⟨Z1418,(R Z6244 u16 16),Z1418,Z1418⟩,⟨(R u109 Z2320 109),(R (R Z7229 u30 30) u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3724,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z983 u87 87),Z5257,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1745,(R Z6715 u16 16),Z1745,Z1745⟩,⟨Z2652,(R Z7413 u92 92),Z2652,Z2652⟩⟩,⟨⟨Z289,(R Z4142 u78 78),Z289,Z289⟩,⟨Z1131,(R (R Z5612 u48 48) u112 112),Z1131,Z1131⟩,⟨Z1964,(R Z6901 u16 16),Z1964,Z1964⟩,⟨(R u62 Z2959 62),(R Z7575 u88 88),(R u62 Z2959 62),(R u62 Z2959 62)⟩⟩,⟨⟨Z475,(R Z4733 u78 78),Z475,Z475⟩,⟨Z1316,(R Z5984 u88 88),Z1316,Z1316⟩,⟨(R u43 Z2221 43),Z7099,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z3250,(R Z7761 u92 92),Z3250,Z3250⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z4990,(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1435,Z6320,Z1435,Z1435⟩,⟨(R (R (R Z2381 u78 78) u112 112) u126 126),(R Z7263 u30 30),(R (R (R Z2381 u78 78) u112 112) u126 126),(R (R (R Z2381 u78 78) u112 112) u126 126)⟩,Z3538⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3586,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z774,(R Z5070 u78 78),Z774,Z774⟩,⟨Z1576,(R Z6411 u92 92),Z1576,Z1576⟩,⟨(R u113 Z2515 113),(R (R Z7320 u16 16) u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z179,Z3842,Z179,Z179⟩,⟨Z1004,Z5343,Z1004,Z1004⟩,⟨(R u107 Z1827 107),(R (R Z6770 u16 16) u30 30),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2688 49),(R Z7449 u92 92),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z335,(R (R Z4234 u48 48) u112 112),Z335,Z335⟩,⟨(R u23 Z1159 23),(R (R Z5688 u48 48) u112 112),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2021,(R Z6959 u88 88),Z2021,Z2021⟩,⟨(R u43 Z3009 43),(R (R Z7634 u30 30) u88 88),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u43 Z531 43),Z4846,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1356 u92 92),Z6076,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u43 Z2244 43),Z7149,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3635,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R (R (R Z5143 u48 48) u78 78) u93 93) u112 112),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u23 Z1592 23),(R (R Z6460 u30 30) u88 88),(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u113 Z2549 113),(R (R Z7339 u16 16) u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3880,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1041 u88 88) u92 92),Z5394,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1873,(R Z6812 u104 104),Z1873,Z1873⟩,⟨(R u120 Z2772 120),(R (R Z7502 u88 88) u92 92),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z366,(R (R Z4450 u48 48) u112 112),Z366,Z366⟩,⟨(R u23 Z1207 23),(R (R Z5769 u48 48) u112 112),(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨Z2102,(R Z7004 u30 30),Z2102,Z2102⟩,⟨Z3067,(R Z7663 u88 88),Z3067,Z3067⟩⟩,⟨⟨Z581,(R (R Z4910 u78 78) u93 93),Z581,Z581⟩,⟨Z1403,(R Z6136 u30 30),Z1403,Z1403⟩,⟨(R u45 Z2306 45),Z7200,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3432⟩⟩,⟨⟨⟨Z88,Z3690,Z88,Z88⟩,⟨Z928,Z5207,Z928,Z928⟩,⟨Z1654,(R Z6574 u30 30),Z1654,Z1654⟩,⟨(R u113 Z2604 113),(R (R Z7366 u16 16) u30 30),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z262,Z4076,Z262,Z262⟩,⟨Z1105,(R (R Z5483 u48 48) u112 112),Z1105,Z1105⟩,⟨(R u109 Z1925 109),(R Z6851 u30 30),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R (R u120 (R (R Z2890 u88 88) u104 104) 120) u128 128),(R (R Z7533 u30 30) u104 104),(R (R u120 (R (R Z2890 u88 88) u104 104) 120) u128 128),(R (R u120 (R (R Z2890 u88 88) u104 104) 120) u128 128)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R (R Z4604 u48 48) u112 112),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1290,(R (R Z5846 u48 48) u112 112),Z1290,Z1290⟩,⟨Z2201,(R Z7066 u16 16),Z2201,Z2201⟩,⟨(R u109 Z3143 109),Z7710,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R Z614 u92 92),Z4946,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1423,(R (R Z6253 u16 16) u92 92),Z1423,Z1423⟩,⟨(R u109 Z2324 109),(R Z7238 u92 92),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3465⟩⟩,⟨⟨⟨Z148,Z3741,Z148,Z148⟩,⟨(R Z988 u87 87),(R Z5265 u93 93),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1768,(R Z6732 u16 16),Z1768,Z1768⟩,⟨(R u120 Z2660 120),Z7421,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R Z297 u78 78),(R (R (R Z4169 u48 48) u78 78) u112 112),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1141,(R (R Z5627 u48 48) u112 112),Z1141,Z1141⟩,⟨Z1979,(R (R Z6920 u16 16) u88 88),Z1979,Z1979⟩,⟨Z2970,Z7584,Z2970,Z2970⟩⟩,⟨⟨Z484,(R Z4755 u78 78),Z484,Z484⟩,⟨Z1323,Z6000,Z1323,Z1323⟩,⟨(R u107 Z2226 107),(R (R Z7109 u30 30) u88 88),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z3260 u128 128),(R Z7778 u30 30),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z5001,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1477,Z6350,Z1477,Z1477⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7273,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3594,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z809,(R (R (R Z5083 u48 48) u78 78) u112 112),Z809,Z809⟩,⟨(R u23 Z1580 23),Z6420,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u113 Z2521 113),(R Z7325 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z186,Z3854,Z186,Z186⟩,⟨Z1008,(R (R Z5347 u48 48) u112 112),Z1008,Z1008⟩,⟨Z1840,Z6779,Z1840,Z1840⟩,⟨(R u113 Z2718 113),(R (R Z7455 u30 30) u104 104),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z349 u87 87),Z4263,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u23 Z1164 23),(R (R Z5701 u48 48) u112 112),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R Z2043 u104 104),Z6969,(R Z2043 u104 104),(R Z2043 u104 104)⟩,⟨(R u107 Z3033 107),(R (R (R Z7643 u30 30) u88 88) u92 92),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u107 Z547 107),Z4868,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1361,(R Z6108 u16 16),Z1361,Z1361⟩,⟨(R u43 Z2251 43),(R Z7175 u16 16),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3652,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z883,(R (R (R Z5152 u48 48) u78 78) u112 112),Z883,Z883⟩,⟨Z1617,(R (R Z6472 u88 88) u104 104),Z1617,Z1617⟩,⟨(R u113 Z2553 113),(R (R Z7344 u16 16) u30 30),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3884,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u23 Z1057 23),(R (R Z5409 u48 48) u112 112),(R u23 Z1057 23),(R u23 Z1057 23)⟩,⟨(R Z1884 u104 104),(R (R Z6823 u88 88) u104 104),(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨Z2787,(R Z7508 u88 88),Z2787,Z2787⟩⟩,⟨⟨(R Z377 u16 16),Z4474,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1215,(R (R Z5782 u48 48) u112 112),Z1215,Z1215⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7037 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z3092,(R Z7680 u88 88),Z3092,Z3092⟩⟩,⟨⟨Z589,Z4925,Z589,Z589⟩,⟨(R Z1409 u92 92),Z6160,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2311 45),(R Z7206 u30 30),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3437⟩⟩,⟨⟨⟨Z113,Z3710,Z113,Z113⟩,⟨Z933,(R Z5236 u93 93),Z933,Z933⟩,⟨(R (R (R Z1676 u88 88) u92 92) u128 128),(R Z6608 u104 104),(R (R (R Z1676 u88 88) u92 92) u128 128),(R (R (R Z1676 u88 88) u92 92) u128 128)⟩,⟨(R u113 Z2616 113),(R Z7399 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z269,(R (R Z4104 u48 48) u112 112),Z269,Z269⟩,⟨Z1114,(R (R Z5500 u48 48) u112 112),Z1114,Z1114⟩,⟨Z1943,(R Z6869 u104 104),Z1943,Z1943⟩,⟨(R u113 Z2921 113),(R Z7537 u30 30),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4674 u48 48) u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1304,Z5903,Z1304,Z1304⟩,⟨Z2205,(R Z7083 u88 88),Z2205,Z2205⟩,⟨(R u64 (R u62 Z3160 62) 64),(R (R Z7736 u30 30) u92 92),(R u64 (R u62 Z3160 62) 64),(R u64 (R u62 Z3160 62) 64)⟩⟩,⟨⟨Z618,Z4954,Z618,Z618⟩,⟨Z1427,(R (R Z6260 u16 16) u30 30),Z1427,Z1427⟩,⟨(R u109 Z2328 109),(R (R Z7248 u30 30) u92 92),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3491⟩⟩,⟨⟨⟨Z161,Z3773,Z161,Z161⟩,⟨Z992,(R (R Z5280 u48 48) u112 112),Z992,Z992⟩,⟨Z1778,Z6740,Z1778,Z1778⟩,⟨(R u120 Z2665 120),(R Z7426 u88 88),(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨(R u23 Z306 23),(R Z4178 u78 78),(R u23 Z306 23),(R u23 Z306 23)⟩,⟨(R Z1145 u88 88),Z5640,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1989,(R Z6925 u16 16),Z1989,Z1989⟩,⟨Z2986,(R Z7593 u92 92),Z2986,Z2986⟩⟩,⟨⟨Z499,(R Z4761 u78 78),Z499,Z499⟩,⟨(R Z1333 u30 30),Z6032,(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R u107 Z2230 107),Z7125,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u64 (R u62 Z3265 62) 64),(R Z7821 u104 104),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R Z746 u16 16),Z5018,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1490 u30 30),(R Z6364 u92 92),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u49 Z2495 49),(R Z7293 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3572,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z753,Z5044,Z753,Z753⟩,⟨(R (R (R Z1569 u78 78) u93 93) u126 126),Z6372,(R (R (R Z1569 u78 78) u93 93) u126 126),(R (R (R Z1569 u78 78) u93 93) u126 126)⟩,⟨(R u113 Z2507 113),(R Z7302 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z166,Z3799,Z166,Z166⟩,⟨Z997,Z5300,Z997,Z997⟩,⟨Z1784,(R Z6755 u30 30),Z1784,Z1784⟩,⟨Z2670,(R Z7435 u30 30),Z2670,Z2670⟩⟩,⟨⟨(R u23 Z316 23),Z4204,(R u23 Z316 23),(R u23 Z316 23)⟩,⟨(R u23 Z1152 23),(R Z5662 u93 93),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z1994,Z6933,Z1994,Z1994⟩,⟨(R Z2994 u126 126),(R Z7601 u30 30),(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨(R Z507 u78 78),Z4786,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1343,Z6048,Z1343,Z1343⟩,⟨(R u107 Z2236 107),(R Z7138 u30 30),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3615,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z827 u78 78) u112 112),(R Z5120 u78 78),(R (R Z827 u78 78) u112 112),(R (R Z827 u78 78) u112 112)⟩,⟨Z1585,Z6438,Z1585,Z1585⟩,⟨(R u49 Z2526 49),(R Z7330 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z191,Z3868,Z191,Z191⟩,⟨Z1025,(R Z5363 u93 93),Z1025,Z1025⟩,⟨Z1853,(R Z6794 u88 88),Z1853,Z1853⟩,⟨Z2731,Z7464,Z2731,Z2731⟩⟩,⟨⟨Z354,Z4318,Z354,Z354⟩,⟨(R u23 Z1172 23),(R (R (R Z5733 u48 48) u93 93) u112 112),(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨Z2050,(R Z6980 u88 88),Z2050,Z2050⟩,⟨(R u107 Z3044 107),(R (R Z7652 u30 30) u88 88),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u107 Z557 107),Z4886,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1367,Z6120,Z1367,Z1367⟩,⟨(R u107 Z2276 107),Z7189,(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3672,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z920,(R Z5175 u78 78),Z920,Z920⟩,⟨(R Z1623 u87 87),Z6501,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u113 Z2558 113),(R (R Z7357 u16 16) u92 92),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4032 u48 48) u112 112),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1094 u87 87) u93 93),(R (R Z5438 u48 48) u112 112),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨(R Z1889 u104 104),(R Z6833 u104 104),(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨(R u120 Z2819 120),(R (R Z7522 u30 30) u92 92),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨Z384,Z4560,Z384,Z384⟩,⟨Z1266,(R (R Z5810 u48 48) u112 112),Z1266,Z1266⟩,⟨Z2177,(R (R Z7056 u16 16) u88 88),Z2177,Z2177⟩,⟨(R (R Z3103 u92 92) u128 128),(R Z7695 u92 92),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨Z596,Z4934,Z596,Z596⟩,⟨Z1415,(R Z6236 u16 16),Z1415,Z1415⟩,⟨(R u109 Z2316 109),Z7223,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3718,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z960,Z5252,Z960,Z960⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6664 u104 104),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R Z2649 u56 56),Z7406,(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨Z283,(R Z4128 u78 78),Z283,Z283⟩,⟨Z1128,Z5597,Z1128,Z1128⟩,⟨Z1956,(R Z6891 u92 92),Z1956,Z1956⟩,⟨Z2942,(R Z7570 u88 88),Z2942,Z2942⟩⟩,⟨⟨Z471,(R (R Z4700 u48 48) u112 112),Z471,Z471⟩,⟨Z1310,Z5976,Z1310,Z1310⟩,⟨(R u43 Z2217 43),(R Z7095 u88 88),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u64 Z3220 64),(R Z7746 u92 92),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u45 Z637 45),Z4985,(R u45 Z637 45),(R u45 Z637 45)⟩,⟨Z1432,(R Z6304 u88 88),Z1432,Z1432⟩,⟨(R u45 Z2338 45),(R (R Z7259 u30 30) u104 104),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3581,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z767,(R Z5060 u78 78),Z767,Z767⟩,⟨Z1573,Z6406,Z1573,Z1573⟩,⟨(R u113 Z2511 113),(R (R Z7310 u16 16) u92 92),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z175,Z3816,Z175,Z175⟩,⟨Z1001,(R (R Z5322 u48 48) u112 112),Z1001,Z1001⟩,⟨(R u107 Z1815 107),(R Z6766 u16 16),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2674,(R (R Z7444 u30 30) u92 92),Z2674,Z2674⟩⟩,⟨⟨Z330,Z4220,Z330,Z330⟩,⟨(R u23 Z1156 23),Z5669,(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z2008,Z6942,Z2008,Z2008⟩,⟨(R Z2998 u126 126),Z7609,(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩,⟨⟨Z512,Z4830,Z512,Z512⟩,⟨Z1353,(R Z6068 u30 30),Z1353,Z1353⟩,⟨(R u107 Z2240 107),(R Z7142 u30 30),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3620,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z5133 u48 48) u78 78) u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u23 Z1589 23),(R (R Z6454 u88 88) u92 92),(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u49 Z2530 49),(R (R Z7336 u16 16) u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3876,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1038 u88 88),(R (R Z5385 u48 48) u112 112),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1862,Z6801,Z1862,Z1862⟩,⟨(R u120 Z2763 120),Z7490,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z360,(R (R Z4352 u48 48) u112 112),Z360,Z360⟩,⟨(R u23 Z1203 23),(R (R (R Z5746 u48 48) u93 93) u112 112),(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨(R Z2072 u56 56),(R Z6999 u92 92),(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨Z3061,(R (R Z7656 u30 30) u88 88),Z3061,Z3061⟩⟩,⟨⟨Z568,(R Z4904 u78 78),Z568,Z568⟩,⟨Z1385,(R Z6132 u92 92),Z1385,Z1385⟩,⟨(R u45 Z2300 45),(R Z7193 u30 30),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3683,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z924,(R (R (R Z5186 u48 48) u78 78) u112 112),Z924,Z924⟩,⟨(R u64 Z1634 64),(R Z6540 u92 92),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u49 Z2590 49),(R (R Z7363 u16 16) u30 30),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z249,Z4062,Z249,Z249⟩,⟨Z1099,(R Z5461 u93 93),Z1099,Z1099⟩,⟨Z1913,(R Z6846 u92 92),Z1913,Z1913⟩,⟨(R (R u120 (R Z2887 u104 104) 120) u128 128),(R Z7529 u92 92),(R (R u120 (R Z2887 u104 104) 120) u128 128),(R (R u120 (R Z2887 u104 104) 120) u128 128)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4572 u48 48) u112 112),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1278,(R (R Z5831 u48 48) u112 112),Z1278,Z1278⟩,⟨Z2197,(R Z7060 u16 16),Z2197,Z2197⟩,⟨(R u62 (R u45 Z3115 45) 62),(R Z7703 u30 30),(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩,⟨⟨Z609,Z4942,Z609,Z609⟩,⟨Z1419,(R (R Z6245 u16 16) u88 88),Z1419,Z1419⟩,⟨(R u109 Z2321 109),(R Z7230 u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3733,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z984 u87 87),(R Z5258 u93 93),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1754,(R Z6719 u88 88),Z1754,Z1754⟩,⟨(R Z2653 u56 56),(R Z7414 u30 30),(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4144 u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1138,Z5614,Z1138,Z1138⟩,⟨Z1965,(R Z6908 u30 30),Z1965,Z1965⟩,⟨Z2962,(R Z7576 u88 88),Z2962,Z2962⟩⟩,⟨⟨Z477,(R (R Z4746 u48 48) u112 112),Z477,Z477⟩,⟨Z1317,(R Z5992 u92 92),Z1317,Z1317⟩,⟨(R u43 Z2223 43),Z7102,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3252,(R Z7774 u30 30),Z3252,Z3252⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4996,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1436,(R Z6328 u104 104),Z1436,Z1436⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7265,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3539⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3589,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z775,(R Z5075 u78 78),Z775,Z775⟩,⟨(R u23 Z1577 23),(R Z6414 u30 30),(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u113 Z2516 113),(R Z7321 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z181,Z3843,Z181,Z181⟩,⟨Z1005,Z5344,Z1005,Z1005⟩,⟨(R u107 Z1828 107),(R (R Z6773 u16 16) u104 104),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2708 113),(R Z7451 u92 92),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z341,(R (R Z4236 u48 48) u112 112),Z341,Z341⟩,⟨(R u23 Z1160 23),(R (R Z5693 u48 48) u112 112),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2022,(R Z6962 u30 30),Z2022,Z2022⟩,⟨(R u43 Z3018 43),(R Z7635 u88 88),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u43 Z532 43),(R (R (R Z4854 u48 48) u93 93) u112 112),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R Z1357 u92 92),(R Z6080 u104 104),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u43 Z2245 43),Z7150,(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3637,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z5145 u78 78) u93 93),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1604,(R Z6464 u88 88),Z1604,Z1604⟩,⟨(R u113 Z2550 113),(R (R Z7340 u16 16) u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3881,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1042,(R (R Z5398 u48 48) u112 112),Z1042,Z1042⟩,⟨Z1877,(R (R Z6819 u88 88) u92 92),Z1877,Z1877⟩,⟨(R u120 Z2773 120),(R (R Z7503 u30 30) u88 88),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z369,(R (R Z4452 u48 48) u112 112),Z369,Z369⟩,⟨(R u23 Z1209 23),(R (R Z5774 u48 48) u112 112),(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7005 u30 30),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u64 Z3070 64),(R Z7664 u88 88),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4911 u78 78),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1404,Z6140,Z1404,Z1404⟩,⟨(R u45 Z2307 45),(R Z7203 u88 88),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3433⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3694,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z930,(R (R Z5217 u48 48) u112 112),Z930,Z930⟩,⟨(R (R Z1672 u88 88) u92 92),(R Z6584 u30 30),(R (R Z1672 u88 88) u92 92),(R (R Z1672 u88 88) u92 92)⟩,⟨(R u113 Z2605 113),(R (R Z7367 u16 16) u30 30),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z263,Z4088,Z263,Z263⟩,⟨Z1107,Z5485,Z1107,Z1107⟩,⟨(R u109 Z1930 109),(R Z6852 u30 30),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R (R u120 (R (R Z2891 u88 88) u104 104) 120) u128 128),(R Z7534 u30 30),(R (R u120 (R (R Z2891 u88 88) u104 104) 120) u128 128),(R (R u120 (R (R Z2891 u88 88) u104 104) 120) u128 128)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4630 u48 48) u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1296,(R (R Z5854 u48 48) u112 112),Z1296,Z1296⟩,⟨Z2202,(R Z7070 u88 88),Z2202,Z2202⟩,⟨(R u109 Z3145 109),(R (R Z7733 u30 30) u92 92),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R Z615 u92 92),(R (R Z4947 u48 48) u112 112),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1424,(R (R Z6257 u16 16) u30 30),Z1424,Z1424⟩,⟨(R u109 Z2325 109),(R Z7239 u30 30),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3467⟩⟩,⟨⟨⟨Z158,Z3756,Z158,Z158⟩,⟨Z989,(R Z5267 u93 93),Z989,Z989⟩,⟨Z1771,Z6735,Z1771,Z1771⟩,⟨(R u120 Z2661 120),(R Z7423 u88 88),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R Z298 u78 78),(R (R (R Z4170 u48 48) u78 78) u112 112),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1142 u88 88),Z5629,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1986,(R Z6921 u16 16),Z1986,Z1986⟩,⟨Z2975,(R (R Z7588 u30 30) u92 92),Z2975,Z2975⟩⟩,⟨⟨Z488,(R Z4756 u78 78),Z488,Z488⟩,⟨Z1327,(R Z6006 u104 104),Z1327,Z1327⟩,⟨(R u107 Z2227 107),(R Z7110 u88 88),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z3261 u128 128),(R (R Z7782 u30 30) u104 104),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R Z696 u30 30),(R (R (R Z5007 u48 48) u93 93) u112 112),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R Z1487 u30 30),Z6352,(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7276,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3595,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z811,(R Z5089 u78 78),Z811,Z811⟩,⟨(R u23 Z1581 23),Z6422,(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨Z2522,(R (R Z7326 u16 16) u104 104),Z2522,Z2522⟩⟩,⟨⟨Z187,Z3860,Z187,Z187⟩,⟨Z1009,Z5349,Z1009,Z1009⟩,⟨Z1841,(R Z6781 u88 88),Z1841,Z1841⟩,⟨(R u113 Z2719 113),(R Z7456 u30 30),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z350 u87 87),Z4266,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u23 Z1166 23),(R (R (R Z5712 u48 48) u93 93) u112 112),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨(R Z2044 u104 104),(R (R Z6972 u88 88) u92 92),(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨(R u107 Z3035 107),(R (R Z7644 u88 88) u92 92),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4871 u48 48) u112 112),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1362,Z6112,Z1362,Z1362⟩,⟨(R u43 Z2252 43),(R (R Z7176 u16 16) u88 88),(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3653,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z904,(R (R (R Z5160 u48 48) u78 78) u112 112),Z904,Z904⟩,⟨(R (R Z1619 u87 87) u93 93),(R Z6476 u88 88),(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨(R u113 Z2554 113),(R Z7350 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3885,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1089 u87 87) u93 93),(R (R Z5411 u48 48) u112 112),(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨(R Z1885 u104 104),(R Z6824 u88 88),(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨(R u23 Z2807 23),(R Z7510 u88 88),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z4494 u48 48) u112 112),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1218,(R (R Z5791 u48 48) u112 112),Z1218,Z1218⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7041 u88 88),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z3099 u128 128),(R Z7683 u88 88),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R Z590 u16 16),Z4928,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1410 u92 92),Z6182,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2312 45),(R Z7215 u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3712,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z934,Z5241,Z934,Z934⟩,⟨(R (R (R Z1677 u88 88) u92 92) u128 128),Z6616,(R (R (R Z1677 u88 88) u92 92) u128 128),(R (R (R Z1677 u88 88) u92 92) u128 128)⟩,⟨(R u113 Z2617 113),Z7400,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z270,Z4112,Z270,Z270⟩,⟨(R Z1119 u30 30),(R (R Z5502 u48 48) u112 112),(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨Z1944,(R Z6870 u104 104),Z1944,Z1944⟩,⟨(R u113 Z2924 113),Z7543,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z455,(R (R Z4676 u48 48) u112 112),Z455,Z455⟩,⟨(R Z1305 u93 93),Z5956,(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨Z2206,(R Z7085 u92 92),Z2206,Z2206⟩,⟨(R u64 (R u62 Z3169 62) 64),(R (R Z7737 u30 30) u92 92),(R u64 (R u62 Z3169 62) 64),(R u64 (R u62 Z3169 62) 64)⟩⟩,⟨⟨(R u45 Z622 45),(R (R Z4961 u48 48) u112 112),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1428,(R Z6264 u16 16),Z1428,Z1428⟩,⟨(R u45 Z2334 45),(R Z7250 u92 92),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3493⟩⟩,⟨⟨⟨Z162,Z3793,Z162,Z162⟩,⟨Z993,(R (R Z5287 u48 48) u112 112),Z993,Z993⟩,⟨Z1779,(R Z6742 u104 104),Z1779,Z1779⟩,⟨(R u120 Z2666 120),(R Z7429 u88 88),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z307,(R Z4180 u78 78),Z307,Z307⟩,⟨(R Z1147 u88 88),(R (R Z5644 u48 48) u112 112),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z1990 u104 104),(R (R Z6926 u16 16) u104 104),(R Z1990 u104 104),(R Z1990 u104 104)⟩,⟨Z2987,(R Z7597 u30 30),Z2987,Z2987⟩⟩,⟨⟨Z500,(R (R (R Z4763 u48 48) u78 78) u112 112),Z500,Z500⟩,⟨Z1338,(R Z6037 u16 16),Z1338,Z1338⟩,⟨(R u107 Z2232 107),(R (R Z7128 u30 30) u92 92),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u64 (R u62 Z3268 62) 64)⟩,⟨⟨(R Z747 u16 16),(R (R Z5024 u48 48) u112 112),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1491 u30 30),(R Z6365 u30 30),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u49 Z2496 49),(R Z7294 u16 16),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3574,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z756,(R (R Z5048 u48 48) u112 112),Z756,Z756⟩,⟨(R (R (R Z1570 u78 78) u93 93) u126 126),Z6388,(R (R (R Z1570 u78 78) u93 93) u126 126),(R (R (R Z1570 u78 78) u93 93) u126 126)⟩,⟨(R u113 Z2508 113),(R Z7303 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z167,Z3800,Z167,Z167⟩,⟨Z998,(R (R Z5304 u48 48) u112 112),Z998,Z998⟩,⟨(R u43 Z1789 43),(R Z6758 u104 104),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u120 Z2671 120),Z7436,(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨(R u23 Z319 23),Z4206,(R u23 Z319 23),(R u23 Z319 23)⟩,⟨(R u23 Z1153 23),Z5663,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨(R Z1995 u104 104),(R Z6934 u88 88),(R Z1995 u104 104),(R Z1995 u104 104)⟩,⟨(R Z2995 u126 126),(R Z7602 u30 30),(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩,⟨⟨(R Z508 u78 78),Z4790,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1350,Z6050,Z1350,Z1350⟩,⟨(R u107 Z2237 107),(R (R Z7139 u30 30) u104 104),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3616,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z828 u112 112),(R (R (R Z5122 u48 48) u78 78) u112 112),(R Z828 u112 112),(R Z828 u112 112)⟩,⟨(R u23 Z1586 23),Z6440,(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R u49 Z2527 49),(R (R Z7332 u16 16) u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z192,Z3873,Z192,Z192⟩,⟨Z1031,(R (R (R Z5368 u48 48) u93 93) u112 112),Z1031,Z1031⟩,⟨Z1856,(R Z6796 u92 92),Z1856,Z1856⟩,⟨Z2734,Z7481,Z2734,Z2734⟩⟩,⟨⟨Z356,(R Z4326 u93 93),Z356,Z356⟩,⟨(R u23 Z1173 23),(R (R (R Z5738 u48 48) u93 93) u112 112),(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨Z2053,(R (R Z6992 u30 30) u92 92),Z2053,Z2053⟩,⟨(R u107 Z3045 107),(R (R Z7653 u30 30) u88 88),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4889 u48 48) u112 112),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1381,(R Z6121 u88 88),Z1381,Z1381⟩,⟨(R u107 Z2277 107),(R Z7190 u88 88),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3392⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3675,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z921,(R (R (R Z5178 u48 48) u78 78) u112 112),Z921,Z921⟩,⟨(R (R Z1624 u87 87) u93 93),Z6504,(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨Z2575,(R (R Z7359 u16 16) u92 92),Z2575,Z2575⟩⟩,⟨⟨(R u65 Z239 65),Z4054,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1095,(R (R Z5449 u48 48) u112 112),Z1095,Z1095⟩,⟨Z1890,(R (R Z6839 u30 30) u92 92),Z1890,Z1890⟩,⟨(R u120 Z2821 120),(R Z7523 u92 92),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨Z390,(R (R Z4569 u48 48) u112 112),Z390,Z390⟩,⟨Z1267,(R (R Z5818 u48 48) u112 112),Z1267,Z1267⟩,⟨Z2178,(R Z7057 u16 16),Z2178,Z2178⟩,⟨(R (R Z3104 u92 92) u128 128),(R Z7697 u30 30),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨Z602,Z4939,Z602,Z602⟩,⟨Z1416,(R Z6240 u16 16),Z1416,Z1416⟩,⟨(R u109 Z2317 109),(R Z7227 u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3719,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z970,(R (R Z5253 u48 48) u112 112),Z970,Z970⟩,⟨Z1731,Z6692,Z1731,Z1731⟩,⟨(R Z2650 u56 56),(R Z7411 u88 88),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z285,(R Z4138 u78 78),Z285,Z285⟩,⟨Z1129,(R (R (R Z5603 u48 48) u93 93) u112 112),Z1129,Z1129⟩,⟨Z1959,(R Z6892 u30 30),Z1959,Z1959⟩,⟨Z2946,(R (R Z7572 u88 88) u104 104),Z2946,Z2946⟩⟩,⟨⟨Z472,(R (R Z4706 u48 48) u112 112),Z472,Z472⟩,⟨Z1311,Z5978,Z1311,Z1311⟩,⟨(R u43 Z2218 43),(R Z7097 u92 92),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z3237,(R Z7752 u92 92),Z3237,Z3237⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4986 u48 48) u112 112),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1433,(R Z6312 u92 92),Z1433,Z1433⟩,⟨(R u62 (R u45 Z2339 45) 62),(R Z7260 u30 30),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3583,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z772,(R Z5061 u78 78),Z772,Z772⟩,⟨(R u23 Z1574 23),(R Z6409 u92 92),(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨(R u113 Z2512 113),(R (R Z7311 u16 16) u30 30),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z176,Z3823,Z176,Z176⟩,⟨Z1002,Z5324,Z1002,Z1002⟩,⟨(R u107 Z1818 107),(R (R Z6767 u16 16) u88 88),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2678,(R Z7445 u92 92),Z2678,Z2678⟩⟩,⟨⟨Z331,Z4224,Z331,Z331⟩,⟨(R u23 Z1157 23),(R (R Z5675 u48 48) u112 112),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z2017,(R Z6947 u88 88),Z2017,Z2017⟩,⟨Z2999,Z7628,Z2999,Z2999⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4833 u48 48) u112 112),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1354 u92 92),Z6070,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u107 Z2241 107),(R Z7143 u30 30),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3632,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z5135 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u23 Z1590 23),(R (R Z6456 u88 88) u92 92),(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R u49 Z2531 49),(R (R (R Z7337 u16 16) u88 88) u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u1 Z199 1),Z3878,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z1039 u92 92),Z5387,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1863,(R Z6806 u88 88),Z1863,Z1863⟩,⟨(R u120 Z2764 120),(R Z7492 u30 30),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z363,Z4422,Z363,Z363⟩,⟨(R u23 Z1204 23),(R (R Z5756 u48 48) u112 112),(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨(R (R Z2073 u48 48) u56 56),(R Z7002 u30 30),(R (R Z2073 u48 48) u56 56),(R (R Z2073 u48 48) u56 56)⟩,⟨(R u64 Z3063 64),(R (R Z7657 u30 30) u88 88),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨Z573,(R Z4906 u78 78),Z573,Z573⟩,⟨Z1386,(R Z6133 u30 30),Z1386,Z1386⟩,⟨(R u45 Z2301 45),Z7194,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3684,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z926,(R Z5197 u93 93),Z926,Z926⟩,⟨(R u64 Z1643 64),(R Z6552 u92 92),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u113 Z2602 113),(R (R (R Z7364 u16 16) u30 30) u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z258,Z4070,Z258,Z258⟩,⟨Z1101,(R (R Z5468 u48 48) u112 112),Z1101,Z1101⟩,⟨(R u109 Z1918 109),(R Z6849 u30 30),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),(R Z7531 u30 30),(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4578,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1283,(R (R Z5838 u48 48) u112 112),Z1283,Z1283⟩,⟨Z2198,(R (R Z7062 u16 16) u104 104),Z2198,Z2198⟩,⟨(R u45 Z3121 45),(R Z7706 u104 104),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R Z612 u92 92),Z4943,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1421,(R (R Z6247 u16 16) u88 88),Z1421,Z1421⟩,⟨(R u109 Z2322 109),(R Z7231 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3463⟩⟩,⟨⟨⟨Z139,Z3735,Z139,Z139⟩,⟨(R Z985 u87 87),(R Z5262 u93 93),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1755,(R Z6722 u30 30),Z1755,Z1755⟩,⟨(R Z2654 u56 56),Z7415,(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4146 u78 78) u93 93),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1139,(R (R Z5620 u48 48) u112 112),Z1139,Z1139⟩,⟨Z1967,(R Z6917 u16 16),Z1967,Z1967⟩,⟨(R u62 Z2963 62),(R Z7579 u30 30),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨Z478,(R Z4751 u78 78),Z478,Z478⟩,⟨Z1321,(R Z5996 u30 30),Z1321,Z1321⟩,⟨(R u43 Z2224 43),Z7104,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3255,(R (R Z7776 u30 30) u104 104),Z3255,Z3255⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4997 u48 48) u112 112),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1437,Z6332,Z1437,Z1437⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7267,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3591,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z776,(R Z5078 u78 78),Z776,Z776⟩,⟨Z1578,(R Z6416 u30 30),Z1578,Z1578⟩,⟨(R u113 Z2518 113),(R (R Z7322 u16 16) u92 92),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z184,Z3847,Z184,Z184⟩,⟨Z1006,Z5345,Z1006,Z1006⟩,⟨Z1833,(R Z6775 u16 16),Z1833,Z1833⟩,⟨(R u113 Z2713 113),(R Z7453 u30 30),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z347 u87 87),Z4252,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u23 Z1161 23),Z5695,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2038,Z6963,Z2038,Z2038⟩,⟨(R u107 Z3028 107),(R Z7639 u88 88),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4856 u93 93),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1359 u92 92),Z6088,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u43 Z2246 43),(R Z7161 u104 104),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3347⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3639,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z5147 u78 78) u93 93),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1605,(R Z6466 u88 88),Z1605,Z1605⟩,⟨(R u113 Z2551 113),(R (R Z7341 u16 16) u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3882,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u23 Z1044 23),Z5402,(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨Z1879,(R (R Z6820 u30 30) u88 88),Z1879,Z1879⟩,⟨(R u120 Z2776 120),(R Z7504 u88 88),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z372,Z4458,Z372,Z372⟩,⟨Z1212,Z5776,Z1212,Z1212⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7007 u30 30),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z3076,(R Z7665 u88 88),Z3076,Z3076⟩⟩,⟨⟨(R Z587 u16 16),(R (R (R Z4916 u48 48) u78 78) u112 112),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1407 u92 92),(R Z6148 u104 104),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2308 45),Z7204,(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3707,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z931,Z5219,Z931,Z931⟩,⟨(R (R (R Z1673 u88 88) u92 92) u128 128),(R Z6592 u30 30),(R (R (R Z1673 u88 88) u92 92) u128 128),(R (R (R Z1673 u88 88) u92 92) u128 128)⟩,⟨(R u113 Z2613 113),(R (R Z7368 u16 16) u30 30),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z267,(R (R Z4102 u48 48) u112 112),Z267,Z267⟩,⟨Z1108,(R (R Z5489 u48 48) u112 112),Z1108,Z1108⟩,⟨(R u109 Z1931 109),(R Z6857 u104 104),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R (R u120 (R (R Z2892 u88 88) u104 104) 120) u128 128),(R Z7535 u30 30),(R (R u120 (R (R Z2892 u88 88) u104 104) 120) u128 128),(R (R u120 (R (R Z2892 u88 88) u104 104) 120) u128 128)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4632 u48 48) u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1301 u93 93),(R (R Z5856 u48 48) u112 112),(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨Z2203,(R Z7073 u30 30),Z2203,Z2203⟩,⟨(R (R Z3153 u93 93) u126 126),(R (R Z7734 u30 30) u92 92),(R (R Z3153 u93 93) u126 126),(R (R Z3153 u93 93) u126 126)⟩⟩,⟨⟨(R Z616 u92 92),Z4949,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1425,(R (R Z6258 u16 16) u30 30),Z1425,Z1425⟩,⟨(R u109 Z2326 109),Z7240,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3488⟩⟩,⟨⟨⟨Z159,Z3763,Z159,Z159⟩,⟨Z990,(R (R Z5272 u48 48) u112 112),Z990,Z990⟩,⟨Z1774,(R Z6736 u88 88),Z1774,Z1774⟩,⟨Z2662,(R (R Z7424 u88 88) u92 92),Z2662,Z2662⟩⟩,⟨⟨(R Z299 u78 78),(R (R (R Z4171 u48 48) u78 78) u112 112),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R Z1143 u88 88),(R (R Z5633 u48 48) u112 112),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1987,(R (R Z6922 u16 16) u92 92),Z1987,Z1987⟩,⟨Z2976,(R Z7589 u92 92),Z2976,Z2976⟩⟩,⟨⟨Z489,(R (R Z4757 u78 78) u93 93),Z489,Z489⟩,⟨(R Z1329 u30 30),Z6012,(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R u107 Z2228 107),(R Z7119 u30 30),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z3262 u128 128),(R (R Z7783 u30 30) u104 104),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z5015,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R Z1488 u30 30),(R Z6356 u88 88),(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7280 u104 104),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3553⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3596,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z820,(R Z5096 u78 78),Z820,Z820⟩,⟨Z1582,(R Z6426 u104 104),Z1582,Z1582⟩,⟨(R u49 Z2523 49),(R Z7327 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z188,Z3861,Z188,Z188⟩,⟨Z1014,(R Z5352 u93 93),Z1014,Z1014⟩,⟨Z1844,(R Z6783 u92 92),Z1844,Z1844⟩,⟨(R u113 Z2720 113),(R Z7457 u30 30),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z351 u87 87),Z4284,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u23 Z1167 23),(R Z5716 u93 93),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R Z2046 u104 104),(R (R Z6973 u30 30) u88 88),(R Z2046 u104 104),(R Z2046 u104 104)⟩,⟨(R u107 Z3037 107),(R (R Z7647 u88 88) u92 92),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4878 u48 48) u112 112),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1363,Z6116,Z1363,Z1363⟩,⟨(R u107 Z2270 107),(R (R Z7178 u16 16) u92 92),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3654,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z905,(R (R (R Z5167 u48 48) u78 78) u112 112),Z905,Z905⟩,⟨(R (R Z1620 u87 87) u93 93),(R Z6480 u88 88),(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R u113 Z2555 113),(R (R (R Z7353 u16 16) u30 30) u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3886,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R Z1090 u87 87) u93 93),Z5433,(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨(R Z1886 u104 104),(R Z6825 u88 88),(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨(R u120 Z2815 120),(R Z7512 u92 92),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4496 u48 48) u112 112),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R Z1227 u56 56),(R (R Z5797 u48 48) u112 112),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z2155,(R Z7044 u30 30),Z2155,Z2155⟩,⟨(R (R Z3100 u92 92) u128 128),(R (R Z7688 u30 30) u92 92),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨(R Z591 u16 16),Z4930,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R Z1411 u92 92),(R Z6198 u30 30),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2313 109),Z7216,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3713,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z936,(R (R Z5242 u48 48) u112 112),Z936,Z936⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6620,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2626,(R Z7401 u92 92),Z2626,Z2626⟩⟩,⟨⟨Z272,(R Z4122 u78 78),Z272,Z272⟩,⟨(R Z1120 u30 30),(R Z5587 u93 93),(R Z1120 u30 30),(R Z1120 u30 30)⟩,⟨Z1947,(R Z6871 u104 104),Z1947,Z1947⟩,⟨(R u113 Z2928 113),(R Z7567 u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z459,(R (R Z4697 u48 48) u112 112),Z459,Z459⟩,⟨(R Z1306 u93 93),Z5958,(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u43 Z2213 43),(R Z7086 u30 30),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u62 (R Z3183 u30 30) 62),(R (R Z7738 u30 30) u92 92),(R u62 (R Z3183 u30 30) 62),(R u62 (R Z3183 u30 30) 62)⟩⟩,⟨⟨(R u45 Z627 45),Z4979,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1429,Z6296,Z1429,Z1429⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z7255 u92 92),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3495⟩⟩,⟨⟨⟨Z163,Z3794,Z163,Z163⟩,⟨Z994,(R (R Z5293 u48 48) u112 112),Z994,Z994⟩,⟨Z1780,(R Z6748 u16 16),Z1780,Z1780⟩,⟨(R u120 Z2667 120),(R Z7430 u88 88),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R u23 Z308 23),Z4190,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u23 Z1149 23),(R (R Z5646 u48 48) u112 112),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨(R Z1991 u104 104),(R Z6927 u16 16),(R Z1991 u104 104),(R Z1991 u104 104)⟩,⟨Z2988,(R Z7598 u30 30),Z2988,Z2988⟩⟩,⟨⟨Z501,(R Z4765 u78 78),Z501,Z501⟩,⟨Z1339,(R Z6039 u16 16),Z1339,Z1339⟩,⟨(R u107 Z2233 107),(R Z7129 u92 92),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u64 Z3271 64)⟩,⟨⟨(R Z748 u16 16),(R (R Z5031 u48 48) u112 112),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1556,(R Z6366 u30 30),Z1556,Z1556⟩,⟨(R u49 Z2499 49),(R (R Z7295 u16 16) u88 88),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3566⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35167 ok35167)
