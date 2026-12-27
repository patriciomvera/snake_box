import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s34813 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440925) (lf 8707718976887310499876) (lf 57349)) (node (lf 125905692565637) (lf 113258154016784) (lf 125905692565637) (lf 125905692565637)) (node (lf 34638710399027) (lf 927851479636181056) (lf 34638710399027) (lf 34638710399027)) (node (lf 1826971) (lf 6124985642184786214924) (lf 1826971) (lf 1826971))) (node (node (lf 110511187370119) (lf 3342663) (lf 7010609521500759752752) (lf 110511187370119)) (node (lf 90068884478223274941366282) (lf 94566456066076) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 105015844192414) (lf 1004393985764278284) (lf 105015844192414) (lf 105015844192414)) (node (lf 7047274567) (lf 6936777489418304241676) (lf 7047274567) (lf 7047274567))) (node (node (lf 44531361898509) (lf 3219847) (lf 44531361898509) (lf 44531361898509)) (node (lf 34637904994347) (lf 86869874835486) (lf 34637904994347) (lf 34637904994347)) (node (lf 1663051) (lf 1062972118612672548) (lf 1663051) (lf 1663051)) (node (lf 69826438324303) (lf 6272631656766815633428) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10805780631) (lf 13087014988) (lf 10805780631) (lf 10805780631)) (node (lf 11879702701) (lf 94566456328236) (lf 11879702701) (lf 11879702701)) (node (lf 119311307415701) (lf 936836692550746120) (lf 119311307415701) (lf 119311307415701)) (node (lf 16712114393) (lf 1098975076840013872) (lf 16712114393) (lf 16712114393)))) (node (node (node (lf 1597587) (lf 3227943) (lf 8781442903887011250214) (lf 1597587)) (node (lf 127005338443943) (lf 756688306724732952) (lf 127005338443943) (lf 127005338443943)) (node (lf 105015911276715) (lf 116556688949312) (lf 105015911276715) (lf 105015911276715)) (node (lf 794719) (lf 801728703997820940) (lf 794719) (lf 794719))) (node (node (lf 10403029131) (lf 3490133) (lf 7231979458684443410482) (lf 10403029131)) (node (lf 33538393350187) (lf 113254932676636) (lf 33538393350187) (lf 33538393350187)) (node (lf 46734412128261) (lf 1062965519932293132) (lf 46734412128261) (lf 46734412128261)) (node (lf 13282196222757368004680) (lf 7674728317161321299980) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 10403094675) (lf 107212987154460) (lf 10403094675) (lf 10403094675)) (node (lf 61027123585063) (lf 783718702595293224) (lf 61027123585063) (lf 61027123585063)) (node (lf 1695823) (lf 1071972721200316458) (lf 1695823) (lf 1695823)) (node (lf 16040927409) (lf 7010555462912068419604) (lf 16040927409) (lf 16040927409))) (node (node (lf 3959676955) (lf 92361661317136) (lf 3959676955) (lf 3959676955)) (node (lf 102266796662930) (lf 95663954591790) (lf 102266796662930) (lf 102266796662930)) (node (lf 1777875) (lf 6936723444023752441864) (lf 1777875) (lf 1777875)) (node (lf 16443482301) (lf 882809991307231294) (lf 16443482301) (lf 16443482301)))) (node (node (node (lf 10000375941) (lf 3244337) (lf 8781695105466144456742) (lf 10000375941)) (node (lf 26940786647049) (lf 83569326686232) (lf 26940786647049) (lf 26940786647049)) (node (lf 4362575917) (lf 8456503372) (lf 4362575917) (lf 4362575917)) (node (lf 1990885) (lf 8560027917512914272268) (lf 1990885) (lf 1990885))) (node (node (lf 42334217805837) (lf 3514795) (lf 8781695117560772362300) (lf 42334217805837)) (node (lf 59927477723173) (lf 116554675683356) (lf 59927477723173) (lf 59927477723173)) (node (lf 15503794375) (lf 950357387842568212) (lf 15503794375) (lf 15503794375)) (node (lf 136904835670185) (lf 855771899660582926) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 954846693886673028) (lf 107212987940894) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 96218744414351) (lf 900812292907139112) (lf 96218744414351) (lf 96218744414351)) (node (lf 8781650092566125297806) (lf 1062972120223285308) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16846315699) (lf 882795697656070180) (lf 16846315699) (lf 16846315699))) (node (node (lf 1302559) (lf 927833887449874448) (lf 1302559) (lf 1302559)) (node (lf 1387172460931350548) (lf 100060658925622) (lf 1387172460931350548) (lf 1387172460931350548)) (node (lf 6510288981) (lf 7010564463514253410312) (lf 6510288981) (lf 6510288981)) (node (lf 3187075) (lf 8781397866791225835556) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13355786375) (lf 3178813) (lf 8707709972986590625834) (lf 13355786375)) (node (lf 97318121808009) (lf 86865713807388) (lf 97318121808009) (lf 97318121808009)) (node (lf 69823350956079) (lf 1004393985495842824) (lf 69823350956079) (lf 69823350956079)) (node (lf 7852564549) (lf 7010528436916257636364) (lf 7852564549) (lf 7852564549))) (node (node (lf 43433863667727) (lf 3309933) (lf 43433863667727) (lf 43433863667727)) (node (lf 97318390243469) (lf 783713205037154334) (lf 97318390243469) (lf 97318390243469)) (node (lf 128106595147913) (lf 116011631378500) (lf 128106595147913) (lf 128106595147913)) (node (lf 9224444023324234301610) (lf 8707709957593427836942) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 12282175639) (lf 107214866481210) (lf 12282175639) (lf 12282175639)) (node (lf 26941189365801) (lf 819749698637578284) (lf 26941189365801) (lf 26941189365801)) (node (lf 14027448521) (lf 6493893499862860808200) (lf 14027448521) (lf 14027448521)) (node (lf 8523817079) (lf 792727003643379754) (lf 8523817079) (lf 8523817079))) (node (node (lf 1319064) (lf 102261024309264) (lf 1319064) (lf 1319064)) (node (lf 16577388711) (lf 927843783054721082) (lf 16577388711) (lf 16577388711)) (node (lf 761931) (lf 8560226073697495678984) (lf 761931) (lf 761931)) (node (lf 3326221) (lf 8707655926492527198244) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 548871) (lf 3359007) (lf 8781587017975575740452) (lf 548871)) (node (lf 125355601207428) (lf 8456503312) (lf 125355601207428) (lf 125355601207428)) (node (lf 94902964506261946789871642) (lf 109959619084352) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 2056395) (lf 6936642381429482881036) (lf 2056395) (lf 2056395))) (node (node (lf 110512261243017) (lf 3457357) (lf 8707709976285125509168) (lf 110512261243017)) (node (lf 129204361732267) (lf 95663954444316) (lf 129204361732267) (lf 129204361732267)) (node (lf 4362592317) (lf 1004399483322499084) (lf 4362592317) (lf 4362592317)) (node (lf 16040927463) (lf 7010609501709550452748) (lf 16040927463) (lf 16040927463))) (node (node (lf 26939175837705) (lf 3408255) (lf 26939175837705) (lf 26939175837705)) (node (lf 26941189316623) (lf 86869874933790) (lf 26941189316623) (lf 26941189316623)) (node (lf 13893197963) (lf 1004407181648838694) (lf 13893197963) (lf 13893197963)) (node (lf 13503584176538449985582) (lf 8707601874500905631764) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 10268876937) (lf 116561319559252) (lf 10268876937) (lf 10268876937)) (node (lf 1466419) (lf 954857687458938924) (lf 1466419) (lf 1466419)) (node (lf 9003002018649834406084) (lf 6125057697579801018376) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8523833403) (lf 936846589766008882) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 1409359877) (lf 3162411) (lf 8781451911086266007590) (lf 1409359877)) (node (lf 819750800968704134) (lf 774702707247513624) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 9224227824150620029098) (lf 954873077803089992) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1827023) (lf 936836692819181580) (lf 1827023) (lf 1827023))) (node (node (lf 13624270987) (lf 3473751) (lf 7674701321951836094524) (lf 13624270987)) (node (lf 24741897609229) (lf 8456241180) (lf 24741897609229) (lf 24741897609229)) (node (lf 125908377215173) (lf 950352989393338382) (lf 125908377215173) (lf 125908377215173)) (node (lf 13282196222757367775272) (lf 8781587004781436207116) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 7748434236364146507923) (lf 116561319460892) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 91277957943850287122137102) (lf 837761893963087912) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 100948774286038799349235726) (lf 950363986791481392) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15906513073) (lf 9002803822876323872788) (lf 15906513073) (lf 15906513073))) (node (node (lf 10671579275) (lf 4295196688) (lf 10671579275) (lf 10671579275)) (node (lf 4094058533) (lf 95663954690094) (lf 4094058533) (lf 4094058533)) (node (lf 1777815) (lf 8781397851398063046664) (lf 1777815) (lf 1777815)) (node (lf 137455329837244) (lf 1098982773421408318) (lf 137455329837244) (lf 137455329837244)))) (node (node (node (lf 13221666949) (lf 3391797) (lf 7010555475006696325162) (lf 13221666949)) (node (lf 10920940892388331929608) (lf 900803496814116888) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 11658630518499585654812) (lf 1117005965339394126) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 1892547) (lf 6272640659568023879692) (lf 1892547) (lf 1892547))) (node (node (lf 81000834017453136398098436) (lf 3228003) (lf 8707746012778725933118) (lf 81000834017453136398098436)) (node (lf 90673421238059478307602444) (lf 136347898544156) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 15503777927) (lf 122606553661476) (lf 15503777927) (lf 15503777927)) (node (lf 7315742763) (lf 8560027918612425900046) (lf 7315742763) (lf 7315742763))) (node (node (lf 116558434312324) (lf 94563100811308) (lf 116558434312324) (lf 116558434312324)) (node (lf 131403384971407) (lf 927833888658145320) (lf 131403384971407) (lf 131403384971407)) (node (lf 53331750412365) (lf 5460866824533992112136) (lf 53331750412365) (lf 53331750412365)) (node (lf 8121131093) (lf 1071946882005975076) (lf 8121131093) (lf 8121131093))) (node (node (lf 10551960982613777367054) (lf 94563100622864) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 11437512784544503578662) (lf 100064014368822) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6510288969) (lf 7231970428395444469768) (lf 6510288969) (lf 6510288969)) (node (lf 3293443) (lf 6936741473815424745508) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11208417415) (lf 3408193) (lf 8707718980185845383210) (lf 11208417415)) (node (lf 128104447385737) (lf 86867861291036) (lf 128104447385737) (lf 128104447385737)) (node (lf 34638576082975) (lf 950362884595482632) (lf 34638576082975) (lf 34638576082975)) (node (lf 16443580645) (lf 8707628891700623392780) (lf 16443580645) (lf 16443580645))) (node (node (lf 113810124955787) (lf 3244399) (lf 113810124955787) (lf 113810124955787)) (node (lf 130304007577741) (lf 9150404802561591132190) (lf 130304007577741) (lf 130304007577741)) (node (lf 128107668906181) (lf 1004393987374891044) (lf 128107668906181) (lf 128107668906181)) (node (lf 1639370194860933164) (lf 765699907515662356) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 12282224791) (lf 13086851136) (lf 12282224791) (lf 12282224791)) (node (lf 26941189333009) (lf 900814488306450476) (lf 26941189333009) (lf 26941189333009)) (node (lf 942163) (lf 6051198663690790535176) (lf 942163) (lf 942163)) (node (lf 16712130803) (lf 882798996190953514) (lf 16712130803) (lf 16712130803))) (node (node (lf 417827) (lf 113254932676624) (lf 417827) (lf 417827)) (node (lf 9076653868811560468630) (lf 102263037624378) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 679963) (lf 8781695088973470040072) (lf 679963) (lf 679963)) (node (lf 3375377) (lf 8707664933691781955620) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1138821) (lf 3490079) (lf 6494019617145101828134) (lf 1138821)) (node (lf 30239321546759) (lf 900803493189877784) (lf 30239321546759) (lf 30239321546759)) (node (lf 105016045559987) (lf 136347495530560) (lf 105016045559987) (lf 105016045559987)) (node (lf 1810525) (lf 8559955859918876213260) (lf 1810525) (lf 1810525))) (node (node (lf 900812294652502150) (lf 3457359) (lf 7674701315354766327856) (lf 900812294652502150)) (node (lf 129205167055019) (lf 100062001020956) (lf 129205167055019) (lf 129205167055019)) (node (lf 565315) (lf 950363984375562252) (lf 565315) (lf 565315)) (node (lf 16577847527) (lf 8707709956493916209164) (lf 16577847527) (lf 16577847527))) (node (node (lf 10035244958226898321416) (lf 6442999824) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 61026184060943) (lf 86869875097630) (lf 61026184060943) (lf 61026184060943)) (node (lf 42336231399437) (lf 950357389318963242) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040911055) (lf 8707610881700160389140) (lf 16040911055) (lf 16040911055))) (node (node (lf 14563942553) (lf 136352529055840) (lf 14563942553) (lf 14563942553)) (node (lf 7718002739) (lf 819750796135940142) (lf 7718002739) (lf 7718002739)) (node (lf 729171) (lf 6936714436824497684488) (lf 729171) (lf 729171)) (node (lf 2056379) (lf 1098976176351641650) (lf 2056379) (lf 2056379)))) (node (node (node (lf 4630618117) (lf 3326251) (lf 7674692302657953431590) (lf 4630618117)) (node (lf 1035927981531652230) (lf 819738701508034584) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 9224227823600260169882) (lf 954873080621727816) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 843877) (lf 1098966279404814348) (lf 843877) (lf 843877))) (node (node (lf 1155085) (lf 3391835) (lf 7674728343549600366652) (lf 1155085)) (node (lf 59926403964941) (lf 109959619084316) (lf 59926403964941) (lf 59926403964941)) (node (lf 954873085387358340) (lf 87970863013908) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15638257833) (lf 8781713105571002810380) (lf 15638257833) (lf 15638257833))) (node (node (lf 1946361877) (lf 878297595452440606) (lf 1946361877) (lf 1946361877)) (node (lf 131403519221931) (lf 92364077531176) (lf 131403519221931) (lf 131403519221931)) (node (lf 131405666967755) (lf 1044951123838697520) (lf 131405666967755) (lf 131405666967755)) (node (lf 1071986469257216176) (lf 9002866873271107174420) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 837756402512576650) (lf 136347495137296) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 7852154917) (lf 1116988373153349678) (lf 7852154917) (lf 7852154917)) (node (lf 1827015) (lf 7674611221371986198536) (lf 1827015) (lf 1827015)) (node (lf 8523735103) (lf 6272640672762163413028) (lf 8523735103) (lf 8523735103)))) (node (node (node (lf 1006706695) (lf 3359031) (lf 8707655929791062081578) (lf 1006706695)) (node (lf 128104447402149) (lf 927825094578389016) (lf 128104447402149) (lf 128104447402149)) (node (lf 35738356244535) (lf 116556689047636) (lf 35738356244535) (lf 35738356244535)) (node (lf 1876069) (lf 7010510422517748121612) (lf 1876069) (lf 1876069))) (node (node (lf 11543879818) (lf 3211625) (lf 8707908142365311565886) (lf 11543879818)) (node (lf 130304007577771) (lf 756691607272882206) (lf 130304007577771) (lf 130304007577771)) (node (lf 57729796874309) (lf 122606956314666) (lf 57729796874309) (lf 57729796874309)) (node (lf 16846266603) (lf 7674611224670521081870) (lf 16846266603) (lf 16846266603))) (node (node (lf 3691192343) (lf 107213927219244) (lf 3691192343) (lf 3691192343)) (node (lf 131404458745999) (lf 92367433236520) (lf 131404458745999) (lf 131404458745999)) (node (lf 53331750412305) (lf 6493884492663606050824) (lf 53331750412305) (lf 53331750412305)) (node (lf 136905641320661) (lf 801732003874881574) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 8191075032088930599054) (lf 95661806960656) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12819292339) (lf 927841585239539766) (lf 12819292339) (lf 12819292339)) (node (lf 8120901657) (lf 8781496930589865377800) (lf 8120901657) (lf 8120901657)) (node (lf 3514795) (lf 8707628904894762926116) (lf 3514795) (lf 3514795)))) (node (node (node (lf 40133852274697) (lf 3522881) (lf 8707908131370195288106) (lf 40133852274697)) (node (lf 15637749897) (lf 819747494782369820) (lf 15637749897) (lf 15637749897)) (node (lf 69823216672815) (lf 1044957718224109576) (lf 69823216672815) (lf 69823216672815)) (node (lf 15906676933) (lf 6936768482219049484300) (lf 15906676933) (lf 15906676933))) (node (node (lf 783713206178758790) (lf 3178869) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 6936768500368374268044) (lf 9150422816960100646942) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 128107132035209) (lf 1004399484933111844) (lf 128107132035209) (lf 128107132035209)) (node (lf 1941739) (lf 855771900063236116) (lf 1941739) (lf 1941739))) (node (node (lf 1261021641035644936) (lf 136352529055808) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 35737416605713) (lf 94564442964012) (lf 35737416605713) (lf 35737416605713)) (node (lf 1990867) (lf 7674512142180183867400) (lf 1990867) (lf 1990867)) (node (lf 16577781943) (lf 1098971778305130538) (lf 16577781943) (lf 16577781943))) (node (node (lf 55528357437477) (lf 8456241168) (lf 55528357437477) (lf 55528357437477)) (node (lf 16711491737) (lf 102263037722682) (lf 16711491737) (lf 16711491737)) (node (lf 104576584825608356753915930) (lf 6272532573176966791180) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3358995) (lf 7674692301558441803812) (lf 3358995) (lf 3358995))))) (node (node (node (node (lf 1204359) (lf 3309861) (lf 6936768496512700645414) (lf 1204359)) (node (lf 88859811084653856798556166) (lf 711652308303462424) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 103916399648923) (lf 1117005965339246656) (lf 103916399648923) (lf 103916399648923)) (node (lf 6241820749) (lf 738678309214519308) (lf 6241820749) (lf 6241820749))) (node (node (lf 2885787659) (lf 3375445) (lf 8707746005082144538672) (lf 2885787659)) (node (lf 1053944578930204810) (lf 1116994970222805020) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 1630403) (lf 950373879980359692) (lf 1630403) (lf 1630403)) (node (lf 15503777959) (lf 7674701295563557027852) (lf 15503777959) (lf 15503777959))) (node (node (lf 10035389090457605734408) (lf 107212584779800) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 34637770743823) (lf 774711503340535848) (lf 34637770743823) (lf 34637770743823)) (node (lf 59928551661581) (lf 950367284923760682) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040960233) (lf 8707628896098669903892) (lf 16040960233) (lf 16040960233))) (node (node (lf 2080612379) (lf 83567178874896) (lf 2080612379) (lf 2080612379)) (node (lf 102816619585683) (lf 900815587818078254) (lf 102816619585683) (lf 102816619585683)) (node (lf 679959) (lf 8707601867903835865096) (lf 679959) (lf 679959)) (node (lf 16846332093) (lf 1044938478381236284) (lf 16846332093) (lf 16846332093)))) (node (node (node (lf 9463472261) (lf 3440943) (lf 8560145025396877279270) (lf 9463472261)) (node (lf 57727112241189) (lf 837753102030815256) (lf 57727112241189) (lf 57727112241189)) (node (lf 35738222026781) (lf 113258154016844) (lf 35738222026781) (lf 35738222026781)) (node (lf 942183) (lf 6567779557548658819084) (lf 942183) (lf 942183))) (node (node (lf 15944059559941) (lf 3408225) (lf 8560226102284798001212) (lf 15944059559941)) (node (lf 33538393350157) (lf 8456339484) (lf 33538393350157) (lf 33538393350157)) (node (lf 1630279) (lf 950349691261059092) (lf 1630279) (lf 1630279)) (node (lf 15638241449) (lf 738678309348737038) (lf 15638241449) (lf 15638241449))) (node (node (lf 5704491029) (lf 107212987531294) (lf 5704491029) (lf 5704491029)) (node (lf 105015240155279) (lf 1116985074618204200) (lf 105015240155279) (lf 105015240155279)) (node (lf 113813078204559) (lf 1071972721602969648) (lf 113813078204559) (lf 113813078204559)) (node (lf 1990771) (lf 792723705108496420) (lf 1990771) (lf 1990771))) (node (node (lf 10478164998020038606868) (lf 86867861291024) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 7852236821) (lf 837769592691966006) (lf 7852236821) (lf 7852236821)) (node (lf 1630359) (lf 7674638242969750470664) (lf 1630359) (lf 1630359)) (node (lf 8523620417) (lf 7010510435711887654948) (lf 8523620417) (lf 8523620417)))) (node (node (node (lf 4765048839) (lf 3359035) (lf 7010609518202224869418) (lf 4765048839)) (node (lf 11342766217) (lf 83571340214296) (lf 11342766217) (lf 11342766217)) (node (lf 35738356211759) (lf 950336496316022792) (lf 35738356211759) (lf 35738356211759)) (node (lf 7047258149) (lf 9002758782482003574796) (lf 7047258149) (lf 7047258149))) (node (node (lf 25839664226311) (lf 3342697) (lf 25839664226311) (lf 25839664226311)) (node (lf 103915460059277) (lf 6862972508620426952734) (lf 103915460059277) (lf 103915460059277)) (node (lf 99135754527527676485861384) (lf 122607493185586) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040943819) (lf 7010609502809062080526) (lf 16040943819) (lf 16040943819))) (node (node (lf 3691175943) (lf 107214061682734) (lf 3691175943) (lf 3691175943)) (node (lf 8781505959783715651726) (lf 783720899605282860) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 53331750363153) (lf 8559919828922833928200) (lf 53331750363153) (lf 53331750363153)) (node (lf 136905641205973) (lf 936839992696242214) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 8191210140077751713934) (lf 100059853537296) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819292327) (lf 100064014630966) (lf 12819292327) (lf 12819292327)) (node (lf 16711885001) (lf 8707718961494147710984) (lf 16711885001) (lf 16711885001)) (node (lf 3326217) (lf 6936768495413189017636) (lf 3326217) (lf 3326217)))) (node (node (node (lf 79791760605864921497911300) (lf 3227973) (lf 7010564485504485965872) (lf 79791760605864921497911300)) (node (lf 25841543503883) (lf 92365419511836) (lf 25841543503883) (lf 25841543503883)) (node (lf 105015911309471) (lf 122606285062156) (lf 105015911309471) (lf 105015911309471)) (node (lf 15369543845) (lf 8560081960708442816524) (lf 15369543845) (lf 15369543845))) (node (node (lf 927837191354310790) (lf 3424633) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 8707709974640019669132) (lf 927828389891932190) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8560226109437932765320) (lf 1004407181514620964) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906676909) (lf 1062937482922655764) (lf 15906676909) (lf 15906676909))) (node (node (lf 1261056275853262856) (lf 109964249792584) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 11215841098488869093392) (lf 7822320301741961707564) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 102762974726248130400632900) (lf 792721504474628104) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13872496543863466164312) (lf 882802294725836848) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 88255274378863047984037892) (lf 6443073552) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 136351657033880) (lf 1116994970223116346) (lf 136351657033880) (lf 136351657033880)) (node (lf 2056413) (lf 7674485122781442850828) (lf 2056413) (lf 2056413)) (node (lf 3490073) (lf 9002857874867945439268) (lf 3490073) (lf 3490073)))))) (node (node (node (node (node (lf 90117) (lf 3473693) (lf 9002866882067200196644) (lf 90117)) (node (lf 94569275629700) (lf 116554675683344) (lf 94569275629700) (lf 94569275629700)) (node (lf 34638710399019) (lf 954873077803057216) (lf 34638710399019) (lf 34638710399019)) (node (lf 1728715) (lf 6272559594774731063308) (lf 1728715) (lf 1728715))) (node (node (lf 110512261111943) (lf 3408201) (lf 7231970450385677025328) (lf 110512261111943)) (node (lf 90068884532266470469812234) (lf 837765192095219740) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 105015844126878) (lf 950352989259120652) (lf 105015844126878) (lf 105015844126878)) (node (lf 7047274535) (lf 7010564465713276665868) (lf 7047274535) (lf 7047274535))) (node (node (lf 26939175854089) (lf 3416479) (lf 26939175854089) (lf 26939175854089)) (node (lf 26941189349391) (lf 900806793335734302) (lf 26941189349391) (lf 26941189349391)) (node (lf 5302231115) (lf 1071979317867429924) (lf 5302231115) (lf 5302231115)) (node (lf 69826438094895) (lf 6493992585651732906004) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 10268893321) (lf 13087260748) (lf 10268893321) (lf 10268893321)) (node (lf 11879702697) (lf 927836087681400876) (lf 11879702697) (lf 11879702697)) (node (lf 121510330671253) (lf 1044923083607834632) (lf 121510330671253) (lf 121510330671253)) (node (lf 16712016089) (lf 846774597218435122) (lf 16712016089) (lf 16712016089)))) (node (node (node (lf 873778601320824964) (lf 3309863) (lf 9002803832771928522790) (lf 873778601320824964)) (node (lf 127005875314855) (lf 774702703086764056) (lf 127005875314855) (lf 127005875314855)) (node (lf 102816351084699) (lf 136347495694400) (lf 102816351084699) (lf 102816351084699)) (node (lf 778319) (lf 846764700271607820) (lf 778319) (lf 778319))) (node (node (lf 11476770955) (lf 3539285) (lf 8560145031993947045938) (lf 11476770955)) (node (lf 26941055131661) (lf 116553870213148) (lf 26941055131661) (lf 26941055131661)) (node (lf 97926681079912863791333380) (lf 1062972117002059788) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13282196222757368004648) (lf 8707745985290935238668) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 12013707411) (lf 107213926793244) (lf 12013707411) (lf 12013707411)) (node (lf 61026049777679) (lf 819747495453573160) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535523139599) (lf 1098994318964588586) (lf 44535523139599) (lf 44535523139599)) (node (lf 16040730801) (lf 7231916391796985692180) (lf 16040730801) (lf 16040730801))) (node (node (lf 3959644179) (lf 95660598853648) (lf 3959644179) (lf 3959644179)) (node (lf 133053390700723) (lf 1116988373153087534) (lf 133053390700723) (lf 133053390700723)) (node (lf 1827033) (lf 7010510420318724866056) (lf 1827033) (lf 1827033)) (node (lf 15906611389) (lf 1044939577892864062) (lf 15906611389) (lf 15906611389)))) (node (node (node (lf 11074117765) (lf 3195187) (lf 9003083055948826001446) (lf 11074117765)) (node (lf 57727649128485) (lf 1116976278525181976) (lf 57727649128485) (lf 57727649128485)) (node (lf 4362575901) (lf 136347898544204) (lf 4362575901) (lf 4362575901)) (node (lf 1876163) (lf 8707601870102859120652) (lf 1876163) (lf 1876163))) (node (node (lf 81000833945388945089052676) (lf 3539297) (lf 8781713131959281877052) (lf 81000833945388945089052676)) (node (lf 59926403915789) (lf 116556688949276) (lf 59926403915789) (lf 59926403915789)) (node (lf 13490512007) (lf 950362885400789012) (lf 13490512007) (lf 13490512007)) (node (lf 9150634525732254580904) (lf 936836692953399310) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 116558434312338) (lf 107213658783784) (lf 116558434312338) (lf 116558434312338)) (node (lf 131403384971431) (lf 954855485617045544) (lf 131403384971431) (lf 131403384971431)) (node (lf 8781650092566125265038) (lf 1044957721847988286) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9224480056519836713138) (lf 936838893184614436) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10551960965571011592206) (lf 92365419511824) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1499191) (lf 954863182198341686) (lf 1499191) (lf 1499191)) (node (lf 5973385289) (lf 7674647250169005228040) (lf 5973385289) (lf 5973385289)) (node (lf 3195139) (lf 9002758795676143108132) (lf 3195139) (lf 3195139)))) (node (node (node (lf 10134610055) (lf 3195197) (lf 8781496949281563050026) (lf 10134610055)) (node (lf 128104984289445) (lf 900806791724777500) (lf 128104984289445) (lf 128104984289445)) (node (lf 69823350956063) (lf 950352988990685192) (lf 69823350956063) (lf 69823350956063)) (node (lf 7852564517) (lf 7231889365801174908940) (lf 7852564517) (lf 7852564517))) (node (node (lf 81605370651179753903570950) (lf 3342701) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 130304007577765) (lf 6863008537417445982238) (lf 130304007577765) (lf 130304007577765)) (node (lf 119311039013061) (lf 127557510103144) (lf 119311039013061) (lf 119311039013061)) (node (lf 1941613) (lf 8781496933888400261134) (lf 1941613) (lf 1941613))) (node (node (lf 10671546515) (lf 107214866743354) (lf 10671546515) (lf 10671546515)) (node (lf 35737416622125) (lf 837764092986343468) (lf 35737416622125) (lf 35737416622125)) (node (lf 14027440328) (lf 6936615357632695353352) (lf 14027440328) (lf 14027440328)) (node (lf 8121147447) (lf 801734202898137130) (lf 8121147447) (lf 8121147447))) (node (node (lf 303139) (lf 102263037575184) (lf 303139) (lf 303139)) (node (lf 105015642841255) (lf 954865381221597242) (lf 105015642841255) (lf 105015642841255)) (node (lf 1007709) (lf 8707800026287440527368) (lf 1007709) (lf 1007709)) (node (lf 3162383) (lf 9002803831672416895012) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 548875) (lf 3408159) (lf 8707908128071660404772) (lf 548875)) (node (lf 125355869642884) (lf 136347898544144) (lf 125355869642884) (lf 125355869642884)) (node (lf 94905178124558541550665770) (lf 113254932774976) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1663131) (lf 7010429357724455305228) (lf 1663131) (lf 1663131))) (node (node (lf 756688309476966532) (lf 3490125) (lf 8781496952580097933360) (lf 756688309476966532)) (node (lf 102815948431499) (lf 95665967710236) (lf 102815948431499) (lf 102815948431499)) (node (lf 4362592305) (lf 950357387305697292) (lf 4362592305) (lf 4362592305)) (node (lf 16577798375) (lf 7231970430594467725324) (lf 16577798375) (lf 16577798375))) (node (node (lf 44531361882121) (lf 3277185) (lf 44531361882121) (lf 44531361882121)) (node (lf 61026184060967) (lf 954849988864278558) (lf 61026184060967) (lf 61026184060967)) (node (lf 15772246155) (lf 1044957720237375526) (lf 15772246155) (lf 15772246155)) (node (lf 13503584176538181550126) (lf 6494001592850987663380) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 14563877013) (lf 116556688949283) (lf 14563877013) (lf 14563877013)) (node (lf 3959873587) (lf 1116987273641721900) (lf 3959873587) (lf 3959873587)) (node (lf 8117540287063797563540) (lf 6272631650169745866760) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8255266875) (lf 1044932980823097394) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 2483101701) (lf 3195179) (lf 9002812839971183280166) (lf 2483101701)) (node (lf 1035927981531660455) (lf 783709902341521432) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 9224227824150620029082) (lf 109957605851208) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1826975) (lf 1044923083876270092) (lf 1826975) (lf 1826975))) (node (node (lf 11476885643) (lf 3490135) (lf 8560145037491505184828) (lf 11476885643)) (node (lf 59926403964965) (lf 954873077803057180) (lf 59926403964965) (lf 59926403964965)) (node (lf 117111478853765) (lf 950356287928270862) (lf 117111478853765) (lf 117111478853765)) (node (lf 13282196222757233557544) (lf 9002947933666353479692) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 1220629) (lf 13087014940) (lf 1220629) (lf 1220629)) (node (lf 97318524510375) (lf 837761896110571560) (lf 97318524510375) (lf 97318524510375)) (node (lf 100949364644900102929465358) (lf 1004407182319927344) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15638077617) (lf 7010564470111323176980) (lf 15638077617) (lf 15638077617))) (node (node (lf 12550660251) (lf 5100503056) (lf 12550660251) (lf 12550660251)) (node (lf 4094058517) (lf 95665967956014) (lf 4094058517) (lf 4094058517)) (node (lf 1728711) (lf 6494019600652427411464) (lf 1728711) (lf 1728711)) (node (lf 137454792966332) (lf 1062957274937262148) (lf 137454792966332) (lf 137454792966332)))) (node (node (node (lf 13221798021) (lf 3424565) (lf 7231916403891613597738) (lf 13221798021)) (node (lf 97318121824421) (lf 954846689524023320) (lf 97318121824421) (lf 97318121824421)) (node (lf 12685107373) (lf 113258154164302) (lf 12685107373) (lf 12685107373)) (node (lf 1990891) (lf 6494001588452941152268) (lf 1990891) (lf 1990891))) (node (node (lf 94567463469188) (lf 3309923) (lf 9002893917958615629886) (lf 94567463469188)) (node (lf 97318390292645) (lf 6862945487022662680606) (lf 97318390292645) (lf 97318390292645)) (node (lf 8486430125394151096454) (lf 116009618112550) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449960523) (lf 6494001589552452780046) (lf 7449960523) (lf 7449960523))) (node (node (lf 1237015) (lf 107213927055404) (lf 1237015) (lf 1237015)) (node (lf 105015105872015) (lf 954855486422417448) (lf 105015105872015) (lf 105015105872015)) (node (lf 44535523155985) (lf 720652915320127496) (lf 44535523155985) (lf 44535523155985)) (node (lf 7852564565) (lf 1098968479770247204) (lf 7852564565) (lf 7852564565))) (node (node (lf 88521357582479) (lf 94564442800144) (lf 88521357582479) (lf 88521357582479)) (node (lf 11437512784544503578646) (lf 900819987475267638) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 8120967257) (lf 7674692286165279014920) (lf 8120967257) (lf 8120967257)) (node (lf 3318163) (lf 7010528450110397169700) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13356032135) (lf 3440961) (lf 8707746001783609655338) (lf 13356032135)) (node (lf 11879653513) (lf 1116979577059786780) (lf 11879653513) (lf 11879653513)) (node (lf 69823216705583) (lf 1004406080123928584) (lf 69823216705583) (lf 69823216705583)) (node (lf 15638241477) (lf 8781415867995595816972) (lf 15638241477) (lf 15638241477))) (node (node (lf 96217938911367) (lf 3285391) (lf 96217938911367) (lf 96217938911367)) (node (lf 103915460010125) (lf 819742002056183838) (lf 103915460010125) (lf 103915460010125)) (node (lf 128106595131529) (lf 950352990869733412) (lf 128106595131529) (lf 128106595131529)) (node (lf 13429720636300764741676) (lf 792721505279934484) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 12282159239) (lf 113262784528448) (lf 12282159239) (lf 12282159239)) (node (lf 35737416622097) (lf 94563100786732) (lf 35737416622097) (lf 35737416622097)) (node (lf 679955) (lf 6493920521460625080328) (lf 679955) (lf 679955)) (node (lf 16712130791) (lf 936842191719497770) (lf 16712130791) (lf 16712130791))) (node (node (lf 1351717) (lf 116553870213136) (lf 1351717) (lf 1351717)) (node (lf 12282306713) (lf 900822186498523194) (lf 12282306713) (lf 12282306713)) (node (lf 1007691) (lf 5460875833932270125068) (lf 1007691) (lf 1007691)) (node (lf 3408145) (lf 8781451909986754379812) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1204357) (lf 3178789) (lf 6936741474914936373286) (lf 1204357)) (node (lf 56628540153895) (lf 954846689523630104) (lf 56628540153895) (lf 56628540153895)) (node (lf 105016045559979) (lf 8456339520) (lf 105016045559979) (lf 105016045559979)) (node (lf 6510321749) (lf 8707529812508821061644) (lf 6510321749) (lf 6510321749))) (node (node (lf 900812294652502148) (lf 3490127) (lf 8560145030894435418160) (lf 900812294652502148)) (node (lf 837765199746654346) (lf 100064014286876) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 581699) (lf 1004407179904008204) (lf 581699) (lf 581699)) (node (lf 16040911047) (lf 8781496932788888633356) (lf 16040911047) (lf 16040911047))) (node (node (lf 10035389073414974177288) (lf 13087014928) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 34637770743847) (lf 1116979577463177246) (lf 34637770743847) (lf 34637770743847)) (node (lf 59928820162629) (lf 950362886877184042) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040911023) (lf 9002758786880050085908) (lf 16040911023) (lf 16040911023))) (node (node (lf 14563877001) (lf 13087260768) (lf 14563877001) (lf 14563877001)) (node (lf 32439284424723) (lf 837765192497971246) (lf 32439284424723) (lf 32439284424723)) (node (lf 729159) (lf 7010501413119470108680) (lf 729159) (lf 729159)) (node (lf 16846315707) (lf 855787294031331388) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 2483200005) (lf 3391789) (lf 8560136018197622521894) (lf 2483200005)) (node (lf 1384489) (lf 819738703521300504) (lf 1384489) (lf 1384489)) (node (lf 1548349) (lf 1117002666804510792) (lf 1548349) (lf 1548349)) (node (lf 876645) (lf 6125057699778824273932) (lf 876645) (lf 876645))) (node (node (lf 15944059559947) (lf 3490139) (lf 8560172059089269456956) (lf 15944059559947)) (node (lf 33538393350181) (lf 116553870311452) (lf 33538393350181) (lf 33538393350181)) (node (lf 1026930679425286276) (lf 116009215361044) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 136904835915977) (lf 9003074034455920082956) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 46731190542357) (lf 878304192522305566) (lf 46731190542357) (lf 46731190542357)) (node (lf 105015240155303) (lf 927833887450071080) (lf 105015240155303) (lf 105015240155303)) (node (lf 131405666967751) (lf 1044957720908464176) (lf 131405666967751) (lf 131405666967751)) (node (lf 130857723101360) (lf 8707908119275567382548) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 33537050976269) (lf 8455946256) (lf 33537050976269) (lf 33537050976269)) (node (lf 7852154901) (lf 95665968119854) (lf 7852154901) (lf 7852154901)) (node (lf 2023647) (lf 8707628889501600137224) (lf 2023647) (lf 2023647)) (node (lf 115457101795695841518534718) (lf 6494001601647080685604) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 2617319431) (lf 3408183) (lf 9002803834970951778346) (lf 2617319431)) (node (lf 11879653543) (lf 954846690329395224) (lf 11879653543) (lf 11879653543)) (node (lf 35738356244527) (lf 1117009264277127252) (lf 35738356244527) (lf 35738356244527)) (node (lf 7315726437) (lf 7674593209172499939340) (lf 7315726437) (lf 7315726437))) (node (node (lf 94567463469188) (lf 3228009) (lf 8781713142954398154832) (lf 94567463469188)) (node (lf 103915460059301) (lf 774706001621647390) (lf 103915460059301) (lf 103915460059301)) (node (lf 44535120437257) (lf 116010289201200) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906726091) (lf 6936768483318561112078) (lf 15906726091) (lf 15906726091))) (node (node (lf 3691175955) (lf 107213927465004) (lf 3691175955) (lf 3691175955)) (node (lf 7010555477762724118670) (lf 1116985075021316136) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 53331750395977) (lf 6936606350433440595976) (lf 53331750395977) (lf 53331750395977)) (node (lf 16443662549) (lf 846768000148668454) (lf 16443662549) (lf 16443662549))) (node (node (lf 8191210140627843104918) (lf 95663954444304) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12282388647) (lf 954863183003811894) (lf 12282388647) (lf 12282388647)) (node (lf 14564368585) (lf 7231979435594699227144) (lf 14564368585) (lf 14564368585)) (node (lf 3547567) (lf 8781415881189735350308) (lf 3547567) (lf 3547567)))) (node (node (node (lf 40134926016521) (lf 3547567) (lf 8781713122063677227050) (lf 40134926016521)) (node (lf 8560081976655523119240) (lf 92363272028188) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 69823216672799) (lf 950340894631034892) (lf 69823216672799) (lf 69823216672799)) (node (lf 15906676901) (lf 7010555458514021908492) (lf 15906676901) (lf 15906676901))) (node (node (lf 927828394254614662) (lf 3252619) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 8707709976289488486564) (lf 837756400565698590) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 128107668906121) (lf 950357388916310052) (lf 128107668906121) (lf 128107668906121)) (node (lf 15906726061) (lf 882793497827508244) (lf 15906726061) (lf 15906726061))) (node (node (lf 10330573011789929414664) (lf 13087260736) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 35737416572945) (lf 1116987273641459756) (lf 35737416572945) (lf 35737416572945)) (node (lf 1728659) (lf 8707529810309797806088) (lf 1728659) (lf 1728659)) (node (lf 1117028513516142774) (lf 801737501433020464) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 2751766533) (lf 109956263641104) (lf 2751766533) (lf 2751766533)) (node (lf 12215189656) (lf 927843786276061242) (lf 12215189656) (lf 12215189656)) (node (lf 1827037) (lf 6493893502061884063756) (lf 1827037) (lf 1827037)) (node (lf 3375385) (lf 8560136017098110894116) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1597575) (lf 3326245) (lf 7010555472807673069606) (lf 1597575)) (node (lf 88859811120682653817520134) (lf 711652310450946072) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 138001394393267) (lf 113258154016832) (lf 138001394393267) (lf 138001394393267)) (node (lf 6241820701) (lf 747685508469276684) (lf 6241820701) (lf 6241820701))) (node (node (lf 5033271307) (lf 3391829) (lf 8707908134668730171440) (lf 5033271307)) (node (lf 1053944579064422538) (lf 102263037575196) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 1663171) (lf 1004417075508805644) (lf 1663171) (lf 1663171)) (node (lf 9076870068535266164902) (lf 8560145011103226118156) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 3422724115) (lf 954870333587488792) (lf 3422724115) (lf 3422724115)) (node (lf 61027123585067) (lf 783718698434543656) (lf 61027123585067) (lf 61027123585067)) (node (lf 100344237589254090412032012) (lf 950373881993625642) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040960209) (lf 9002776801278559600660) (lf 16040960209) (lf 16040960209))) (node (node (lf 1946378259) (lf 83569326358544) (lf 1946378259) (lf 1946378259)) (node (lf 133603213631667) (lf 95662612414510) (lf 133603213631667) (lf 133603213631667)) (node (lf 581655) (lf 8781388844198808289288) (lf 581655) (lf 581655)) (node (lf 16846266557) (lf 1062952876890751036) (lf 16846266557) (lf 16846266557)))) (node (node (node (lf 10000343173) (lf 3506479) (lf 8707718977986822127654) (lf 10000343173)) (node (lf 26940786663433) (lf 900803493190172696) (lf 26940786663433) (lf 26940786663433)) (node (lf 4094124077) (lf 116554675683404) (lf 4094124077) (lf 4094124077)) (node (lf 106994141370981130044981282) (lf 6936714439023520940044) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 24740957921293) (lf 3440993) (lf 8707800054874742849596) (lf 24740957921293)) (node (lf 59927477755949) (lf 113256140750876) (lf 59927477755949) (lf 59927477755949)) (node (lf 5302198343) (lf 950352989795991572) (lf 5302198343) (lf 5302198343)) (node (lf 16712016073) (lf 792721504877281294) (lf 16712016073) (lf 16712016073))) (node (node (lf 117108257235091) (lf 954870333990141982) (lf 117108257235091) (lf 117108257235091)) (node (lf 131404458762415) (lf 92367432974376) (lf 131404458762415) (lf 131404458762415)) (node (lf 131405532684431) (lf 950362887414054962) (lf 131405532684431) (lf 131405532684431)) (node (lf 7852679219) (lf 801730904363253796) (lf 7852679219) (lf 7852679219))) (node (node (lf 10478164998020038606860) (lf 86869874556944) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 7852040213) (lf 9150422830154240180278) (lf 7852040213) (lf 7852040213)) (node (lf 2023575) (lf 8560081958509419560968) (lf 2023575) (lf 2023575)) (node (lf 8120967233) (lf 7674593222366639472676) (lf 8120967233) (lf 8120967233)))) (node (node (node (lf 9597689991) (lf 3391803) (lf 7231970447087142141994) (lf 9597689991)) (node (lf 15637749927) (lf 1116976278928293912) (lf 15637749927) (lf 15637749927)) (node (lf 35738356211743) (lf 1004379691844468744) (lf 35738356211743) (lf 35738356211743)) (node (lf 7852630117) (lf 6494019602851450667020) (lf 7852630117) (lf 7852630117))) (node (node (lf 25840603766799) (lf 3178861) (lf 25840603766799) (lf 25840603766799)) (node (lf 130304812884139) (lf 783713200876404766) (lf 130304812884139) (lf 130304812884139)) (node (lf 128106595147973) (lf 104464342736958) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040943787) (lf 7231970431693979353102) (lf 16040943787) (lf 16040943787))) (node (node (lf 10268893331) (lf 107214598045750) (lf 10268893331) (lf 10268893331)) (node (lf 8781505959783715618958) (lf 783720901618548780) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12396576851988690042896) (lf 8707493781512778776584) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16443547861) (lf 1062940782262845478) (lf 16443547861) (lf 16443547861))) (node (node (lf 10805821592) (lf 100062001020944) (lf 10805821592) (lf 10805821592)) (node (lf 12819292311) (lf 1116992771602710582) (lf 12819292311) (lf 12819292311)) (node (lf 14564270233) (lf 8781505937789120135176) (lf 14564270233) (lf 14564270233)) (node (lf 3178765) (lf 7010555471708161441828) (lf 3178765) (lf 3178765)))) (node (node (node (lf 79791760605869319544422404) (lf 3293509) (lf 8707664940288851722288) (lf 79791760605869319544422404)) (node (lf 58827026571307) (lf 92367432777756) (lf 58827026571307) (lf 58827026571307)) (node (lf 105015911243935) (lf 950349690724188172) (lf 105015911243935) (lf 105015911243935)) (node (lf 1892455) (lf 8707655913298387664908) (lf 1892455) (lf 1892455))) (node (node (lf 7600842271574514024582) (lf 3449251) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 8707709976289488437388) (lf 954849988058808350) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8560262138234951729288) (lf 950373881590972452) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1941677) (lf 1071944682177413140) (lf 1941677) (lf 1941677))) (node (node (lf 1261056275853246472) (lf 109964250038344) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 11215908654132681342992) (lf 900814489917128748) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 102762089264516544363790356) (lf 801728703729385480) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16712130805) (lf 936845490254381104) (lf 16712130805) (lf 16712130805))) (node (node (lf 95119098552453) (lf 136347495530512) (lf 95119098552453) (lf 95119098552453)) (node (lf 136351657033880) (lf 102263037886522) (lf 136351657033880) (lf 136351657033880)) (node (lf 1810587) (lf 8707502790911056789516) (lf 1810587) (lf 1810587)) (node (lf 3522841) (lf 7231979450987862016036) (lf 3522841) (lf 3522841)))))) (node (node (node (node (node (lf 155653) (lf 3490077) (lf 8560226089090658467876) (lf 155653)) (node (lf 125355869667493) (lf 116556688949264) (lf 125355869667493) (lf 125355869667493)) (node (lf 33539064487979) (lf 109957605818432) (lf 33539064487979) (lf 33539064487979)) (node (lf 2056403) (lf 6493920523659648335884) (lf 2056403) (lf 2056403))) (node (node (lf 110511187370117) (lf 3342667) (lf 7674692308155511570480) (lf 110511187370117)) (node (lf 90068884532267569981440010) (lf 95661806960668) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 105015575691422) (lf 1004396184787566604) (lf 105015575691422) (lf 105015575691422)) (node (lf 7449927719) (lf 8560090967907697573900) (lf 7449927719) (lf 7449927719))) (node (node (lf 44531361898505) (lf 3359103) (lf 44531361898505) (lf 44531361898505)) (node (lf 61026184060971) (lf 900806795349000222) (lf 61026184060971) (lf 61026184060971)) (node (lf 99740291179273090748661770) (lf 950352991003951142) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13503584176538450182190) (lf 6936714443421567451156) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 88520954912905) (lf 113262784675918) (lf 88520954912905) (lf 88520954912905)) (node (lf 11879686313) (lf 927836089694666796) (lf 11879686313) (lf 11879686313)) (node (lf 134705007206549) (lf 1062937482117349384) (lf 134705007206549) (lf 134705007206549)) (node (lf 1121531563521933528) (lf 855781796473192498) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 1089541) (lf 3326247) (lf 7010564480006927826982) (lf 1089541)) (node (lf 127005875364007) (lf 7822194189957278826520) (lf 127005875364007) (lf 127005875364007)) (node (lf 138001260109995) (lf 8456503360) (lf 138001260109995) (lf 138001260109995)) (node (lf 1040479) (lf 855771899526365196) (lf 1040479) (lf 1040479))) (node (node (lf 13624254603) (lf 3359063) (lf 8707718984583891894322) (lf 13624254603)) (node (lf 59926672416811) (lf 6442975260) (lf 59926672416811) (lf 59926672416811)) (node (lf 97926681115941660810297348) (lf 1071979316256817164) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13282128667113555558440) (lf 8560226075896518934540) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 12013723795) (lf 13086752796) (lf 12013723795) (lf 12013723795)) (node (lf 61027123585039) (lf 819747497601056808) (lf 61027123585039) (lf 61027123585039)) (node (lf 61028331806735) (lf 950362887279837232) (lf 61028331806735) (lf 61028331806735)) (node (lf 15906709713) (lf 8560081965106489327636) (lf 15906709713) (lf 15906709713))) (node (node (lf 3959644171) (lf 100059182235664) (lf 3959644171) (lf 3959644171)) (node (lf 133053122240658) (lf 95665967857710) (lf 133053122240658) (lf 133053122240658)) (node (lf 1777863) (lf 7674593206973476683784) (lf 1777863) (lf 1777863)) (node (lf 137455329968348) (lf 1062953976402378814) (lf 137455329968348) (lf 137455329968348)))) (node (node (node (lf 13221601413) (lf 3227955) (lf 6567833617236861780010) (lf 13221601413)) (node (lf 57727112224777) (lf 83571339952152) (lf 57727112224777) (lf 57727112224777)) (node (lf 35738221912093) (lf 954876377143345230) (lf 35738221912093) (lf 35738221912093)) (node (lf 1925351) (lf 8781388846397831544844) (lf 1925351) (lf 1925351))) (node (node (lf 81000834017446539126980612) (lf 3162467) (lf 7674728344649111994430) (lf 81000834017446539126980612)) (node (lf 59927477723149) (lf 136347495694364) (lf 59927477723149) (lf 59927477723149)) (node (lf 15503843527) (lf 1062965520469164052) (lf 15503843527) (lf 15503843527)) (node (lf 1925227) (lf 6125057700878335901710) (lf 1925227) (lf 1925227))) (node (node (lf 954846693886673028) (lf 107213926957100) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105015105904783) (lf 92365419806760) (lf 105015105904783) (lf 105015105904783)) (node (lf 8781650092016033906830) (lf 1071986468652433516) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2007157) (lf 1044925284241702948) (lf 2007157) (lf 2007157))) (node (node (lf 10551960982613777399830) (lf 92367432777744) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 34638307680295) (lf 100062001102902) (lf 34638307680295) (lf 34638307680295)) (node (lf 8120901717) (lf 8560090965708674318344) (lf 8120901717) (lf 8120901717)) (node (lf 3219847) (lf 6494019616045590200356) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11208351879) (lf 3350935) (lf 7231979454286396899370) (lf 11208351879)) (node (lf 11342749833) (lf 86866519113756) (lf 11342749833) (lf 11342749833)) (node (lf 34638576148511) (lf 950356287525617672) (lf 34638576148511) (lf 34638576148511)) (node (lf 6778560549) (lf 7674611223571009454092) (lf 6778560549) (lf 6778560549))) (node (node (lf 81605370723237347941498886) (lf 3162479) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 103915728511117) (lf 819741997895434270) (lf 103915728511117) (lf 103915728511117)) (node (lf 128107132035269) (lf 129757338665068) (lf 128107132035269) (lf 128107132035269)) (node (lf 59930564993069) (lf 738678309751390228) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 12282159251) (lf 107214866989114) (lf 12282159251) (lf 12282159251)) (node (lf 26941189365777) (lf 837764095133827116) (lf 26941189365777) (lf 26941189365777)) (node (lf 1728595) (lf 7674485120582419595272) (lf 1728595) (lf 1728595)) (node (lf 7986896951) (lf 846770199171924010) (lf 7986896951) (lf 7986896951))) (node (node (lf 319523) (lf 109955995140112) (lf 319523) (lf 319523)) (node (lf 105015642742935) (lf 102261024358458) (lf 105015642742935) (lf 105015642742935)) (node (lf 761883) (lf 8781587002582412951560) (lf 761883) (lf 761883)) (node (lf 3293455) (lf 6936777502612443775012) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440927) (lf 8781695104366632828964) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 756688302966538264) (lf 1368103) (lf 1368103)) (node (lf 94905178124558541550665754) (lf 116553870311488) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2056347) (lf 7231790286609372577804) (lf 2056347) (lf 2056347))) (node (node (lf 900803497552822404) (lf 3359055) (lf 9002857881465015205936) (lf 900803497552822404)) (node (lf 129205167038635) (lf 837769590141796380) (lf 129205167038635) (lf 129205167038635)) (node (lf 4362575921) (lf 950362884863918092) (lf 4362575921) (lf 4362575921)) (node (lf 15638257863) (lf 7674692288364302270476) (lf 15638257863) (lf 15638257863))) (node (node (lf 44533509398541) (lf 13086752784) (lf 44533509398541) (lf 44533509398541)) (node (lf 34637904994319) (lf 954849990877544478) (lf 34637904994319) (lf 34637904994319)) (node (lf 1053955576127045770) (lf 950356289807319082) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040943823) (lf 6567788569145960087572) (lf 16040943823) (lf 16040943823))) (node (node (lf 10805780617) (lf 116556688949315) (lf 10805780617) (lf 10805780617)) (node (lf 7717969971) (lf 94566456492076) (lf 7717969971) (lf 7717969971)) (node (lf 9003002018649834406036) (lf 6493992579054663139336) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2056435) (lf 1062947379332612146) (lf 2056435) (lf 2056435)))) (node (node (node (lf 4630585349) (lf 3244331) (lf 7010609516003201613862) (lf 4630585349)) (node (lf 1035923583082487942) (lf 783709906502271000) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 9224227824150619963546) (lf 109959619117128) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6510288977) (lf 1062937482385784844) (lf 6510288977) (lf 6510288977))) (node (node (lf 13624500363) (lf 3539287) (lf 8707718990081450033212) (lf 13624500363)) (node (lf 33538124898317) (lf 109957605818396) (lf 33538124898317) (lf 33538124898317)) (node (lf 125908377182341) (lf 1004399483456716814) (lf 125908377182341) (lf 125908377182341)) (node (lf 16712016103) (lf 8707908114877520871436) (lf 16712016103) (lf 16712016103))) (node (node (lf 46730922074131) (lf 13087260700) (lf 46730922074131) (lf 46730922074131)) (node (lf 105015240155307) (lf 837761898123837480) (lf 105015240155307) (lf 105015240155307)) (node (lf 100949364644900102929432590) (lf 950367285326413872) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 130857723298000) (lf 7010609506107596963860) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 12550627475) (lf 113254932381712) (lf 12550627475) (lf 12550627475)) (node (lf 7852236851) (lf 954858784957300782) (lf 7852236851) (lf 7852236851)) (node (lf 2023635) (lf 6936741458422261956616) (lf 2023635) (lf 2023635)) (node (lf 1126034063100707004) (lf 1062977066146562152) (lf 1126034063100707004) (lf 1126034063100707004)))) (node (node (node (lf 7231862348606289805445) (lf 3506485) (lf 7674638261661448142890) (lf 7231862348606289805445)) (node (lf 11342766245) (lf 83569326784536) (lf 11342766245) (lf 11342766245)) (node (lf 12685099180) (lf 1117005965742243918) (lf 12685099180) (lf 12685099180)) (node (lf 1990851) (lf 6567788564747913576460) (lf 1990851) (lf 1990851))) (node (node (lf 9463480452) (lf 3342691) (lf 8560226103384309628990) (lf 9463480452)) (node (lf 103915728511147) (lf 756691603112132638) (lf 103915728511147) (lf 103915728511147)) (node (lf 1646665) (lf 122606687879206) (lf 1646665) (lf 1646665)) (node (lf 7449960491) (lf 6936723447322287325198) (lf 7449960491) (lf 7449960491))) (node (node (lf 2080579607) (lf 94564442800163) (lf 2080579607) (lf 2080579607)) (node (lf 131404458746023) (lf 954855488435683368) (lf 131404458746023) (lf 131404458746023)) (node (lf 53331750412361) (lf 6051162634893771505672) (lf 53331750412361) (lf 53331750412361)) (node (lf 13724918087124272316500) (lf 765703206855852070) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 105014166282383) (lf 1116987273641295888) (lf 105014166282383) (lf 105014166282383)) (node (lf 11437512780695877238806) (lf 100062001201206) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6510288921) (lf 8560136001704948105224) (lf 6510288921) (lf 6510288921)) (node (lf 3326211) (lf 7674611236765148987428) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1122313) (lf 3473729) (lf 8707800044979138199594) (lf 1122313)) (node (lf 15637815465) (lf 86869874556956) (lf 15637815465) (lf 15637815465)) (node (lf 69823216705567) (lf 950373879711924232) (lf 69823216705567) (lf 69823216705567)) (node (lf 15638241445) (lf 9002776796880513089548) (lf 15638241445) (lf 15638241445))) (node (node (lf 113810124955783) (lf 3342703) (lf 113810124955783) (lf 113810124955783)) (node (lf 130304812884133) (lf 837756396404949022) (lf 130304812884133) (lf 130304812884133)) (node (lf 128107668971721) (lf 1004396186398179364) (lf 128107668971721) (lf 128107668971721)) (node (lf 13429720636300764741676) (lf 801728704534691860) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 6715326495144419672198) (lf 116561319460928) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 35737416605737) (lf 927836086473326636) (lf 35737416605737) (lf 35737416605737)) (node (lf 1745107) (lf 6936642379230459625480) (lf 1745107) (lf 1745107)) (node (lf 16712130743) (lf 1044928582776586282) (lf 16712130743) (lf 16712130743))) (node (node (lf 3020234789) (lf 6442975248) (lf 3020234789) (lf 3020234789)) (node (lf 16711606441) (lf 900822188511789114) (lf 16711606441) (lf 16711606441)) (node (lf 614427) (lf 720654015100207116) (lf 614427) (lf 614427)) (node (lf 3457297) (lf 7010609514903689986084) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1597573) (lf 3195173) (lf 8707628905994274553894) (lf 1597573)) (node (lf 88858040197222780681601030) (lf 83569326391320) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 138001528627387) (lf 954876376337989696) (lf 138001528627387) (lf 138001528627387)) (node (lf 6510321741) (lf 8781316788803793485836) (lf 6510321741) (lf 6510321741))) (node (node (lf 1138699) (lf 3244369) (lf 8707718983484380266544) (lf 1138699)) (node (lf 1053944579064430763) (lf 102258876825628) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 614467) (lf 950367282910494732) (lf 614467) (lf 614467)) (node (lf 16040911015) (lf 9002857861673805905932) (lf 16040911015) (lf 16040911015))) (node (node (lf 10035389090457605750796) (lf 13087260688) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 25841409253391) (lf 774711499179786280) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535388872717) (lf 1004406082405629994) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040714415) (lf 6494019607249497178132) (lf 16040714415) (lf 16040714415))) (node (node (lf 7969714099905612644488) (lf 136352529105016) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 63225610002451) (lf 837765194645454894) (lf 63225610002451) (lf 63225610002451)) (node (lf 974937) (lf 7674584199774221926408) (lf 974937) (lf 974937)) (node (lf 16846250171) (lf 882808891795603516) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 4630683653) (lf 3457325) (lf 8707709970787567370278) (lf 4630683653)) (node (lf 26940786663461) (lf 837753097870065688) (lf 26940786663461) (lf 26940786663461)) (node (lf 4362575931) (lf 109959619280968) (lf 4362575931) (lf 4362575931)) (node (lf 827459) (lf 6272631652368769122316) (lf 827459) (lf 827459))) (node (node (lf 42332338626571) (lf 3318163) (lf 8707746011679214305340) (lf 42332338626571)) (node (lf 26941055082509) (lf 6443073564) (lf 26941055082509) (lf 26941055082509)) (node (lf 8412670170696942895236) (lf 87970863112212) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16712016101) (lf 720657313769357326) (lf 16712016101) (lf 16712016101))) (node (node (lf 5704458261) (lf 107212987432990) (lf 5704458261) (lf 5704458261)) (node (lf 97318524477583) (lf 954855485616947240) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912858267791) (lf 1062965522348212272) (lf 114912858267791) (lf 114912858267791)) (node (lf 130857454665904) (lf 747687708834709540) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 10478020865789331144716) (lf 774706000279355408) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4093943829) (lf 1116988373556199470) (lf 4093943829) (lf 4093943829)) (node (lf 1826967) (lf 6936768480020026228744) (lf 1826967) (lf 1826967)) (node (lf 8523817057) (lf 6567788577942053109796) (lf 8523817057) (lf 8523817057)))) (node (node (node (lf 4764803079) (lf 3424567) (lf 6936777505910978658346) (lf 4764803079)) (node (lf 97318121824393) (lf 954846692342661144) (lf 97318121824393) (lf 97318121824393)) (node (lf 35738356244511) (lf 136347898544224) (lf 35738356244511) (lf 35738356244511)) (node (lf 7852597349) (lf 8707610877302113878028) (lf 7852597349) (lf 7852597349))) (node (node (lf 11543879812) (lf 3260777) (lf 11543879812) (lf 11543879812)) (node (lf 95119232770189) (lf 774706003769131038) (lf 95119232770189) (lf 95119232770189)) (node (lf 57729259970569) (lf 122607358967856) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906726059) (lf 7010555459613533536270) (lf 15906726059) (lf 15906726059))) (node (node (lf 2080563207) (lf 107214061174830) (lf 2080563207) (lf 2080563207)) (node (lf 8781505959783715651750) (lf 783720897457799212) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 44535388905489) (lf 7010393326728413020168) (lf 44535388905489) (lf 44535388905489)) (node (lf 16712114405) (lf 855775199403425830) (lf 16712114405) (lf 16712114405))) (node (node (lf 8191210140627843104910) (lf 95665967710224) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12282388631) (lf 954863185017077814) (lf 12282388631) (lf 12282388631)) (node (lf 16711885013) (lf 7674701293364533772296) (lf 16711885013) (lf 16711885013)) (node (lf 3178761) (lf 9002776810074652622884) (lf 3178761) (lf 3178761)))) (node (node (node (lf 40134926082057) (lf 3178821) (lf 9003074050948594499626) (lf 40134926082057)) (node (lf 1400875) (lf 900812289282998300) (lf 1400875) (lf 1400875)) (node (lf 69823216607263) (lf 1004384090159480844) (lf 69823216607263) (lf 69823216607263)) (node (lf 16443547845) (lf 7231916387398939181068) (lf 16443547845) (lf 16443547845))) (node (node (lf 927837190347636870) (lf 3375481) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 8707655931444491223180) (lf 900806791725056030) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8560262142083443769540) (lf 950362886474530852) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906726061) (lf 936836693356052500) (lf 15906726061) (lf 15906726061))) (node (node (lf 1261056275853262868) (lf 109964249628744) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 91880723694654925561987088) (lf 94566456229932) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1744981) (lf 738678308946083848) (lf 1744981) (lf 1744981)) (node (lf 2039929) (lf 846773497706807344) (lf 2039929) (lf 2039929))) (node (node (lf 6778331173) (lf 109957605818384) (lf 6778331173) (lf 6778331173)) (node (lf 16644489384) (lf 954865382027067450) (lf 16644489384) (lf 16644489384)) (node (lf 1810643) (lf 6567680478356856487948) (lf 1810643) (lf 1810643)) (node (lf 3408153) (lf 8707709969688055742500) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1204363) (lf 3162407) (lf 8560081975002093977638) (lf 1204363)) (node (lf 88859811120685952352403462) (lf 711652312464211992) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 103916399583387) (lf 116554675683392) (lf 103916399583387) (lf 103916399583387)) (node (lf 6241755165) (lf 765699906978791436) (lf 6241755165) (lf 6241755165))) (node (node (lf 2885804043) (lf 3424597) (lf 9003074054247129382960) (lf 2885804043)) (node (lf 1417261) (lf 109955995140124) (lf 1417261) (lf 1417261)) (node (lf 1613893) (lf 1044951121422778380) (lf 1613893) (lf 1613893)) (node (lf 1908841) (lf 8707718963693170966540) (lf 1908841) (lf 1908841))) (node (node (lf 82814444134824463330082835) (lf 107212585041944) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 61026049810447) (lf 783718699239850024) (lf 61026049810447) (lf 61026049810447)) (node (lf 100344827939109294114947084) (lf 1044951123436044330) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040960177) (lf 6567833605142233874452) (lf 16040960177) (lf 16040960177))) (node (node (lf 1946378251) (lf 83571339624464) (lf 1946378251) (lf 1946378251)) (node (lf 133602945163411) (lf 927837185984954414) (lf 133602945163411) (lf 133602945163411)) (node (lf 974871) (lf 6494001586253917896712) (lf 974871) (lf 974871)) (node (lf 16443613405) (lf 1071960076145508412) (lf 16443613405) (lf 16443613405)))) (node (node (node (lf 11074084997) (lf 3178801) (lf 9002866883166711824422) (lf 11074084997)) (node (lf 57727649128487) (lf 83567984508952) (lf 57727649128487) (lf 57727649128487)) (node (lf 4094124061) (lf 116556688949324) (lf 4094124061) (lf 4094124061)) (node (lf 1892581) (lf 7010501415318493364236) (lf 1892581) (lf 1892581))) (node (node (lf 42333143965709) (lf 3473761) (lf 8781587031169715273788) (lf 42333143965709)) (node (lf 59926672416781) (lf 1117005965339246620) (lf 59926672416781) (lf 59926672416781)) (node (lf 98531217785703672605851654) (lf 950356288330924052) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16712016041) (lf 801728704132038670) (lf 16712016041) (lf 16712016041))) (node (node (lf 117108257235077) (lf 86867861331998) (lf 117108257235077) (lf 117108257235077)) (node (lf 131403519221903) (lf 7822320299542938452008) (lf 131403519221903) (lf 131403519221903)) (node (lf 8781650092566125297862) (lf 1004407183125233724) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16443662515) (lf 846766900637040676) (lf 16443662515) (lf 16443662515))) (node (node (lf 85837127663780156267462668) (lf 774711497837576208) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1387141673934684180) (lf 837769594705231926) (lf 1387141673934684180) (lf 1387141673934684180)) (node (lf 9076798002143725928598) (lf 8707655911099364409352) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 211114286383168) (lf 8560036937906308562980) (lf 211114286383168) (lf 211114286383168)))) (node (node (node (lf 10134560903) (lf 3440955) (lf 7674692304856976687146) (lf 10134560903)) (node (lf 128104447402121) (lf 756691601501437980) (lf 128104447402121) (lf 128104447402121)) (node (lf 69823350956087) (lf 116009215262728) (lf 69823350956087) (lf 69823350956087)) (node (lf 7315693637) (lf 6567806579146423091212) (lf 7315693637) (lf 7315693637))) (node (node (lf 43432789811215) (lf 3195245) (lf 43432789811215) (lf 43432789811215)) (node (lf 130303739125901) (lf 7379481342685233922078) (lf 130303739125901) (lf 130303739125901)) (node (lf 128107132035271) (lf 116011228725310) (lf 128107132035271) (lf 128107132035271)) (node (lf 16846250155) (lf 7674692289463813898254) (lf 16846250155) (lf 16846250155))) (node (node (lf 10671562903) (lf 107214598307894) (lf 10671562903) (lf 10671562903)) (node (lf 8781505959233624260750) (lf 819749694476828716) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12396644407632502259728) (lf 8781280757807751200776) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1117027414004498644) (lf 1071947981517602854) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1319070) (lf 100064014286864) (lf 1319070) (lf 1319070)) (node (lf 16577454263) (lf 900822184887844922) (lf 16577454263) (lf 16577454263)) (node (lf 16711884953) (lf 9002866866674037407752) (lf 16711884953) (lf 16711884953)) (node (lf 3244301) (lf 7674638258362913259556) (lf 3244301) (lf 3244301)))) (node (node (node (lf 79791760605869320014209030) (lf 3342661) (lf 8781451916583824146480) (lf 79791760605869320014209030)) (node (lf 90067113590792198824411146) (lf 94562295316508) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 105015642808479) (lf 1004392886252634124) (lf 105015642808479) (lf 105015642808479)) (node (lf 7449944167) (lf 8781442889593360089100) (lf 7449944167) (lf 7449944167))) (node (node (lf 9346855575561) (lf 3473785) (lf 9346855575561) (lf 9346855575561)) (node (lf 1433647) (lf 86867861569566) (lf 1433647) (lf 1433647)) (node (lf 8560262142083443769480) (lf 1044957720103157796) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906676909) (lf 1098966279941685268) (lf 15906676909) (lf 15906676909))) (node (node (lf 10268893333) (lf 113262784528460) (lf 10268893333) (lf 10268893333)) (node (lf 11215908654132681310224) (lf 900814491930394668) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 102762974726248130400632852) (lf 846764700003172360) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16712130793) (lf 1044931881311469616) (lf 16712130793) (lf 16712130793))) (node (node (lf 125905692598437) (lf 8456339472) (lf 125905692598437) (lf 125905692598437)) (node (lf 16644374680) (lf 1116994970625966138) (lf 16644374680) (lf 16644374680)) (node (lf 1827019) (lf 720657313635139596) (lf 1827019) (lf 1827019)) (node (lf 3375389) (lf 7674701308757696561188) (lf 3375389) (lf 3375389)))))) (node (node (node (node (node (lf 90119) (lf 3522845) (lf 8707800041680603316260) (lf 90119)) (node (lf 1026915284316102788) (lf 136347495694352) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 34638576115755) (lf 1117002666804314176) (lf 34638576115755) (lf 34638576115755)) (node (lf 1728667) (lf 6567707499954620760076) (lf 1728667) (lf 1728667))) (node (node (lf 110512261111941) (lf 3391821) (lf 8560136023695180660784) (lf 110512261111941)) (node (lf 102816082665643) (lf 95662612267036) (lf 102816082665643) (lf 102816082665643)) (node (lf 35738356260913) (lf 950356287794053132) (lf 35738356260913) (lf 35738356260913)) (node (lf 6912794663) (lf 8707664920497642422284) (lf 6912794663) (lf 6912794663))) (node (node (lf 44533509398543) (lf 3383707) (lf 44533509398543) (lf 44533509398543)) (node (lf 34637904994343) (lf 86867861667870) (lf 34637904994343) (lf 34637904994343)) (node (lf 15772278987) (lf 1004399485067329574) (lf 15772278987) (lf 15772278987)) (node (lf 13503516619794991923246) (lf 7010501419716539875348) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10805780629) (lf 113262784921678) (lf 10805780629) (lf 10805780629)) (node (lf 97318457409704) (lf 954857685445673004) (lf 97318457409704) (lf 97318457409704)) (node (lf 134704470204565) (lf 1098966279136378888) (lf 134704470204565) (lf 134704470204565)) (node (lf 2056315) (lf 882803394237464626) (lf 2056315) (lf 2056315)))) (node (node (node (lf 872488965) (lf 3457321) (lf 8560090982201348735014) (lf 872488965)) (node (lf 127005875298439) (lf 774702705234247704) (lf 127005875298439) (lf 127005875298439)) (node (lf 7010609527555859234970) (lf 136347898544192) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 778271) (lf 882793497290637324) (lf 778271) (lf 778271))) (node (node (lf 11476787339) (lf 3424599) (lf 9002866889763781591090) (lf 11476787339)) (node (lf 33538124898341) (lf 136347495432220) (lf 33538124898341) (lf 33538124898341)) (node (lf 97926681115943859833552900) (lf 122606285078542) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 108807751456828358694338600) (lf 8707800028486463782924) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 12013756563) (lf 13086851100) (lf 12013756563) (lf 12013756563)) (node (lf 91276186993368266130636814) (lf 819747499614322728) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 61028197556239) (lf 1004406082808283184) (lf 61028197556239) (lf 61028197556239)) (node (lf 15906709681) (lf 8707655917696434176020) (lf 15906709681) (lf 15906709681))) (node (node (lf 10671579283) (lf 102258473926672) (lf 10671579283) (lf 10671579283)) (node (lf 133053390676114) (lf 900815591442022446) (lf 133053390676114) (lf 133053390676114)) (node (lf 2023641) (lf 8560036922513145774088) (lf 2023641) (lf 2023641)) (node (lf 137455329968316) (lf 1071961175657136190) (lf 137455329968316) (lf 137455329968316)))) (node (node (node (lf 11074183301) (lf 3375413) (lf 6936768498711723900970) (lf 11074183301)) (node (lf 57727649128457) (lf 900803494800850968) (lf 57727649128457) (lf 57727649128457)) (node (lf 4094009373) (lf 954876379156611150) (lf 4094009373) (lf 4094009373)) (node (lf 1990887) (lf 9002749775282748817420) (lf 1990887) (lf 1990887))) (node (node (lf 81000834017453136196747268) (lf 3195235) (lf 8560172060188781084734) (lf 81000834017453136196747268)) (node (lf 90671650296583557193433100) (lf 8456503324) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 13893165191) (lf 116009483894820) (lf 13893165191) (lf 13893165191)) (node (lf 7449976939) (lf 6936714440123032567822) (lf 7449976939) (lf 7449976939))) (node (node (lf 116558232961156) (lf 94563100622883) (lf 116558232961156) (lf 116558232961156)) (node (lf 131404458746027) (lf 92367433072680) (lf 131404458746027) (lf 131404458746027)) (node (lf 1712209) (lf 5239505895649074839560) (lf 1712209) (lf 1712209)) (node (lf 7852679253) (lf 1062939682751217700) (lf 7852679253) (lf 7852679253))) (node (node (lf 10551960982613777399822) (lf 94562295316496) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 11437260579116744491030) (lf 1116992771199598646) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 5973385241) (lf 7010609499510527197192) (lf 5973385241) (lf 5973385241)) (node (lf 3252619) (lf 6567806592340562624548) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13355835527) (lf 3375425) (lf 8560145027595900534826) (lf 13355835527)) (node (lf 15637749925) (lf 954849988058529820) (lf 15637749925) (lf 15637749925)) (node (lf 69823216705591) (lf 1004399483054063624) (lf 69823216705591) (lf 69823216705591)) (node (lf 15906709733) (lf 8560054939110678544396) (lf 15906709733) (lf 15906709733))) (node (node (lf 96217938911371) (lf 3211631) (lf 96217938911371) (lf 96217938911371)) (node (lf 130304812916909) (lf 819742000042917918) (lf 130304812916909) (lf 130304812916909)) (node (lf 114912455598217) (lf 134155385176180) (lf 114912455598217) (lf 114912455598217)) (node (lf 1639370194860933196) (lf 747685509006147604) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 10671546503) (lf 109964249595968) (lf 10671546503) (lf 10671546503)) (node (lf 35737416622121) (lf 837764097147093036) (lf 35737416622121) (lf 35737416622121)) (node (lf 696403) (lf 720657313366704136) (lf 696403) (lf 696403)) (node (lf 8523800631) (lf 855777398426681386) (lf 8523800631) (lf 8523800631))) (node (node (lf 352291) (lf 5100797968) (lf 352291) (lf 352291)) (node (lf 135802505322663) (lf 1116994970222854202) (lf 135802505322663) (lf 135802505322663)) (node (lf 778267) (lf 9002947931467330224136) (lf 778267) (lf 778267)) (node (lf 3326223) (lf 7010564478907416199204) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1106053) (lf 3473695) (lf 8781713118765142343716) (lf 1106053)) (node (lf 30239724216359) (lf 83567178907672) (lf 30239724216359) (lf 30239724216359)) (node (lf 94905178124558541550600218) (lf 6443073600) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9224371956932425629850) (lf 7674512144379207122956) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 900812293645844612) (lf 3440975) (lf 7231979457584931782704) (lf 900812293645844612)) (node (lf 102816082649227) (lf 100059853537308) (lf 102816082649227) (lf 102816082649227)) (node (lf 1441187619047702576) (lf 1004406080392364044) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15638257831) (lf 8560136003903971360780) (lf 15638257831) (lf 15638257831))) (node (node (lf 44533509398537) (lf 6442737680) (lf 44533509398537) (lf 44533509398537)) (node (lf 61027123601455) (lf 1116979577060327454) (lf 61027123601455) (lf 61027123601455)) (node (lf 59928551710789) (lf 1004399485335765034) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040943791) (lf 6936723450620822208532) (lf 16040943791) (lf 16040943791))) (node (node (lf 119307817394313) (lf 116561319805012) (lf 119307817394313) (lf 119307817394313)) (node (lf 3959840787) (lf 1116987274044571692) (lf 3959840787) (lf 3959840787)) (node (lf 9003002017000365523092) (lf 6567779555349635563528) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056427) (lf 1071954578587369522) (lf 2056427) (lf 2056427)))) (node (node (node (lf 2483134469) (lf 3309867) (lf 7231970444888118886438) (lf 2483134469)) (node (lf 1035927981128999046) (lf 819738699360550936) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 9224218816401005428890) (lf 954873078608461896) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 12986944728738600517712) (lf 1071944681640542220) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 7453250302387237781643) (lf 3359067) (lf 8781505966376422457404) (lf 7453250302387237781643)) (node (lf 59927477723179) (lf 1117002666804314140) (lf 59927477723179) (lf 59927477723179)) (node (lf 1026937276696404162) (lf 1004407180038225934) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15638257865) (lf 9003056020057410568204) (lf 15638257865) (lf 15638257865))) (node (node (lf 1946329107) (lf 878296495940796446) (lf 1946329107) (lf 1946329107)) (node (lf 97318524510351) (lf 900812289283194920) (lf 97318524510351) (lf 97318524510351)) (node (lf 100949364644899552838074382) (lf 1004410480854859824) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 130857723297968) (lf 7674701299961603538964) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 12550627467) (lf 6442680336) (lf 12550627467) (lf 12550627467)) (node (lf 3422855189) (lf 954858786970566702) (lf 3422855189) (lf 3422855189)) (node (lf 1728663) (lf 7010528434717234380808) (lf 1728663) (lf 1728663)) (node (lf 134156258083004) (lf 1099008062188847212) (lf 134156258083004) (lf 134156258083004)))) (node (node (node (lf 1105927) (lf 3522869) (lf 8560081977201117233194) (lf 1105927)) (node (lf 92919941079177) (lf 83571340050456) (lf 92919941079177) (lf 92919941079177)) (node (lf 1564735) (lf 1117009263874277460) (lf 1564735) (lf 1564735)) (node (lf 1089999768121016514) (lf 6936723446222775697420) (lf 1089999768121016514) (lf 1089999768121016514))) (node (node (lf 94567463469188) (lf 3178857) (lf 9002947961154144174142) (lf 94567463469188)) (node (lf 97318390292621) (lf 756691605259616286) (lf 97318390292621) (lf 97318390292621)) (node (lf 48933703852101) (lf 116009886548010) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040960235) (lf 6936741461720796839950) (lf 16040960235) (lf 16040960235))) (node (node (lf 1677910023) (lf 94564442988588) (lf 1677910023) (lf 1677910023)) (node (lf 131403384938639) (lf 1116985074618466344) (lf 131403384938639) (lf 131403384938639)) (node (lf 44535523123217) (lf 6272523563778688778248) (lf 44535523123217) (lf 44535523123217)) (node (lf 16712114419) (lf 792724804620124198) (lf 16712114419) (lf 16712114419))) (node (node (lf 105014032031887) (lf 94566456066064) (lf 105014032031887) (lf 105014032031887)) (node (lf 11437512784544503480342) (lf 100064014467126) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 5973286937) (lf 8707709954294892953608) (lf 5973286937) (lf 5973286937)) (node (lf 3350935) (lf 8560054952304818077732) (lf 3350935) (lf 3350935)))) (node (node (node (lf 22541666230281) (lf 3506497) (lf 8781587021274110623786) (lf 22541666230281)) (node (lf 128104984289417) (lf 783718697226534940) (lf 128104984289417) (lf 128104984289417)) (node (lf 34638307647519) (lf 1004417075240370184) (lf 34638307647519) (lf 34638307647519)) (node (lf 16443613413) (lf 6567833600744187363340) (lf 16443613413) (lf 16443613413))) (node (node (lf 113811198828687) (lf 3482023) (lf 113811198828687) (lf 113811198828687)) (node (lf 130303739076749) (lf 837756398552432670) (lf 130303739076749) (lf 130303739076749)) (node (lf 119311039013001) (lf 950356289404665892) (lf 119311039013001) (lf 119311039013001)) (node (lf 1639370194458083372) (lf 846764700808478740) (lf 1639370194458083372) (lf 1639370194458083372))) (node (node (lf 1253401) (lf 13087014976) (lf 1253401) (lf 1253401)) (node (lf 26941055115281) (lf 954857684640202796) (lf 26941055115281) (lf 26941055115281)) (node (lf 1728707) (lf 7010429355525432049672) (lf 1728707) (lf 1728707)) (node (lf 16577880247) (lf 1062942981286101034) (lf 16577880247) (lf 16577880247))) (node (node (lf 24741763391493) (lf 136347495432208) (lf 24741763391493) (lf 24741763391493)) (node (lf 16711606425) (lf 102261024456762) (lf 16711606425) (lf 16711606425)) (node (lf 1007643) (lf 6051171644292049518604) (lf 1007643) (lf 1007643)) (node (lf 3522833) (lf 7231970443788607258660) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1138823) (lf 3227941) (lf 6567833615037838524454) (lf 1138823)) (node (lf 88859811120685952419553314) (lf 83571339657240) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 103916399648939) (lf 113256140750912) (lf 103916399648939) (lf 103916399648939)) (node (lf 6510321693) (lf 9002677717688710758412) (lf 6510321693) (lf 6510321693))) (node (node (lf 1006739467) (lf 3293521) (lf 9002866888664269963312) (lf 1006739467)) (node (lf 1053937981860438154) (lf 102261024309276) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1614019) (lf 1004410478438940684) (lf 1614019) (lf 1614019)) (node (lf 16577781927) (lf 7231979437793722482700) (lf 16577781927) (lf 16577781927))) (node (node (lf 10035389090457605750792) (lf 107212584484888) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 61026049810471) (lf 774711501327269928) (lf 61026049810471) (lf 61026049810471)) (node (lf 59928820162573) (lf 950363986388828202) (lf 59928820162573) (lf 59928820162573)) (node (lf 1076488969238724782) (lf 6567806583544469602324) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1269787) (lf 83564762955792) (lf 1269787) (lf 1269787)) (node (lf 92487031319406406267060242) (lf 837765196658720814) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 729111) (lf 8560027915313891016712) (lf 729111) (lf 729111)) (node (lf 16846332141) (lf 936852087324147772) (lf 16846332141) (lf 16846332141)))) (node (node (node (lf 4630814725) (lf 3359023) (lf 8781496947082539794470) (lf 4630814725)) (node (lf 22542605918217) (lf 837753100017549336) (lf 22542605918217) (lf 22542605918217)) (node (lf 35738222026797) (lf 1117002667207360584) (lf 35738222026797) (lf 35738222026797)) (node (lf 876647) (lf 6493992581253686394892) (lf 876647) (lf 876647))) (node (node (lf 42333143932939) (lf 3375457) (lf 8781532987974186729532) (lf 42333143932939)) (node (lf 59926672416805) (lf 136347495530524) (lf 59926672416805) (lf 59926672416805)) (node (lf 1026937276495052932) (lf 122606285127700) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15638241481) (lf 8781316789903305113614) (lf 15638241481) (lf 15638241481))) (node (node (lf 1946329093) (lf 900827138461597726) (lf 1946329093) (lf 1946329093)) (node (lf 131403519221927) (lf 92365419708456) (lf 131403519221927) (lf 131403519221927)) (node (lf 131405666967695) (lf 1062972119417978928) (lf 131405666967695) (lf 131405666967695)) (node (lf 129757943038128) (lf 765702107344224292) (lf 129757943038128) (lf 129757943038128))) (node (node (lf 10478164980977407000588) (lf 86865713807376) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 7852236837) (lf 837769590544482358) (lf 7852236837) (lf 7852236837)) (node (lf 2023623) (lf 7010555456314998652936) (lf 2023623) (lf 2023623)) (node (lf 8523817025) (lf 6936723459416915230756) (lf 8523817025) (lf 8523817025)))) (node (node (node (lf 2617368583) (lf 3506487) (lf 8707664936990316838954) (lf 2617368583)) (node (lf 128104984289447) (lf 1116976278525444120) (lf 128104984289447) (lf 128104984289447)) (node (lf 69823350956091) (lf 116009886015530) (lf 69823350956091) (lf 69823350956091)) (node (lf 7047258181) (lf 8781397853597086302220) (lf 7047258181) (lf 7047258181))) (node (node (lf 1171471) (lf 3309929) (lf 1171471) (lf 1171471)) (node (lf 130303739125925) (lf 774706005782396958) (lf 130303739125925) (lf 130303739125925)) (node (lf 57729796874249) (lf 116010423418930) (lf 57729796874249) (lf 57729796874249)) (node (lf 16846282987) (lf 7674638246268285353998) (lf 16846282987) (lf 16846282987))) (node (node (lf 3691241495) (lf 107214061436974) (lf 3691241495) (lf 3691241495)) (node (lf 8781442908838841073806) (lf 783720898263105580) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 53331750395921) (lf 7674476113383164837896) (lf 53331750395921) (lf 53331750395921)) (node (lf 16712114389) (lf 882796797167697958) (lf 16712114389) (lf 16712114389))) (node (node (lf 8191210140627843072142) (lf 837769590141796368) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 16577388723) (lf 1116992771199860790) (lf 16577388723) (lf 16577388723)) (node (lf 14564368537) (lf 8560145008904202862600) (lf 14564368537) (lf 14564368537)) (node (lf 3293449) (lf 6567833613938326896676) (lf 3293449) (lf 3293449)))) (node (node (node (lf 79790579942186610048679940) (lf 3195205) (lf 6936777509209513541680) (lf 79790579942186610048679940)) (node (lf 32438747504683) (lf 954855485616750620) (lf 32438747504683) (lf 32438747504683)) (node (lf 105015911309487) (lf 116009215295500) (lf 105015911309487) (lf 105015911309487)) (node (lf 16443547813) (lf 7674638245168773726220) (lf 16443547813) (lf 16443547813))) (node (node (lf 927837191354310794) (lf 3408249) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 8707709976289488486540) (lf 86866519392286) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7969930299079227113608) (lf 1004406082002976804) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1941733) (lf 1044923084413141012) (lf 1941733) (lf 1941733))) (node (node (lf 10330573011789929414664) (lf 927851487487967304) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 11215908654132681343016) (lf 900814488574951468) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 64327135043605) (lf 765699906710355976) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121131113) (lf 855780696961564720) (lf 8121131113) (lf 8121131113))) (node (node (lf 6778363941) (lf 109959619084304) (lf 6778363941) (lf 6778363941)) (node (lf 16644489368) (lf 954865384040333370) (lf 16644489368) (lf 16644489368)) (node (lf 1810635) (lf 6936615359831718608908) (lf 1810635) (lf 1810635)) (node (lf 3424537) (lf 8781496945983028166692) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1597579) (lf 3211559) (lf 8707655927592038826022) (lf 1597579)) (node (lf 100617059377319) (lf 756688304577249304) (lf 100617059377319) (lf 100617059377319)) (node (lf 138001394393259) (lf 1117009263874179136) (lf 138001394393259) (lf 138001394393259)) (node (lf 1810645) (lf 792721504743063564) (lf 1810645) (lf 1810645))) (node (node (lf 9597722763) (lf 3473749) (lf 7010609522600271380530) (lf 9597722763)) (node (lf 26941055131685) (lf 5100797980) (lf 26941055131685) (lf 26941055131685)) (node (lf 46734412161093) (lf 1044957718492545036) (lf 46734412161093) (lf 46734412161093)) (node (lf 66527500509225) (lf 9002866868873060663308) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 10134659219) (lf 107212585287704) (lf 10134659219) (lf 10134659219)) (node (lf 34637770711055) (lf 783718700582027304) (lf 34637770711055) (lf 34637770711055)) (node (lf 100344827939107644646129676) (lf 1062965521945559082) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040927441) (lf 6936768486617095995412) (lf 16040927441) (lf 16040927441))) (node (node (lf 3959660571) (lf 86863432089616) (lf 3959660571) (lf 3959660571)) (node (lf 133603213598867) (lf 954858784151830574) (lf 133603213598867) (lf 133603213598867)) (node (lf 103367511432038938879508502) (lf 6567788562548890320904) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16443613373) (lf 1098981673909780540) (lf 16443613373) (lf 16443613373)))) (node (node (node (lf 13221568645) (lf 3211569) (lf 8560226090190170095654) (lf 13221568645)) (node (lf 57727112241161) (lf 954846689523925016) (lf 57727112241161) (lf 57727112241161)) (node (lf 33539064438813) (lf 136347495694412) (lf 33539064438813) (lf 33539064438813)) (node (lf 1925349) (lf 7674584201973245181964) (lf 1925349) (lf 1925349))) (node (node (lf 42334217707533) (lf 3490145) (lf 8707908141265799938108) (lf 42334217707533)) (node (lf 33538124849165) (lf 113258154016796) (lf 33538124849165) (lf 33538124849165)) (node (lf 13893181639) (lf 1004399483859370004) (lf 13893181639) (lf 13893181639)) (node (lf 15638012073) (lf 846764700405825550) (lf 15638012073) (lf 15638012073))) (node (node (lf 83572884127876) (lf 107212987695134) (lf 83572884127876) (lf 83572884127876)) (node (lf 105015105904807) (lf 900812290893873192) (lf 105015105904807) (lf 105015105904807)) (node (lf 8191291231262545068174) (lf 1062965523153518652) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16577880243) (lf 855774099891798052) (lf 16577880243) (lf 16577880243))) (node (node (lf 10478164998020038557708) (lf 92363272028176) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 1387172460931465236) (lf 900819985864589366) (lf 1387172460931465236) (lf 1387172460931465236)) (node (lf 1777753) (lf 6936777487219280986120) (lf 1777753) (lf 1777753)) (node (lf 3162371) (lf 8707610890496253411364) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11208302727) (lf 3506491) (lf 8560136020396645777450) (lf 11208302727)) (node (lf 11879653541) (lf 783713199668314140) (lf 11879653541) (lf 11879653541)) (node (lf 35738356146207) (lf 1004392885984198664) (lf 35738356146207) (lf 35738356146207)) (node (lf 7315693605) (lf 6936741460621285212172) (lf 7315693605) (lf 7315693605))) (node (node (lf 43433863553039) (lf 3244397) (lf 43433863553039) (lf 43433863553039)) (node (lf 103915728511141) (lf 783713203023888414) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912455614601) (lf 122608298491966) (lf 114912455614601) (lf 114912455614601)) (node (lf 15772246187) (lf 8560136005003482988558) (lf 15772246187) (lf 15772246187))) (node (node (lf 10268893319) (lf 107214598553654) (lf 10268893319) (lf 10268893319)) (node (lf 1450033) (lf 819749696624312364) (lf 1450033) (lf 1450033)) (node (lf 12396644407632368042000) (lf 720654014831771656) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2023543) (lf 1098969579281874982) (lf 2023543) (lf 2023543))) (node (node (lf 10805821592) (lf 102258876825616) (lf 10805821592) (lf 10805821592)) (node (lf 12282290327) (lf 102259682181178) (lf 12282290327) (lf 12282290327)) (node (lf 1117012018828214424) (lf 7674728314962298044424) (lf 1117012018828214424) (lf 1117012018828214424)) (node (lf 3293453) (lf 8560081973902582349860) (lf 3293453) (lf 3293453)))) (node (node (node (lf 79791760605869320014209028) (lf 3293511) (lf 9002812845468741419056) (lf 79791760605869320014209028)) (node (lf 90068884532267570048622626) (lf 94564442800156) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 105015844192430) (lf 950350790235832332) (lf 105015844192430) (lf 105015844192430)) (node (lf 7986815079) (lf 9002803818478277361676) (lf 7986815079) (lf 7986815079))) (node (node (lf 26939175854093) (lf 3187075) (lf 26939175854093) (lf 26939175854093)) (node (lf 26941189349415) (lf 1116979577060065310) (lf 26941189349415) (lf 26941189349415)) (node (lf 8560262142083443753096) (lf 1062965521542905892) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1957999) (lf 6125057704176870785044) (lf 1957999) (lf 1957999))) (node (node (lf 88520954929289) (lf 116561319460940) (lf 88520954929289) (lf 88520954929289)) (node (lf 11215908654132547092496) (lf 94564443062316) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 102762974726246480931749908) (lf 855771899257929736) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16712114409) (lf 1062946279820984368) (lf 16712114409) (lf 16712114409))) (node (node (lf 125905424130181) (lf 113256140750864) (lf 125905424130181) (lf 125905424130181)) (node (lf 1531963) (lf 109956263641152) (lf 1531963) (lf 1531963)) (node (lf 2056415) (lf 6051198665889813790732) (lf 2056415) (lf 2056415)) (node (lf 3391773) (lf 8560145024297365651492) (lf 3391773) (lf 3391773)))))))
set_option maxRecDepth 524288 in
private def p34813 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x99c6f0824d1b4a1a0c2248dc30466194433986790cee378c6ef8de709221cec351863b072e1d243728005094d466614e91451b720044051820b1aae19cc15e8de290c74514431824d2249465e88d8dde90c70bf48a28db9049a099c6d2830b061237946b286db014e0a5c16b87368da7061c6c0453b8932019c29d8693099511262248d71008e1b4c105864110c643628a5d14b1b61218e0918862a3171b2413f46d3889235c41199145231636c4126826722fe36948928de1078645f434190d910521cf43e08de7119e195435187751b02061c1fb46d18da21b4c307517d853a45148be8db8a32b36c46dc912506020f8c6ea517f9b620a74119914522fe36e28c5c4491ae2048c023918b10c60e828c5c2d31b960a740918047046645146dc842105163754243918b0c9a008c027824d04ce36946f083070d0608648c9c3772323207447f883ca317048c02390d910c70fac09f474d8992008a224c233228a36e43a68db123160a7416982d51b96355c0d983b91bce09346d2919108423754183848706ee20fc3e288630891464639e8dcb228a36e41d183d11baa121c54a518ba31618fc32086771bce0ee46e58417074e463e00e8298a317082c0088013231646361d3864b0531462e10591830086355c8a28db90842105c6ea8dcb0366121c53e51838086355c00891451b720ae415e8dcb1bc645ee20b91708e9b45146dc91830e9a456e15182a51aae378c02191398ce6082a3a6d17b0786460c1338de104ea451412691250e9a1904339867903fe44e41d28de31bbe007428c88f1819e355a3a6d1891bce19548a28db90416004c021804b074a355c6ef873922b615dc41487c111e21ddc3a651898cee1cf410580130749460e13a8233228a0a741268267224a37848c18de30d92194c13f918790521f048c2c8db21f5460e14e91451b720bb41778dcb1aae456c41487c1107a12341bb5181891a11228bdc275046645146dc917b053a45fe12682671b4a44946f08683042e207c3e2882b22fb456c13f8d570d920bbc6f1517b84ea08cc8a28db9049a099c6d291251bc21a0c10b881f0f8a20ac8ad8d570086082c3398de30d920a9413f515b81320a8c13e5145a2b645128bcc81f22ef2404415516d84960cac8bb82070c7a18fc8b65177801e00441168645052d44f61898db105fa0c8418f913c8fb745bc3ed5175892e012c33c84b2a2e7125c0258679096945c636a8298a2df23fc414516d845a457600b8296a2b70b8c16f82e10596378c6e58d571b62456c8ae8ddf0cf245ae12f8208a2d30064261814522cf176c27e516591c222d43ef5163a26e0a0a8b0c7dd22bf23cc43c515d85c2355c01882e31bc6146432e849105be372c1658db122b6026436481e7053a097c10486410cee379c37688db11be1f043e3882910f20a0c25383ff080a15dc6e1913f1ae1456e04c86c903ce0a7400980250096011c6ef8d710922197428c81b3018e1f6c3ee87c10f8e20a443c8283094e0ffc20285771b86379c8acc73d074d451612f91571bbe451410280471ae2010c6ab802500260044248863f0c82194433686730cee37846f18de70a3215dc253887510f21f043e3881d118a237c8ac8db10d920ac43765159852e0bf4198832f065637946b28da50d8e19f402b81e50c76087439d83c3074a370a8abc04b0cf2081a8aac8df22a723cc40b514d875e36548a6820b040a36e4133824d128e37828a8c6df015a0a628a7c1230e7a105c1d3514da28e35c412f8205040618fc33b80111bce0a641d983b91b86452e20b8dcaa29319dc39e83a70026082a8a3c047228b097c101513f82460e9a4a4c0a706be1a74105863f0ce60a5c1a48730928f44fc6d2869d06be08f434182fd128e252400980250086012c0238d571392377c6b88657228636c41a48734a28702648a087c1103a20a410b827d07860e2c1ff83a11b8545063ed8875018e04e4253513f9b4a0d7c5ab912506120c2c89ecd651bca029c89dc6db052d44e632886731bc61b2413f91378dd620a447f88daa26b0e841d180130c82082a4e4cd571aca03fc4e4513383ce015c18a8218a263241c40440f98ce21e9207bc0f7002e03e2897c73d0eb944b66ca8dcb076a35c2895c0530d060862894c0ad0c1d449e388864ea24b36946dc82ff1b61448e11e82351b2d4486314910689d3028c16780ca89b713a426d85bca23f1e543c9864ea23b06a401144ff8982130c11844f989fe169427c511b892e161c33a84b68daf1b6436b860ea23322e4355c90311351aa635586310d51445e30d857b036e445644e88fb1001444e30b81b70c5e44463ff89031171443e221848ea21b140c28d510b9e82097c7bc48939c32097c70f47d18fa2224a884c791050e112c2165107897e150a882cdb51b420c1c6e351038db60a6a880c809120e1fca87fc19f087a103287ec6df0c1d10a620e80ab0531109e214860d084d43ee36486e8a1f319f43668706a1ef058c0d381d8a1eb0d3c11850f3a1e62a5c21b8a7ea1e710e42228b648dfb189c0cc90e68deb1bd437e864ea1e306ac0e950ef88a243b61c583caa1d716dc2d3808909f543a61c58435077d439e22d90e582ae0712871c6150aae146a870c0a1014a183a86fc63f21bb011c10550db83ce0c6c201827ea1b3048c1d250d783c607e286ac0410199) (ReplayFast.packedGroup 6 0x246ca8dcb225a0ea41db8dc31bce0f4c8d0c73d21b1002e140800b0c75467e47988d2a33306bc0d68022a32b11346e55187905a466c89951838f2210ba8c0c6cd1bc91efe3df800ca2ff0d0403282970c8a08c28bec30f06ed45e63e1800ca2c71cf46f3514d83ca0bf410b8219078a015c6ea83451ac9451636e860ea28723cc46f51378086082a58ec7a30f3643824a4d19106f91fee24886610aee129a3e9c7d30ff5238e3398208918f0d346ea47af8da60ff23d3c7a70bf21eba430c0670b791f7e24b84b68f8f01ac2de47c18dd20ddc1c888dc8dcb010c175820283ff1b240f380990a3207fa362c06504590e46480883e86eb08a411580170c8a0a6a100c677040907fe89b828080131f7c00483ff06ea0e4414e82010412004c3628de703fe456416b82ed1b8636c42028dca8d8b0dd41008209008e35c40218d57004a004c1c8829d0f96377c24887df00120ffc8a2866107660ee46e18dcb07420b4c17691951b62378c36280990a320a048b7914084030e4414e83750fbe002433986e51b6208046ab82eb1b96101458e8dc284030e4414e83750ce61b946d891451bc619dc6f386c50402194431e87cb1bbe12443ef80310132146437588db11be1f043e3882910f20a0425382fd224a15d42bb822d1ae21cc600c814687230dd48a28db9040a080c33980431bc62184398437586ea08cc3ef800907fe45146dc824d04ce36946f08683072219dc1058013004a010c025804722b2355c6ef8d711b86124432b83ab1b96231c6d891250546450a463c7df00120ffc33b820b002645646e180471ae2010c6ab804b002245146dc82990daa378c15e914c8723099c6f083750fbe00246f383911b86238c6e58b1d077236c44a48d708723099c6f08655049a3694341837504661f7c004914507220e2c1d98d71008e082c33986791bc6377c24889491b62449436482170c76207c48088c69293437c02387df00120ffc14c80a323322522471c3750fbe00241ff844c86eb1f7c0049145053a0dd46d888e31b86093413391251bc22c746e582eb05da355c6f180990d92194c8add18705012c761ff84031baa0f441d183a10e7a048c6f383b91ae1238e1ba8db1053a1f7c004838b080a372c17582ed1aae378c04c86c911c5272626684b491c736c41199145049a099c6d291251bc21a0c10b917905011f3e3e788e2928f23fc40e47df83ca369412681e71b621f7c37288638ce60b5c10247df83d2370c0f38db1053a460c10146e583fe1cc43728de6801345146dc80090fbe0a7410282030ce6010c6f18861857a355a3efc009228a36e43ef8673040a082417682ef05ae004c0238dcb1aae36c46b883b9075606cc6f38dc30e7a0e948ca917d10521f0443091808fbf00243e58ddf0922378c0ff8de70cb61b1439886e51b621f7c10480250086011c6ab8d71013214648a0916f05051f7e00481ff1bce1cc43728db10d8a378c32d87cb1bbe451432087df1aae0bac6e583ad0772370c6b890fb21b2236c8ca87c1105245f23efc0990a32458a3e5c04b0cf20822398c1ff1bce378c8a28db922ae08141018ddf0c7a19b40078043008e37846ab8d710a3227241d989470e62370c1e990f48d8b07fc6f38de3228a36e436286c70d9237946d886e522ae080c6ef801100860a5c6ab83490a322722372cde3228a36e416982d51b96355c1d683b91b8635c4023812304121904336867921b20e9c6f08ddf07a60f4414385191b4a1b946ea41ff9bc645146dc8677040a08240098015004a010c02580471aae377c6b8851903fe1b1436386c91bca36c41698dcb0756370c39e9159074a193c210828707a61a246ea8da51bc21b9611e8307163907fe6f1865d0a32124433b91450dd6237c47087c70f9621e43ef84a70aea04e406380991b620b4c6e583ab1b8644bc3bf8736801307fc004837585ae0dd2224c81d0f82236c374437584ce451439b400983fe1b941338de1049a369434188630892370c1198db122fe45f41c6882b0f8a207c10c800906ea378c329915a86eb09346d282671bc21a0c119886303fe36c48be882b0f8a207c10c8009000220a43e084491b8607ec37291451b720bb41778dcb1aae0eac1d68d711bce465c43a865706ea129c2ba8d81030e05221bac861107a460422180bd06e907fe37282671bc209346d2868310c611246e18233233e004c0128043009607fc0238d571bbe35c4248865707560ecc6e58de7234236c48a1d1430a32468e3cf8de2a3431e7c8a6cddf1aae378c28c914ca33f1b941338de1049a369434188630892370c10586510ce619e433b8de31bbe379c248873b22b636c44a4919d8146032a8cdc7c71041252610586791bbe19cc6f191451b72355c28c89491391456e8c586c9106218ec3e788cc8dcb45146dc829d0dca456c6d846e5853a099c6f0824d1b4a1a0c43184491b8608cc8a28db923321b946f2919b041618fc32886730cf219dc14c8de31bbe379c15d86c709221cec6e5863b0826231c6ea87c5078a207c10b519b8892370c8a28db90086011c6ab8d71057a0ae41d98de31b96210e3cf8de68dcb466414e824d1b4a218c2248dc304661b6c14b8349068e35946ea8057078a085440e881f0f821f1443a88cf0f86210c46386e504160094021804b008e355c6ef8d71012e124408d800c8dcb)) (q (ReplayFast.packedGroup 6 0xa0c41688f3102e46960fc91a52391473637983ff001600246ca81e308223754393871d1bc2379406987b10cfa1b3418d8d570e0a0aa4476827f10ca20c28d6c6f30012365400e8013235a0a748e68dcb082e36c415488f0a39b0a740048d95057e23c28e5c0091b2a19648d951ad8012048c89680091b2a048c6b880330de600641ff800b03c631b463791b7082e10446d88dd5238e0eec6f3879f1bc6462c41688f3102e07e411983f50efe1e046f091ad239308e46d251c785fa0c4c87acda504a608a2379c0091b2a1bcc87a51c584a608ba379c6f3001600246ca81e307a20f4c6ea8da5238a113417282cd05ce355c6d88de306261b2404c863322de0a028e2c009238a379c8ac812322594656136877f07fa1d7430f9194a38b372c00483b71b2946fe0c383fca36b010409f51958bae46d42c551858e421c9c6f28de30d0a1b1c190917b8f621c12379c0091b2a002c3798db1054e372c892c29d08991bce14e91950012365415f82c11aae378c05186d50de5231e189840304fe09f431b800704391cfe0108013096d1ce6345864e8de70b3c14c44878986008a1cfc4910aee1292005cdb90012365400582351b4a08cc1e982431bc21a3c117806900d600646368c6f074a190439f85bd0f060fe42ed86c2801736e40048d9503c61bcc1e9917b07fe121c17e91251b620a7c8c291bf118e08bc6e5825b236e106c6f091c50c9a1ce41cf873d1bce471c40988ff105223148dd800b013a37941a78d64a38f00246ca81e318da31bc0fc83bb004a00dc0178d710046377c6ab90e10b06051a8e2c0091b2a0a7c17e81e321b2471c6b88de500660d3c0fc8d651026027447f882904f946fe0048d950c8e1a543478de51bc219648e3518598da31bc007801900d601a48e2873f0e7a16f48c28de6a24b36e4379917b090e0bf40048d95067e105c8928dd4890f0ffc1e980091b2a46fc8e282290462096c34a8de11bca19648e38db1082e10846e58dd505660c3c24351c7801236540f1829f060a1b3413f882d11e6205c0fc803321b235c28e2c3d300320e928dfc3d318da31bc323839f0e7e1cf41188de7001e01ac03485bd230b00246ca83bb1ae2062c09f517b8de60f4c0048d9521eb0e8c1d0873d0246379c1dd8d7080171b3433e800a918f00246ca829f07a6461440988ff1052231c04e8d6521ea0d2c6f28dd521b71b3486d51259b960acc243d185090e46fa463c0091b2a0acc0f1828123761b3420188c71bc91bce6dc8da50de60bf4184912506160c1c6b28de51baa029c36d842105351bce6d28db9001236540f18c6d18de1bcc47f8813230a372c8bd91b703f200940008003006e00cc0178ddf1ae2355c24b8123027e051c0c5817d0b06471432087410e7e43842de8023098612ca8e2c123001236540f190d9074e0f0c1ff8417042a36c440f917704f946de0048d950cc646dc6f3517b8012365414e82b5053e0adc6ab8db11bc6028c8bd51b78012365432f91a2a30b00246ca81e308660acc1db8de7230a378c32f81f9225a009401b8123236e377a8c2c73d0dea00246ca81e318da31bc337918503f244b4332865921b2377c6f083d7092e01242c384db0969461633780091b2a009401b80331bbe35c424b8587096d1bce6d28db90de646128e0c6c70dd11bce414881d001236540f183c30de60f4410a86310c6e1a146ea8001000e015c6f28d65238207e414088151b62240436d8349014e20fc14d84171b96121c1bb51c18012365414e82b505660a7c6ab8dcb1b62028c20b8349052546166d28db9001236548c283a1074a1cf46f391c1001236541ff81e3237a36c420b83b71b9546f6414881d04fe09f431b8007043146164148db9024635c48c291bd07461cf46f38009077636528e1c0091b2a0a7414f82991b6146f60048d95237a4706159829f229546f61ff80091b2a078c13f91bca37f2054480883f06ed46160048d95024620a440e8da51b72078c31b8219000e46141ff91bb237b36c420b912ca377078c14f827ca30b00246ca81231ae20e8c39e87c58776379a379c0091b2a078c1e183d31b4a08d410b4633813200246ca802f1baa078c40986f3050209f431986c907fe100c20390d71bc6372c6e1823305ce36e412182351bc2369434783d3045e00641d046f587aa04941d246f38de6369441587c5103e204c0048d95005e375437a91851bc546e633583f507fa0f541eb818b236b136c2de868d0d8546160048d950cbe461237ac0091b2a078c37a8de7236a435c318821707860f146e1873d21b20e8c225912ca36b00246ca8235047236e48d9c7271bc146c62e985bc8deb00246ca8663076e435c6e5823505ce36e2379c81304ea00246ca802f016246c46f0868f2366370c37990d704661bd46ef81ff0df6378a37ac0090dea46d417a51b78b0e051a8dac68f07a60e0411546f58d1e00246ca86f51bce0edc6e583d305ce08ac11780650e320d62379c0090de6365237ac73d092e1bd2379c6510cbe198c3328de31bce377c39e84970de6193a8d9c0091b2a0ea41d88dcb1bce46a40048d950cca07fc8d151b191b6204c0048d95005e196486b82431b72469417390fb1bc546a68d48ddea35f01ac11751ad87a61cf43bd83a50032049411791ab8d3216f28d4c0091b2a0ebc1d88d711bce469e024911aa34b) (q (ReplayFast.packedGroup 6 0x197c36482ab075e0ec46b88de70fba0e2c42188f3105a0a04001800703f2471c10a484383c6205c41081f9000208523eec0091b2a0aac32f81e3237a23fc40987c583f2009401b91968ddb1bcc3768dca8de7002c6e1800907523652376c00b1b8600246ca83b110851b4e0058dc30012365419683471b723794342914d103a23fc40986d3056a0acc15b8d571b96378c20984b68da7002c6e180091b2a18ce0f183b10752379c6e5879f1bc6197c0fc8037235112de36a80a305ba0a621c8c3911029035619d9181001236540f182fd06720a0404e8d6481a3034400880d4884b1a5436d915d0461108e6f28d6507ab1b3418e809d05010c7e19a868f04ae1b12173c09d062a0a0213fc06b0459025605391cc8017025400580092259002e04a8dcb04fe0f4c6d283d11baa0f0c00580091b2a078c173831f053a0b441748db11aae0c4c36988ff0c650c7e17380951b961bcc0048d95063e377c2128db1054e31bc636800b0de60254173831f1bbe10946d8827f07a636941e88dd51b960f0c0048d9503c61b4c47f881307aa1bb48d286631bc2379c136842287ab00246ca802f07a910960248671092e109425b911b0c3e1ea2376c0951b9600246ca81e318da31bc0fc91a5076e08cc6f08de708471dfc8dc431f85ce02546e5827f07a636941e88dd50786002c0048d9503c600dc18f8db1054e108c40988ff0da7207441488c6884746948d9427d8012365415381e321b609f46f2809d067a359218fc27f07a636941e882e7012a1bcc0058423084a0c7a1eacb1d1aad0c7e36a8dcb001236546368c6f063e0a5c05683b70c1e1e746f3431f9b960cc487a42e7812a372c13f83d31b4a0f446ea86f307320f0c00580091b2a078c6f1865f05820b9c409881711fe23cc40e882911be1b4c4638d571b62109418f913d07aa377c28c8b57066237942c1c6c70dd90f562c19194863f00246ca86f304fe0f541e8839907a6369404a8de305ce204c47f881d0da6355c01781e30786372c16088291baa231c6d88819116a21ec32f83d718da31bc1459185063e35943e2857522c6377c24b80490b02218401147c5801236540f1827f078602546e582c105ce204c47f882907a636941e88dd5103a231c6d886f30516002c1cc86d31aae205c47987dd11be23948e587c50a32377c24b8049096e12c4011866b22d11f160048d95005e078c0638007236e1f1410d51b78012365432f91ad8c6e1baa8c2c0091b2a078c13f83c3012a372c6f182c105ce204c47f882907a636941e88dd5103a231c6d886f3084a0e643698d57005e206445a887b102e23cc3ee88df0cbe46148e591951bbe146406380070dda18dc10e51958092051a8c2c0091b2a00bc6f1865f0aea458c6ef85838b0e160c3d642e78012365413f86f307320b9c01786d31aad0b9e8c288f311d202546e580091b2a0b0413f83d31b4a0f446ea800b234a0b9a8c2c0951b9600246ca82c10cbe09fc37983990736078c6368c6f10f21b4c6ab802f03f246941db82331bc2379c3bf866923721d746ef857522c7124428c84a68da70104369813e963b010406a409584fe0f4c6d283d11baa1bcc1cc839b07ae0f541ff800b001236540f18c6d18de46dc20b841b1b620c4c58e80951bc6462c41688f3102e458c6ab82e523b600246ca81e318da31bc6b88033077607e46f382391bc219a48ca5163801236540f18dd51b4a0c4c8c5882b1202239c41688f3102e00bc0fc87c584720b9e8c28de0812b00246ca81e318da31bc17387c522c6355c017809504fa20b4479881703f208e48d947c5801236546b8879f0f892c7637984171b6200246ca8c6d18de0a748e782ab1aae378c58e80d0a2c701048a5cb1d01a509fe37980091b2a09fc6f1916305820aac8a5516384fe378c0048d95235a47546f386630de60ffc0f191d91aae00bc8b18dcb082e36c43648099050620b41dd88f31ae2205c0fc82330da60fca8b1d1ad22c547668d6800b23ba0b948ec51dda35a47546f380091b2a31b463783bb074a35c43a091db8082051c30f91d3a1c2034a13fd1ad0de6474c13f841923b3458c6e551d7801e03c28eac73d0749474e3c886f2a3a322d443d51cf8012365415482bf2295025604a8099012e36c46b282d10daa47361978296a39706cc6b88d81030e050a13fc6f307fe002c8e5827ea2c700246ca83b722c60e928e5c2d11b620ba46ab80990012365401782e7053a472a13fc6f3001600246ca827f082e108436a8dcb1baa473414b80a3014e355c6b282bf0e3a379419287b116b5473637984171b961084005832b066243d46d251c7928e204a87acde51baa00246ca87270706378411c848911e31ec459d427f801236546d888f1002209fc15480d11aad09fe4788025001e36c437983ff0016471c0048d9503c61c9c38e8de11bca4694366881311fe20a413f82fd062e43d28e3d1ad0de6002c0048d9508220e946ea8647238e47146d287270e3a37846f287b104722d6c1c18b1891e336c48d686f3001600246ca8c6d18de23c400b91cd08220e946ea8647238e47143d18b1d0e3a183c6ab8de501521ec4154835d16b546960048d950cb2078c8d251cd80161bcc6d883ff01aa473c6ab48f19b6223c48e686f307fe002c8e7c099001236540178dcb054e472e0f187270e3a37846f291cb0d9a) (ReplayFast.packedGroup 6 0x193a422cb15108a2c6286dc15108ca379a58bcb171011379e2e686210342231c0e24de5808204fc00e80d29bc70c748454ddf8ada16326dcc56d0b1136c646088be9b4b048c1d04d65833e10e40dc4d5782ea31be0dc8c6d8fba1fd25abc199029a1ebc0e248c7a20205d2049c14d118d0246048800f01252c7609988218ace208258bc907116d20b62e385671059272645f89bd918221ba4dac6d5052d2416483890491e70a4432748d388f205a487848cd844a0fa2464c4bf09f9231e313845503420712441c0bd00e2352a26cc4d91136240c441487b91f62272422c7b9162d210e4818908905b15f40ba882b9136240c3fa48299136240c40548218afa227447d8801037120763a787550c9d205e46088108ff344440dc47dd92061ffa3e2c809120e219a3e1c1990dfa1ebe0dc86f39012241c3fe46ed82ba43c2369c5cd0c5d18e60d481d283f300dc0fc463581460d0c89d463380f2207447f87d48b0f1a6434b85bc872f19543bb86a287271a648d7438f843a0f8413fc5bd0d3209fa10ec22b07ea1dac8d541f18c8a035602f822c8007002c6e180091b2a03546dc8003053a0a7c15a8db11aae028c0f783af1ae107be02080d2800f028c066400591821fe2001c00b1b8600246ca83b11bce08746d280050786000c12d86328007002c6e180091b2a0ea46e581ef01aa36e40038dd505fa078c6f082430cb209f4420883d11e623fc40b882903f20094001802f2376355c6d882d9233900160058dc3001236541d48dcb0762379c3cf821d1b4a002c6e180091b2a0ec46f3800504b61dfc0f88d80800b00246ca8de30cbe002c6e183b11bce0ebc6b881ef01aa36e40f18de104860e3c4798817108a234c0fc8025000a00dc1cb8ddf0c72125c33a858713921a921c7c0d51b7237840048d950486001c6ea82fd108209f62458376843b002c6e180071baa0f140048d950752372c1d88de701aa36e417e848b234608d432f884306ee23cc42041f18016370c0048d95075e0ff40c38d7083df001c6ea800b1b86101c6d881ef068637941a080d503e236e40048d951aae0ad46b280ff043a08cc1218de10d1e09f46f186c70cbe0bf41c7837b86f620fc48088dd0dd10e3e0038dd501aa122c6dc42858cd6136c361427d9baa002c6e184071b6210046e583ff18de1b5416d84290532005c11783df03b226d422a89c6843b03546dc80071baa002c6e184071b6207bc1a08d6503e2355c07f80091b2a00bc15a84011b96078c10e81f90cbe19646f18de105b6096c4de421d81aa36e40038dd50016370c2038db103de0d046b281f11aae03fc0048d95056a0bf440a8901107e0de210ac81711e6237c37441f181aa001c6ea800b1b86101c6d883ff096e07bc1a1873283df001c6ea800b1b86101c6d884011b960ffc06a8db905fa00246ca81e31b4a0f1411a81ef1aca0d246f28685042e207447f881303e2355c25b8de30cbe0adc36941f18012365411a800b1b86078c15a802f03f20ec432f91a31bcd07be06a8db9001236546d282350016370c0038dd5078a10046e584071b620ffc17e81e301ae015c1ad82150db6207440f88ff1202204c3e181ef071e07c46ab802f012e07e431a800c83e3028c16c829883df00246ca82b52386028c6ab40d58016370c0048d950f8a03540038dd505fa002c6e180091b2a078c31b81f11b4a0f141428de506620cf41c98db11aca378c2038057043a207c480882b04fa07ba142c0091b2a002c6e186c71bc60ea40f741f186560cdc8c08db081ab001c6ea800b1b8603540f883c3078a369419b82531bca19f43198de083e307c46f283371b4a1a0c3908de083e318e40038dd505fa002c6e180091b2a078c342867d1b4a3784195833504ae36c46b28407013a0a1441688f3108a0e5c08d8d710efe1eba06ac1f11bc60e4c06a8de48727001c6ea82fd0016370c0048d9503c60cc419b833d1b6236946b28423078a015c416919b043903560f88de3000e375417e800b1b8600246ca81e30726240441584231b620cbc1958d651b4a015c1e280d50439108e0f184070556462a1c9c0071baa0bf4473917a83e31bcc0f7c79f1b95035641087b111e623a4382400785fa00246ca81e3000e08cc2118db101aa0a7414f82ab054e0aa40f88db91bc6372c6ab833306720cec6d28d651bca08e402b809d0d9a1a146f081ef050a20b44798821119208741e186330016370c0048d9503c6379c376873b0c7507be0048d95084636c406a82ab1bc60a7c6dc80070666369419d8de50d0a1b3419c8d65013a015c1548d57054e372c0f881ef053a0bf40058dc303c61e7c6f3873b0dda18ec4668865104a1f3410e839300191bb66368c6f0922377c022914a8847001c0048d95065a0cfc6dc82351b49035600380091b2a078c37688f3105a03546dc82351b4a0d341a584228ddb001c11982fd0016370c0048d9503c62084376833306720cec6d28d651bca08e402b86851bc208741e183b10c66379a376c007046600246ca8db9046a090c6d28de10016370c0048d950dda1f161d88de68ddb0f64319c77f07e9001e0058dc3001236540f180071b4a0ccc19f834d069636e46d88de51aca0a7c1ea882d11e6205c31946d38016370c0048d950762379c1d78d7103c61f12003c2fd0016370c0048d9503c61b4c6d886ed1bc6)))) (q (q (ReplayFast.packedGroup 6 0x5340ba51958ada187c8ca458d8c3e1ea42c68433025606e283ec62708e643926d4cb6b01a202f42ab8e289b372e0c5b84b85832a05841fa4b83a3ba2dca569c5b90329228646088a08fdf21cc3f749459bd2366c11c8da8911b241c446417b82f6165c0b8485188e2478210ec21d15aa2b4c3dc8ad6843b087483e885123f20fca428c851128a06ac315843302ba2e145c181d8a3e317bc2f181b8a27704ac09c8839170d2e0e1f78b8d108a272c1b980d716be1174247886d11de1fb489d80ef17063fac5bf513b96be479c89d4b8582ba214442289450c5611e423d8b5f16b20d9c10791f090a347b44a2885107e522fe87a886a90a310cc42848398ada20e2428c15d0c2e21140d5862b0f7221440ec832701ae273c45f80ef170a2e048f4c5510c2e18842818feb0fd21fb448388ef111a22f429485930c5d22fe5b091e723e521463dc8621108a113c23d8b61064e2d6c247820f10ce21bc48388c110a222fc4e791e90c5e47be2cb8595079d47a62ab8b80a0fb08744a2903d995634e669c8b8aa053159c2e281390e92186c2be4feb817a152c08a4d5d86ce11642474d398f6e2e32655c7bb0f722e3a4a2cb7116ea251446981e10f6a0fbc5b9494596ea2dc465583f30c56271c0d5815d03b234e40778b6d0aa22d7407380eb0f6a2dcc81085dd128a1e447f5903d1aba410c81483a521b2004c2b980cb23ca187c83e8b6b16de1ec405e81391c294796307914d0a1941f630f8b6b16de02f409c8e0aa0871dac3568784a043185c310875716de159c2e091b7223218ba6aec79108620a44197917f1aba405c10290430f6241f41e29020a087425c7ed83b120f140f631581ab03b203ac07380ef138e25143c88713067a0d24387881d086240a41d290d90c9e004c37b80cb0f4a187c5b58b6f017a04e47024feb8bba18ac0d5815d03b21bb469c80eb01ce03bc5ae89450f2221141af8feb082e40f41aa822f0c8a1dac3478d5d0f0940f62ee89c7128a1c4c1a7870f103a40a41d290d90c9e004c37b80cb0f4a063430f8b6b16de02f409c8d4904763802814c5710ed23b2a7f5c35f0f2210c4148917f0692357480b82051fd640f43d890291f820ec4821503da04a40f41d88fb89fd708ec11a91e50f620f147f551e5831a364a80bc6b50dee1cba765c5bd0f0a1aec2654d5d8f3e2074356872e9a732d748f38d5c995721145ae8b750ece06ac2278413082211ec5aa820f195647945114caba3de47745b985dd02ba21145ae8b55041e18ac8f481cd138e0e1c80b8ecb0456161c6558d39063a3432765d0111d960c748105017908a2d745aa820f202e408e34a822aa02f251480b8ecb030e037c7858b6d07661c34388881d204547a60ae884516ba2d54107838723d147be4228b5506d2271a8dbc7450eae46dc5b751dd8f6a2dd22c4c4a90b1144ee42289cb06e647bc5ac421da3ba08745c78ad7227647dc8fcc1e111a547de1f9913b87de44ea8f9cb75108a2d6c8f7c38708b247e289dc84516ea0c9c0ae81ab0c561e445c0913b08f60764216832f139e034405e8e71091239ca89dcb81108a2d842ee815d0c562d6c10789cf070e47ba193c373139d08768ee821d064e1ee456a48398eae44ea193c32723da1ee45c543278f2206ac8fb842d04ea10ac1c4862b108a1ee45af8b8b08ba1d9c8f98a2702a20f2c42a88fb10720c9c5ac81e1139607541b9832f1eed0c9e22e862b06ce083c19380d703c207528f9cb5f08ba21143c881ab085a18ac0ae91f303b20cbc4e58373088642028fcc20f203547de422844f08f211ec3dc8b5f16b22e2c3b38367041e47cc5138151079e21444838867221d47d62e39184a3e721145af8b59041e0d9c315815d23e3272c1c385dd16fe47be06880bd190e0e3c7254e57a06a145c727421da3ba2b4c10e8b729abb271c4228b55070e11c472b421d96e208746ae91ed91a647ae1f781e09abb06ac4228b710c56185c3128b5d1aba288c0a885cd23d62d540f089c703aa01bc077817916da1fdc2a888fb11761b4a8f5c76708e2083c8f24d5d96ba1e440d5842d108a18ac0ae86ed03b2029c8bf8d5c9caf083c1b4901a9abb271c5b580d1017a47ac3d8847116aa0d241978e571cfa063411d8d5ca3d739440c6820f1aaa2d5411d832f1ce50876422844f08f211ec5ae8b550ece083c8f2821d144547a631581d11e9e479e0328228a3cb05442e683cf10a2241c3f991e3826205d210ecb6b108a11e45ae847b16aa083c31585dd02ba271c1c380d106d202f47258c87043947768ee8b750f762e328eec7b723b9478610783cea3bf158489051dd8f6a2dc28edcc6d02e947663158169035607628e7c19f087a04c40dc51cd817a06da8e5c13b0045470e3a9864ea37b04e430d8749104146ee0a6882ca37317e42fd842aa36f04e42be48d38c56234a8d9c53701ed46be35588f6a3570684206c3cb081a46a642991a59206216a2bcc567093e15e28d1c039019d465e4838850914b241c452859ea32b175c2c6487190e621c2448c8ef1121462e2db84faa30b04cc0ba47638ec643b28c0c38b21fd23ce88f88f2a2d315c430748f388ee10ac216839b11e5458e8708022a2bb1ad4327914d8de21e3c3d2514b8cda081289ec5c90ab218ba89dc61f0b1944b647d8854a23722ec87ac8fb0fed2c663b58b158ed2) (ReplayFast.packedGroup 6 0x189c0e447b38c4a1eca297c6230a5d14b6311852c8a57188c295484f90e6213a2f8c8c10be11fc646087f0900b230440248b5920245e243bc90110ed205648088149167240446e488991de222241ac8ef10691fb647787ec904f23bc413487f91f621fa453c8fb11f1212e47d884a910b240c44248879206221a424c903109120ce481883290cb241c453411d920e047242cc90710b120de48388368a0b219428247cd90ca1f32458c86511d922be43288d890fb219443e44bd916a12f244bc8b5112d1f9645a87e48faf22d43eb48ad91d6242a31dc8ff0c751efe47f87be915723fc47247e391fe1f8a31dc8c50c7522a6465863a8be322cc2f848a7915e17c2442c8b10be1167e454859e910322b42cf487f914e167a3f8c8ab0b3d14164428504897b21fc25e47cd910212f208ec7f1023900363e6800ca2770abc36481e722b544be341821b83ca086a880c157038b189c0e250f78b9a18be310862e8deb1cf437a50f382ba074a873c62721cd162630f858896d315845b446398c5618e2376c62b0dd91fee01a87fa87ab079c1ea4dc38cee44ba257c497095d12d624b84b48e8715c43a141298ae604a22c7c56d0b1d162e2b6858a8a1b126c28644b1892e12c2259c497096514fe314853e8997126426545418c52150229ec6290a79150e31485428a8b18a42a24d9580123652005c00b1b85075e31581d683a318ac0e850f18c5643c20e9c62b03a5075631581d4a1cb11e48ec5021859645b26f3c62b21ed34e60ad8194995705a423e81d98c5607624e5c9cb02e931be26085bc96ff05346f34b7d8bb21aec3c24b758072022a2c4c56d0eb616225aec629097e16f25aad1a51015272e0a88b5c90f31bac8a188789137226c48187f502f5222e460888a913b46bc3bc485b98de05ea41cc627029a07123fbc61b02663592193c4df012108763c7878d0c9d05c6422821d0a2205c444e85dd0baa176419387f68fff17741f9457b8ace04cc6b291150af51fde5bd8b65170e366c5134327a40a1ee48fe4171913a144410e88450ffe1aec193885b171a289c5b290f3033e05c45af876d0f0a1d5c89d8b870b8e43920b8c45702a2272c1b9806f091e34e44358b8711f620e43fb812b02e126f6327881d0ed21e1242dc6bb0c2e48140cf84390f7228a42e689bd16c2114442d49bd8eda40843c2485b82a2273c1b9806f091e22fc0bc48518dee2dd2193c89d0a22087442283ef064e2d945c690f316be115c89d876723fe0e2c42d88591206241c4348853108e123c1e4823507790c9e90284390c2e0fbc3dc8b6116aa11446b28805137a0c9c24747ff913a144410e884510a22df45bf8511113a21145bd8a2700ea34e45c38839025605ec3fa89030ffe44046b24b7f8a2222744288845043a2d945bed2050c2e1ee45be8a2923fa01d441c812b19552146422821d0a2222744288b7f1719204640889bd091d2dfe2888845043a22744288b6508ae10e44e58373091e219c483885923fe47ca428d20510a2115c2288b7e90a3214421c86170f72273c3108373227a272424752058f722d9a901cd6524032db4247480790e6201a8feca2916fa2e246cdc0751a73186c0998cab82f631b46b24b758de2193a5b4c715220d22762888cab1a721442428c7b916f920268e781310da7200487a817a8a232dc4422821d1b3620245b18b751446067c3c491fd16ba21442ea85d916de2da4288855316d5144609985670b9a185c31086d3222622dc45c8907120622bc44d85f10af614445b548518eda173430b91cf02621ffc400890311f61fd444e817b10a201d43c286bb16d147f651185cd0c2e18840a891e30fee23ec45d86d30a8e07846d448439086216a404cb711b3608745ba86170bba2d8c0cf843d23fa06e43fe890710b220248ffc78908ce46028fec12b027220e45b74da99b52271a8fdc1a7223947de0a891e30fea240c3ff91cea20f18ac0779106a39b159c2bd5185817a06ea6abc13310592dfe1f78b6096db1f74434480987de2d72316c88d0fd1163630e91cc843b08740cc879123c218b45b68d57144e05348fb8809120e1fcc3fe91850b7e171c5c3856d0eae2dfc30e858ca3ef066431381c508c62e328c2d18502ea2e1c09591b78baa20e26abc21d0c5a2db43dc8d570b9a28a26abc7b90886185c0cc8a29029a04c46ab4b6d843a18b48f08b6d0bba44ec22191b723e70fbc5af51b78f86440630e8b7ea1cb1d143ab8b871043186c4104b6da3c2087431683ef16d940863a287571712336e09c882096db177430b84430f722d843e18b55825604e441c8b8890ab04e40dc48518eae46dc2b38b6e8c5b08748f08791108a2dd45b886170332189c316847316ba0fbc511814d0b9a04c48f187f30fea1fdc483890311f620243ff88bb038606dc3698101138d18b65b881990c4e18b45ae83ef144605342e681c52202478a316cb710332189c0ab90e51012241c3f9862d144617348f1462d83322dc430b862721ca202448387fd0ece055c40688fb10aa0f2c810885116aa22dc44c81c10bba18b45b681dd19b646dc7d4502187660eb40dc4b6d8c4e2dc431791f30a8e47dc19c89c7227a15445b4912116d918b630b85c10c5a2dbc810856d0b1947de2a387350d762dac2a98b68a3e71c545b68551138d478681e8d9a8f93003445a87c8a3bb)) (q (ReplayFast.packedGroup 6 0x6d42f281bea60713d413884f6a603187c37b875b0f494bfe09f858a8bc314ac2f0862ea5fb1d6c3388db8a5f71afc93e40ed81da03a401152f9808a4bde04f80cca5eb235c35252f38e6e14dc39752f1808e163a977c0470096162a1e6c1e503d20f32949d29311714bb630e910ca5d717440ba52e79b724b9c6ef52e99bbe36e409192e7809204fa972c5f90bf610b2971c28705e54b86110869aa5bf161c11852dd8a12008a96dc041008a162a96cc61f0b15447696581d703aa059c88e529180864a4296bc09f01e94b5632083a2a5a71a94968c8af10354b3e0d581d4a59b16a42dc84faa427192c3ae4f839f06484c1d783ab1e793e0e7768f83076a3cea58bcb1721ed4b2e0d3816303a545760d3915ca5930a1c17b515b8b82185c40591310fba1aac45b81b7239a145431748dd86161eca05cc5c10c36155c05e862f11ba22e42f688870d5614748ad857c816702e405952c78e9240a409c843d07162132962c2b505863c9a961c6a500f21f5c46b515386fe197c8a98840a3b704c430b91db239d4b0601c80cca57f140c29552bd86ca39c295dc6fb0f554ac695792b1144548160b39204a57302f46fe52b787523caa44ec5c5113a15f26abc61b02a2355a95ac6fb0f4d4abe0ab92aea567143430752b1902e215a909ceef07523b9202ac05524254abe2328762a55b15f4426c84d077d4aae73f82a920a54aa637d82faa5474a8c95592a9208e0afc72d52ab853e0ad41598e5ea5530a9c1548e70a5474a8c7ec8e37055a3f12951d2a31c6a0ae47e452a7853e0adc1599060a54b0a9c1559088a5470a8c1508e3aa5430a7c15a8e6ca53f011c94ec677041546ee30991ba96ff11b45bf48c78df60bca41cc14d118e20e294dc0490fbd137627684dd0b791a36346868b0b794a66309857ca52f19dc3ae5295a4d20872949c8870a3949a63349268a5130e2c4ed5285a50a4a22943c6fb019d4a1694283ad250d4a4633982ef04154a3e0a88174a5133e7c9448f90a51b127c8e6528b80220a5a944c3a91e954a1e1db8f3aa50b3e0c1d88f3c85bb0b744da5283879e0c8c3d948a1851a193a426c8a110994a060a891a98716119c3b391ff23520f2a8bbd177107d49fe6f68d5f02123aea93ec4bf0ac213f293dc7dd037549e637f872ea4ef06e4402885e962b2df48218b14a4eb2c5c92c414980de05ea0a1c1490026050a939c557017a2372938c5d90d7613d2937c8650ff9456e3a2915a90530714414857c816702f405984a324db21f4006526b8086032a8bfc0a722fd49a633387a6a4cf03bc2a252658d7e1cda931c13502e949860518296a4bf465c3f9525d80be2dd292dc49b0c1d4966309862ea4af44c445b88caa4ab127c858525388de036c0e4525188d2071a927c6cf0c9d271e06e89c70a55493606e8112a49703740e14a25a49628942e68b86a497171c2e08a26a49321f440d52479bbe36e43d2813d247d49160d480e903a141f60cc907ca48706640e25241899616f25c1c7fd226222345b5cb6b03852dc689881c694fb19d4257451196e2144453e817107e22e0a91fc6f7096548f625f853ca47706640dc52398a06219291bc5a70b760652258c045096148d602292338cea12d2918c1d9245f039c0758022a45b2c5c317439b87361d0a750c0bd1d4148ae33c87dea443155c3175179912222f26d4cda90af945b68e68da98d562dbe45c862e96d7166c2944b638d7613f427c85b7234e2df2511c465034244024e3c5ed038514465b8922b22f2288c53e89c716e2272c45c88870fba14445b7861f0c2e17345b580bd11ba06fc2f6819f086614745b186e30f221eaa5b9c0bd244114465b88a7d03c236a4288916d16e5144653e8a230266078428888bb139636a62a38da8822301b4088522b938e155c5b544d9893e186426c91cc82ef05440bb5229808a12ca908c5612421088e11187710d35489e44488028a23288c2e38510a44b006409f482d826a20b2911c0d70225488630e87dd110e06dc90fc5ed0a350a3e147842ca43b193c90dc5070e1a14f290cc8b311a1485e0d581d8a42b007409f52138f7e204a908c4bf0a7d483e821920d843a1ea20bcc15102f105ae01f84b081a7027c069416582d60592905c14d0332070a904c8b72262070a903c49d0b1548160b18022a3fb07440d5847ea3e719d425951d9a1ae0e441bf51c1897646be2818528a2f717b42945179944604c453e516d944629f409986131446173431788b90d561d242be515d82c604a28a9d15321ad456e37187a6a24718740999122a2871f2445451418cd612ca89ec04b225719e410549cb8c2e43da288d0f50a22288c1f689caa24f01242595123893e473445187d323e9445e0a891f4a227186c87b88bb19b743d48fa4b578d8213e258ec66b095d242e25f84f48a23144453e4907807600fc2c5490380c216f2480c4bf09ed05960b2802291ff1ab48ae48fb8922450247cc6cf224d23be30d8cda91db189c5ab48eb8c362c72472c567222d2376310911291b319f48bd41ff856207fa465c621227907e633281f8918b194c8e042e783ca0b9a460c23b224521ce11f912a838f189c0e3421983ca086210bc1e5042d0a060f382808507079c14144a38922128a252c4910949129e24884a68a53188c294457d8ace15f22bfc5670afd070e31381c28393) (q (ReplayFast.packedGroup 6 0x36a63098da88b7316942dc47cd853e4a922b5c15724a5141630b923a823b15ac08e4495892a1412249c4930f9912f624984bca083095492e500d85fa4e4a7e0c0a3266907e601e930483c7078c0fc4425868610922c4c5c10c2645b22a1c5d30b11131e2a18541098e4b727dec56d2361369e0d581d0928b369c4a2823f048a3f026f4c261040d36ee30687aa8bbf177c2de4da79bd2410411b900c918336346dd88c11f7a09046d34d9f8752367a949c4970932176c27d501da6624cba7efc1eb26420b04996497d900e06f24bbc5c311dd20a630d882892eb151c93889750a92154c4bb497592fa15344ba49958c2a1524281929324b125c64b887bb0f7226524b8c9710f6a25ca6ddcd8d1b763f7c11b901ca4e3125c24c9270a633184c98c9258a7c3067c47553df8bba15bc24c876d02c216f29eec43d033e06e28e7c9cb2222473a9edc135026224a293ad275038920a609c819910514f5e22193d6a7b3125c99e53d78272186c3e153d59dda0ec4772497b92d2127c4b6490b930625ec24f898e881715844854409881617bc20448eb8b8e23aa9a1c0a70db64d0a9ddd3d5277634541598ceca7770a849dd53d59a4e33c41538d0ea7a712dc1ac53d1801e005c06753cf808a4f3633887dea79727b46078555180934f667c8d3d056634aa9e4c7130e1e193a9e3c97312de1ed44b853c5984230743da8c1e991f0aa464753c397d22f943da8be6a7831a3c125866d040e003c11642dd81460b729dfc6e10c9d21ce0f28872a73b017c0454c5f98be4e729ded2d10d454eee14f8cf6930f1ee44c353b98e4e1eaa994c04326514ede051829294b7296c3dc8a56a76b010c1034cd59992339415b8cd4a7670f649d8c68f04554ebe9d78c89191e0acc63e53afa75e33c415c8cf6a75f0ad415f8d26a75b1ee454053ab8f722d3a9d4c6690d854e9e3368269007a081a9cbc25d272d33f645588ce98e301e43eb881896ef14645bb4c5f98be31c41208cfc98bf090c62f53a58d2a08ba9d1c4f1011d4e865528aa70f6a2aa29cfc18703b54e766788c67048a34ca9cdc68f045d329e06e8ca69a133424580539988da2eda0ffc65d03fd4e5e347805f045d4e563648280a72718ac683939308ea11ac57653938c562c042348be8a6e72e845d287b51745317e1238c5e9a0f4dcc9c94ce988ea2fa2630cc611a0e319c11b8cf098c3318411a823b18bd3186630824119d12e765ce80dd13a14e4e3159393172e118c56c53938c56115422b8ae0a7131a3c9c4539180be08a29c7c68f0459342e9c7939119d2090c6855391847a08d467e538f99e234cc11c8d06a57703fc1bf407781fa014403b4caf8bfe17cc95d4cad995e0c3c6564caf995e34aa9c5d38b19bd4e362e48c0295c7118c22e845715c54e2e31581dca71308b400d864ea70f29e49c2c7b914f54e0e2368b3aa703115c568537f88e6119c576537d8c562e4c56d846d17494dee4df937993861ee44e240fb868203ea9bbc05326cd34262328be8995b0bf41928321195a03ec6834caf85fa0c441858caf01f634229bac69504594dce315846108be114c579537180a6086a9b7c4d70d494d861a19360a6db016c07a536b8cfa1a929b4c05706464d9a10bd193042d4d9e3428218a6cb027c07953638c6e1f029b0c6290db61a5438b535f8c521b6c3448716a6bb029c881535b8332185c0db5359916e49662e09258a6af1ee45675355966e2ccc2a48b30a6a708649a8c6a5269f22bc41243c98d2a1b1207dc6290c56029c03280fa878f0f242ce83c6a2c3029c1a08296818700c4251916101854d3601590d6a69701ac032853e812b1b541688094a69319f432c92d3268f00bc86b534589ce45d28c8c05723214d0e1a48296a3231a0c1848379232208628d6c63123594d0643e87d8a67f00e497b533d8baa187c3ab8db8a49b152c926458d8afa44542c645b98b7213840ca533b9ce23f641619088a6730a5414d80a305f54cde01f866b09d612ca99ac2d524d53ece30f87de9b3b19c433a87a69b1b3634121823d048e36226c6cd8d048a08e46ce4d8d9f663632999cfe3057e39fa8ebd1d70199415600980cca04f409c82f8ff3053e421a813d02705420acc7e750279fbe0a9c8274fe58db649827e3cfc71fe63a3c15a90869f8f3f1c73c82b31c813f1e15f82b91fbd37162b187369b3f371412282391b3d371681382371b893e2e79d8f5104723e2a740cfc71d02415415f8e5c9d030a9c1548e809f8f3f1c7f282ad1c714cc69988ff105523a32998c2ad054e38fa997d05d1cca0afc7e65321a65e4c8472f82ab1c754c861589320a65f3a447fa82a920c14cb699682ad057e3f42996ce69054e390a995c239047a3f62994c673040d4c9e32986e69b5317046d453258fde230a93ac5c124e94c8e21e88ee823302f408c53178e924c5a990c2c31f914c7e0218202a4f749ec40540f98c3e1d6c07c8db8a63b1fd498dc7dd03694c6688881ba96df1f745b75317a05204e4451884f07814c568a886db0852183a7d9c23f1f654c161308202a55f0684957846526094c4e989931505560aa474353159fd20ac471c5313a0ae3f1c1618e5ca62305448edc5cd23b54c3e00e8146a61b438496d80caa37b17148de530b8e922272984c67304094c1e0208146a60b214c8d28408837f187406081bc836b) (ReplayFast.packedGroup 6 0xd9c1b68b58a683195c26a80012682128aa4ec68d0bae1d72149c0a70525526e2b9856d028d4fc62eb813d27e152666ef94978e7a0e8a8e1c61f2602470c3d2536f8ca61a0c9b754958cae21cc2518877103d524e135818d011552460848d7ca91f40a409c88a3100e06d299dc01101e93b5e99d8ed6a5eb0a5497a82988dbb1b7414c4329841e0ca2a46c2d3082e46341d3801d27d1522e01e94898cda0822a43c0570612086299dd48726760acc15a8e90a677521c73d82bf2675521e16082c3056e39c276bd4871dae38dc162933a9daf0aec76b54879fc2390c15c8ff4a483161c920548588ee0fdaa41c767079d520636e8294a8ff0e04a3ed3c90e5d51ee09888eca8f3140c2a580df0a5651de3168fea91f7048409f48238026003c1d28647045d101e0258f790922010c70f803d1af2011c7758025001e07a41d9811b07563e047ba867710463d8404c9477040a0a741768f7f0d9223ec8b787bf0506014402984071d763d3c7bb946f87b251baa3bc0431c3e011c77583ab1eea0ecc7c0867710463d8404c804b1ef200f46bc80250466099c12694771efa3d3c3ea887509aa195c02988b580f604d42524823808e3bac08d81e900963de40218e1f007a35e4012801105a608141198267049a3df47a784d50cae1a0c02980b528f208641e282fd1eee104c14940b58922207c4118877116a1f5c25180b500f146360098011082e0b4c8c654798466099c8978f7ca8ef012c7bc8491007a35e40238eeb004a07a408d87bf049a014c7a748fb8cba146447d5475804e194c28c947389aa128aa38c2d7227151be1a5824d045151b609c84471c114c8e0cf9322a5bb1b7c14b5299826620e291dc13311d9125624a8830938f271c23684551835271e5f0846317e517864469131138d14b640785e11122164c2964ae3a4762b8a1ccc5c1253106b60d6839887371dbc1cd52538b86494a806c5db25b9341e683900c9f7b1b7c7de4ecba0863b2a8f2d25b23c9163630d858ca61b15b498652478c3e491a47dc03111f52d8e2ec8b62a247171c89153598aa207249ac546b88b6118c5ea41c98aa20722a34c1351b513b5e15e8e3a9bf337e40848ed6a8bf15cc2b883a4a2f71e1435e83f29a5b1aec27c459b9a5a183a0e4c88d226203740e481c70b3645ea479c47728be23caa32c6b728c9519e2d483e8a8cb1abc327525b8ade496a600c55118014df62b8875c87330e649be546387060fd2a30c37106e62112a2fc22506b5494643b88d0938f03744e3859b0a5940fe0d0903ea443185491051698c9e447c8b44b6b8a0603745b545e1901e44c444888b70bc140fe06d9250a00b04d48dd4de19bc2401411b903ea2c716bc0af9162a8bb13142de41bf8866112c0df8510a8b711bc0cc9100851f46641478022887f10fc28848cd88ee2332a2cc1330af9515e21f9164a8ab377c2c785d322e9514e59b87b51675514624f8980a89f0b0c7bf52b1a5622fea412c8b1104947ce2c591f31bbd5136023820291cf22cc473544b82ae116c0e4404d8bb604f4026523b88c648eaa24c199026220e2a23c75307354dde11d9376a88b04d456154439b3a1f7aa20c44522c950fe0208140974b31b48ee446988d22e92a1ec475173150ee36a8428a873154c6014b5596aa103aa1bc05b004550d605e849f11c9459630e80c10375031606291650dd550ce2f8885e81e3019407844aba5b60332026c4ab120e4b6c977804ca86321dc4734b7196e2219a1dfc84b077d2e0e06e8503170606ea537ca6f06e6268a410c5c50e92066409c8443104146be2a491aea73311cc9cc542f88ee087c1c1835aa5f7022497d542d8ee231baa15c671095d50a638a8540a84f1b7c286510d8a964432a12d0b10a323a32243c499090d18ce43980530c65508e3eb8078a8432c7c1b18844a83f118c22f8bb2a83b1d6c6ef541b8eb61bdc3d65419a8322f942318bfaa83311542368c24a82f010c9fe47738c9219343b993e6a457012c91554159b3a12baa09c047041150460239138a81f027c078540d845208ac0348586a817139c48384b29f7b02b414d44c389863ef2958d2b117b1450627291408107130c04184faa76b19dc17093b4a81319d402287dea80f168c307466f8cde19c42c754058e06037c95f54038daa0a52a00c6ff06b54ffe145842ca7fb19dc10453fb8c5212fc7de52f5814e0d6a25ec4bd25e94fe606b91218ac24482911c06d24454c162b09304a7ef089434d529b8ce24a6a9fac05f011d484e31f9212a7e7036c0e3427784ee103a9f8c907032948ee22d845517792b8e571923b15e54fbe007801101e14fb61d383e8a7d73f843e69050a7d30a6431f820aa7cf12642b785bc9a73175c09d8d38a7cb16842d78194a7c739fc2bb8e04a7274e4c15e82a320d54e4e84c82b120954dfe31f86450d854df60ad8128a66b4c2410286770f494cc67098dff056e3812997d083211a15dc78f4ad38b4a2b4a91dc455247524a627e84f70cd61f7a442c05b0072023a03fc5670c32221203ec9290045000603e800100fd4c1638a923ca5bb057c0408194a55f11ec96752a588f643c2890c71522414a3622b8451152549760b4847d03ad494e30c928ca477114422b8aeaa32308f48c851e387164aba8c2c61d230946c60a891e289b3170c26c516d88ba4dfa806d00d26f9))))) (q (q (q (ReplayFast.packedGroup 6 0x535623d9216a9a7005c06641b78c3604cc0db40b9817a06d421980b8a9a31c0c3d9510d8c3a02f4886526f8c4a186c2b3819f0fee1e2493754cf8c3e183aa66d131248511d606d8475038d532e90081ba9707066405e854b1705532615e8dcea7e7117c9f946d9891e1f14049450d8db21432a5dc66b0f0952762ec8b5c99b7336c400547788d61c0c3c487b2a8e7176427e54318cee504a9ffc65728e50b9e4a3916f226618dc17353c1a0be40cc18a8ede9f774f047dd823f1bc14f060f582451bc14d3e10c934f0d454efe28194770a514ea637d8826a533154c92c4741a8be43643a0860e86530da4194489b826601d444d417381fa05ca050c0a101992eee22d84551775497e1358194a30f15c41d3517982ba07428b1c0a901e9457e70f80fd1af1030e26a80c2a277057c4815109845e060c2c3500da01a3ce2880c2b11f8940367b082a91c3d3e3e26f806109953e360ad91628daf1b5c298850c8f9b3e3495387cd208d3e367ec8ff5054a3f227c3c5c703324a627aed07d0de62152131c26322953d66011919927fd3d5e386923c90ab186c42a4eed8886185c3e14cdd84b64e6a353c0290caa13542bb84a524a21a9a666c191030216f2502c02b26e2471c86b440384be100a501c2df03f10e3ea0683df071d27ae32f82c3268d273601d814691b7236c4f5482f835620ba46dca030f72281244ad1790c5d1d8e3b1925f236120be23d9108904f1e4422587aa8dd71f24417466f902244022dcc90723e5160e0b4855b83c2074a21fc3771082466c9b44423887210fa1fcd18705cd0a16337858f1bbe174c914424986821a3c36241b38ade15c43018605277d031e28984d3094501aea65824907f2031c03581b30b060a142ad868f0efe1e0c21183bb1f22339c2dc44239992108a2dcc3d30d15156e2ad8f3b07a60fd22adc2850d1e0eec1fe83f502c20f4c66c8f910cd2156c361458383663d442c1877f1ebe031c1dd8f348b07031c79a8ccb199a160c1fe83f502c20eec7af86690e7a5274361458387fa0fd40b0855b8bb616e42de44238d160f4c79d428599ae0f4ca2f41b3818e3b947768ee707a61bac142406ba99609241fc80c703663b94773806b050b1c9c77c406b863e3ad46598cb70d1e208c32f8423045a017c0358d670b7a00ac3c1872b050a3bd477984d3020a144c251915f112a156c3908efa88471bac1ec8ef10cbe32cc65b868f10460bf419583371dd23bec155842310621f3c2c1877f07623bf22c1ccb3196e1cac1428ef51de6144c2c146eb863e3ad4347939704564e6c6b382fd06560cdc0278ee91df61cac1558ef5020a14943f241b3a99609241fc80c703661a3c37586e70cd21b0c413939b201a0fea413c6eb0d1e19a43618721063e477c39583d9075e3ae479f8f491e861ec429282828ab714942ad48238b520f7c34547db85ca0342375c77f0dcf0ebc1d98f4a8a9f17cc2ff87a4880f337c66e85bc8507313460d87bb189506ce1fc94cb0492031c1d78f34818f06cc1418ee70756031a141c66d0506031c77683d310460822141d0210366101c7748405063e3ad404e87271df21c8439586c9055e3bec77a8283063a149489d88310c6222c43834407875606ce336840303663d4a201c2df040906ce347831f20421c840d993c1045a0b8416f805f1c463afc7b28f9d1afa03f49d98f9306321ec44ea41b38cda0e0410240c78cda031c3bf820505be0b8c3d340c787ea19b42038f5107a23d5410487cb040a00940218f57053a0b2c16f82e31c363d347a98f5b0366146404c86c90806031c3ed8282880f19b4347831f0e4e40841ef83d907a61b0c7b18f8519b2335c75e8f8d099a1c8439583190d920a147c78f891f0e1ec42928513006a1974384943109450fe6a658f4f07f2153c1e984071ee5153e347866d045e003c10444078cda101c10443f99dd63ce41fc877f0a9d1a2e1c9822f00d216f21fcceeb1e723d3ca6583f907a60ebc7b943f99dd61a3c11783f9201a1b0c334854f87763e02124d4cb0b4e16ec3be824907c252ec0ca83f884931df42dd85a7299609240ca83fc89d3134c28984a3099f474447086e68493532c7a78ee70dd61c84a65868b0efa3d3c3938f5b1eba1b1ca618f5505fa53247ab80350cba01b43af869d0e560e047ac93a70a261ec479a84e90b06211446d88df049222ac8af88270e12128c3fd88fd0a9e133c3bc89cc89d30b0c1558e1b09d23d32375cee70dd61c847ae46eb8efa1a2ca648f570e4e3d6c32e8035070e1c9c395829d1eb63d6436385130dd6237c8af84a30ff613349d48f5ea99709b412d8f4ea99313aca5a51fda3fa1212a63cc050a9e305aa62c0170022023aa61c3dd0efa09c41fa54c185ae4e9aa5fcf75046a3d4aa5ec1011c3d4cb600b801101154c86990932d058a0abc71a54bb87c24e5a274c03909d152e60c984f301211f9604e83d501ca1f9441754b788c623b2a5ac66b0d85121e2ed84870046020427b54b38c2a155c87b54b180b64b5aa57c1a703a152b607781e124b9226e44d925296d72234898819916d54a2694489e0a957130427d54a98032007407a497d92fa228a092c3a11b4a04940ca54a7875641fa0d8c1210361529630986150c2e2acaa51c5491b5152860ab91a8a93f029c14d4b6f8b96185c5b78504a64b4c9408a5421a842) (ReplayFast.packedGroup 6 0x1ec341856904be3d0403d868303cd01ee01482a51e8204b403d82790ad33ce41268f4e84f3097c7a0812d00f6079e1298f34825b08cc096802905623d0414e913303ce09e412584bd81a2386213cc0d11c35079e01482a51ef104b632e935080f708cc03d8f6300520ac41528f41053a04b425e829d1e72387c75d803d01a501ee119802905621b2415281e71e820a7413c8315062e01ec0968f79097b098470c8eb9072b00e4069412d853a35d46a58d5f023b010c069407b8cba12440298f69119e234446b89470c761efc43b87d726e215a406393ff094a01ec03c8151072a1d9428785c7025a04543f487ed111a047429585e7097a167a7b4c65d0d49361601482a5055e3d043718b631eea097c6c24f638d06135432e8f4da6a221ca6c2c6e31e822d8c6c280431aef0a741014029a2563da432e8f631e823cdc371829d1bd23d34132825f04ce35dca708f6d0052537ca7194ea9e9b3dc432e84cd040608140098047007a19043368ee91aee3db41cf8875128e3d32a71c8d11dd2010ca71439f806a0e7a895cf411e6e4376025829d22553d8e7a08f3721ba097c7b154e390ee53d27b1d0dd1e823cdc14e8f6304c63db27b1cf411e6e0a74a2694e31aee3d0479b829d22ae3da4774931f1c3a51d443a89470406004c10082051ee219047a6c3b31ec60e941e183d31e9a086e0298683047e086a86ecf411e6e1b8c14e94e129be010c101829d1e823cdc37194e129be010c94e8f710cb6538c6bb94f321ba19b433c8f6d1ed253c4a7ac02d09aa12942ba8147003a07baa79cf411e6e538c6bb8ee9005245d47b44029853a3d0479b86e329c2537c021929d1ee2196c01494f1a3a2235ca7554ef8cda44daa75c233049a099c7a68f6d0d061354352402980520a747a08f370dc65384a6f8043253a3dc432d839f09aa099c7b654e39e823cdca61c26526a70a7401e8202a5e31c84978533580ba060c045406b8e42138403585bd041a4bc6a61835ca53708e4341805726a5451e01c94c5019543e6136877f07f93d0615582c329ca38726f4c29d040219dc89b8de904be53823ecc87d0fb201ea6f4c25f29bd36169788e231c3a0abc7164b639e6e3d1c1578f3c8d431a0c9a7458184d606241fe44038d4e16042018fab0d420aa41618d771ede1e7c7b8826b16c60ff41dd81891dd12d8e35384031f561a8415482c31ede1c9c2c08d7704d61e7c7b883bb07623ba47b18189024602442ec91c488071604353829d080607e46c282b11aed100e2c086a7053a19cc5598d77055a100c6be4ab3807a37a2350c5810d4e3eac6ba8f3705623d1c35087271e891a861588f470d421ca47a146a185623d1c35084cd09a23d0401f923e8d430ac47a3879f1e960ac47a3829d0e3a3d24366867d0d42233c455826b070e0bf487c88d90a4a3cfc19c8eb88b031a9c5598fab0b020ac41548b631e8d1a8632a87770d412d8e3938f4500da1e7c7a587770e523d0c08584d725361ca48a38b6313eb27d44f287b913ed4a6e3938f450f3e3d2c3bb871d1e9219f432a87291e86135c35088d110ee042c013806d1dca0e7c7a09147236e50aca3985b716f9451e50389ef1ed71ee4505458195663eac79b82c31ede1604774879f07763dc22c0cab31e6e0b0c7b78fab0f3e16024fdc515021627ca2c0c6a715663cdc1618f6f0e4e2acc79b8f711eda1ddc7b591471ed216041d88f63024627ec8e2c7850eda1da41d251479ed63dc424e933d228d3dae5598f371ee21a9c1618f6f004e4a6c7b491470eea1c9c7b6824509aa1aa4468887727fe14543948f6aa28f2acc79b82c31ede1a9c8a387271ed9451e3bb89fa9f573eac79b82bf1ec93eae15682a91e792acea7591c5266a1a9c8a394ef29c60ac477c922b1f562acc7d751c5a9d64cd49158f69004e1a9c14e825f0806080c31e866d0ce619dc8a38387001e3db47b78f711dd20bf426a8519292a0ecc7a68f6307a64712a75d4eb25e153be3398402a9d70a74353825f2611292e28c85771495538e33b8402a66b1a9ca718677266a100c9785335853a1e743cb825f266927ee4fd80bb017e2adaa74c25f22ad538e35394e3228f0a748a354e38c3e5152978d2f11ede0ab47cd52f1858a0ac47b246a7853a538ca728f7929d653b433994e921ba012c01e86a705463ba47b48d7702121e7c7b8857725e2236a4fdc9fb018226c2353d4e51ef253aca7186a70f3e38c2353d4e51ef253b4a7594e9007a352c0258e27053a538c33990dd1bfa15dc984823329de236c0878e290e361c947178e2b0cfa1ddc35354ef8e8a4bc63d192f0a9db53b470e829f1c3153b615a82a31e6d53aea7582b905463d92a75ce2305423872a74c29d2272538a7bcd4e529c63d8470f8f79055a1e8c7ba54e7a4a21aa27bcce1f05523ce41568f750f3e0a7433990dd1dd644e47c092f100963de4559c57711b602ec05f8ab2a9cb0a7406854e3853a538406894dea9c3538415e82b11ec153867b782a31efd537e70f8e2d054a3872a6ec7bb188122fe0bd8437917e123a13bc43704ed4eae9d58b52a4931994252924903c54bc602592f0a42f07840ee815d242d23b630d813308aa10e447651efa3de15f2a6dc44506c6123aa6cc1332399535e30f91b70eae4cf43d28049247d516630d94588da704c436981b496d702f45b587e92499)) (q (ReplayFast.packedGroup 6 0x256c9ef9277126a03cc0ee8ca68113022436092928fef48b49214599892e1fda0bac1751256186c96a41758c2e184c03e40938c1a1e9203fc599123e05d4049896b123a25044c992d50f12140c0d0862300fe202c87383ef12b925060ba89808b3305d4049896b123a264c3c4862b27be2574311892b033e260428185989277200c444910c923f05d449f47f7a67a24ea0bac1750fee1ee44a047f78fee11540d087b912ea263c93a815707de257a3fbc0930f72247a0bac62b01261ee44c7892d123e25d49ef925912be22dc45c845110b21f747bc4093812618ac0ba814b0b2e054445587f712ba49dc4c385d9131225e430d94510af51fde45587b9131e1fdc3ee88b912ea49620bac17500fa05d48ed92d4915724ac3dc892c82eb171c2ba8ad5125625d492c88bb21ea4f6c0ba40939156024c96a88ed1255024e0499131116e4c9403e897513954c960d08455029a25d493a48938a92224a455c96b092e4cf449d89210fee1f7449f8939117222aa978c7b912562dec96a498f892e4cf44c752d5892e4cf44c4407d892e0054010801f00364cf403e525b8f22496a4c3c5d50eda4f9a4c2c36b091d25ae4c2898712d54a562eb858aa4b718ac0d5925aa4f709a4a45515b8332456c83e52778eda18ac0b493e6a48318142ff85bca47b1b1c32f86e922aa4d3291dc6d522c1483e992862e9b7717ec6dd470b9766114c5fd47098e1218dc38551e18c2e473a8e9d2950f552e965d281b4a3570b7c10051478c3e45346dc84970c9d44ee30f8db8a267030405d89fca2570cd4362407b8d8e01ea1cfc65509aa0e7a885c2d3082e4fa287ec10d06fd43b613293fca07b17dc2a24f79887a460409c91f09a9703fc6a54f6d828e003c99d4f69818202fc4d14f639112146a42bd3d910ad3d0635e872e9c371bec00248578baa215a6f4d2d5041136766c8823b1f6d36160a890ec96d7152c5b54b8d82ba4a925c1c13523b92dee2318f8696e34bbc94e4b678c3a02f40cc927b21cd2d960e680f68f8f1f1c92046f3887a067c93b91fe838b066428286f303892d8e2e09322909b1d244264b5b8c5e44448c248438ece1e248ff88430f652d6687e8430962b465c8774ad7813e4352426d029087a04e44264ad599b61fda540c02d27fd29fe0e188b71407165c317494fa0323b4c18a9046929b06248d384fa800b00140b88a7f000a14440b893ac919f176435d927c916317348d84857a67a1d5c30f8d9d241d214e0c5817d0b79205e40b8a229013158491e47f1a3fe067c21e885f100a21523f3c6470d8518ee09c863a8ecb4c2410087a68e0f01bc42d463b8c364c2a316cb71091d17a630b88088b9f186c91d440d8c3a2e0a0d2c0bd1d11068e3b3815708b610d43c48177871646aa02ad11718da1fda002c5110e0e40f41f683f1119e00143dc85cd16c21d9445840058a2240f44678233129e25345c68b5f0fce18943b3845d02a2173c3168b65086a43bc1c5878910a6215c2068849000a17a40d181a521d20ef40bb87f10cc600ac02a934c8c5b14442e786bd119e2d7c0a8845d0ece1f9c3c8862d15aa06ac53f84432362280c3f987f50c76465c48287dd0706156c1e591f10b5216ec1c487b30f0a10ac37f8a298f3e1cba316c839033229fa294c62d0a511c1e28887072079272624789c924b1289642a87fd0fba465c42c8869078e102417f848e8e0f0fc438388cf8a22289c3dc8a288e0f14441f883ed0e0e113c46787b916be1f9c2e78a7f14071d9c0a88443236223763f987f521ea465c48287dd10d6520c8f888dd091d233e1f68b61171a1d942e688b1a51e43d445d8b812966273a455c5491395224e30a862e8f7f0dac38194788b3346a48ff861d0b3250ca383d1e10a220fc41f6863b0e0e2e348f083ed07e2144431d870716be289c2e787e71125173e51385cf144a2dec99e861f0eae12a48a687be91271d9c0a881750fe644c48cb90ef16ca11ec56a907d14fd1f9e0958135236e2e1a3dfca2712a216fc2e78a2516f61d5c58a47078a221ee45b08a2902a21c1c56b847b16ce476c5404765825604d48db8b888e0f2d842888a8102623bb231dcb590f722d6a2f3c5470e6513a620883a2897b01148e9412d8cd648a2035c33726e900a6035802905620a941578f410dc60a740968b631f2a53a47ba412d897a04b4713889322ad04b689b86e50cf2442a072c67d0d4a233c4a3831710e501ee342852501ca1c1c45887e680d700a415882a51e820a746c2807b00d604b42748e1f29de3df2274c25f04c61b94715412d805a19743648f391e8a1cac2748f4280d701ec6c2802905620a947a0829d025a331c6648f391c3235d47a2826b00724cd4a5c8387072a01ac048808f00be4bc489d406b8d761604035407b9b0a00a415882a51e820a7403d84cd09aa179c096c12d0dca080c01e8d4a825b097c09645e79e7238646ba826b228d079e2eb8db880f7361401482b1054a3d0403d81e71e721b9470f41e780f636140f386e50052361403d81e70ad20bf432e82b10d921b8c14e8de90406280c71880471a9637f41cf8875128e22ac4398e1b06660cdc71288d91c5d167e11f8f628ad30a741c3427987b2408a0f3cf4100520ac4a728e1880f700a47a0807b005a079c13c826b1ae909e612f81e7854a3ce4096c2651af101ee01482a51e82) (q (ReplayFast.packedGroup 6 0x318c1af81750abe347438f8c6306be05d42af8d1d1a4214bc081834b195105d6631802b0482273440c87d706be0a0c0f5917d195205d417a86750e360d2a0bacc63048200ac4e688190fae45f465481751a3a1c7c1a5cd1d18c60d2c6904175848200ac4e688190fae45f4654881b115e19640ba46818d061a9233fd36b1a4119d6141829d03d6320c17a871b269234822afc28303d612c433a82f482eb1a94341867d1a0a05d4690455d869e34821a5c02b0482273440a883f1026251c141829d029e0f246828d1706962572297c02b0482273440a883f1026251c141829d029e341412d868f06f20bf418886c51951053e18593768003043c120802b0cb2135c8be86a50d52157403c80010abe19f4340867f0ba2140c0a7887f111e14ba33ac56d099a135491643978ae215b435286a3072e13543ba8d231a3219d43ae49cd85060a7486b86630cb2348c8e78d1c896315b425849318ada15cc4e645ada926333a141d1db1a2647743a289310c0a180c2b885ab0b5a17d42d087a50e3a1ca43938d211a3614f468e87850eee0a0c3d88d1709d20ec4688522da8563462141c2831886152462a4ad589aa2b528eecd2323ba1e7c68991db800a0afc8ed51dd800a347c16191db81a2320a8e7c5710ada19a43bf875c926334348e791db1a461e7c4988d1ea3b7343400282b519060eec8868cbaa39f344c1598004a31b15c42b78667249d12c626684d5096234628bec051020601e28b0c2f500094436020949a828305046674185807215bc2b9809f286d05062b68573030a0502885c5a1280d2d961a28b6480f7040403d50ed85423a42826d04d21da396c1578e70a1db0b141589046a09b39ec82882ad2111403680682b5057a0a8c7e8500da01a390c14f8e68a01b0a9415b8e3499ff0ad415e8cfe9eaf3d5c60945798b8615e27efc1cd03b927ee26989fa8a7318a42d585390c1d3d5ea6e8c42940b1a14502493f83c624fc85a407b80ae01ea035c25500d501ee191809700f53b2e7498ff70586430a39cc76f0e713a869f18e7494fb53b480644af895e29f4a5d4175813e14dc032817496d7194c33e88c524321a92411c5bb10451f9618e87e495ab00b4a4a4995805a4d0203bc02700ed210e2338842806f00dc924498f8b8e5362063c65d018d24e61528938930746348854279869a09e2274c3d109d126062e3945892ff141c7ab495d84b64eca3c9c79312b925ee01e90ec85b70b6ca1d42ef85de4ca2056c0ad284d25ae05692dc86cb0dac1b2851092cf0d04362864522c1258e03e8eca8167124405949618bae491a4afc5cd23b925763b79446919b1dc446649598c3e506a4abc463273125560c682728fef185c3fb495382ae07121cdc7930735252e76b894a92a33c541548e0492970bec0024943807246721e4c48b22f901ae02f806a869f0d3c1e4493f8cbe435a49cc303013a4e5249bc419024e4562499c2b7057a3862498c2b7000924be008801f014e4472493c205040618fc00882989247158c39944cf8cbe4d32253c65d099e129a490c5db010a065248ec34926b9246e3dc8bd4922b4b2c1d08f849107382470282b31bfd178600a801b011a007c066891912d22494486888312cd01f62f0807d12be25ba489c61f24b5242e90b92ce8bc301f43ba89708b3310cc8de4089904e001203fc199038d01f603e899300fa25bc03e807f127e246c4958599011225722ccc07d00fe24fc48d83ef25e22472044d3d725a901fe03e891b00fe25ac00a801f0c8618ac2cc89631226178448e93df1326257422e892b130203342a580bd0f7e255c23d882f1d3225442b180891286081c0f68e3c8bc301f448d816f03c224ac0b78913002a008400f92d50aea04cc0a08981019a4ae22ccc96f00fb246c485801b003e03cc48a807f12d6125c24c89370ac6176435d84fb00da01f406e89311266166449c8551002a007c0668921017a49644ca88c30dc61fbc08c835f022624bc1b889348227112c964407d8aa201f449c85990c2a1704490862f017a230c3f7811280fb125c99e855100fa496449188b71186249c2f087ef0dfe044c08b80bb06be2b544a5407d80fa2dac4bf492396d6154492c88b7118617843f786ff249a045c05f835f15aa248a49bc55124e224dc06e81dd1d8524de24b8015003e24e42cc8937093e033475089209217246c4b0896b122a154424b8499121625a430a933d12da24942e080bd0c5e22e446188870fde44344bd89670bb21aec27d806d0226035c06f895508f6485c957490b9236258424b933d122a25ac2a884990f72263c4c1892d24b222e446188870fde443448585d90d7613ec036811906d60dc44ac882f12a5259621981b492c301fc4b287b912c1329e2ec84fa922b24543dc890c926303744984a7f841e3b9a296c6170332154406e852d0bc229fa56ac6fb0e5d262682e904d05663f32498c0df126125e624b80150042187c97f497580e2216a3fcc5d725b101fe03f891b0ff21eec4afc7b71325246e4b889908ff301fc9e346c181be14aa0bac34f01e901fe03f896f12d6257c2a886c1092e4cf40ba891b0c26245c0cf8139087a1fe20bac96b12be154403f8175239e24924afc07f12191fe63fc92589283001448fcfdf26411b0603f86c112e6249424b933d0fe225b2360c5dd00fe25ac00f801b121a) (ReplayFast.packedGroup 6 0x29c07a4add95ba041c0878d5e95bb35e40828eba95571c8439184fc9497292c230846315b9292e5d3845f160927ce1548004939b196412290d693830aa41568cf4932b2ffc61587b9185924c63a787428c67009c319492997422b7c5d68b9127ae2a22471c0291c5a3dbc1548f4691c317542de4897a0da3a9c1549006911f0a940818303127245dc1bc487fa5ce050a43ec7fd0b2e533240cc00f24491c1e09887068f5f067c3d7903e86970d2c6d04817827204c451f47fb802248523e3c1610f8e0fa23f0c5d50cd21d643c247ad826a2a8a335d2fd0e5e19a633586691b711a061af8358896b119425a91808cff3ddc11e8fa28ceb004c04746518c2e232a316c0db0c5916b602b868306124d3a1a5c34b2065168602394888adf0c5418e90368acb0bc495180048abf0bcc3e680048abb3b5c002454da36216546c2452f891e102427bc85910cd12d640b885e896336d411f9086869709147db42f58ae6461a176c47b24610a4e1a2829285a70634048416b89ce05aa141c31106f109f6363821484c30d0c06a420b860e09f20a0c2d30009032607f9190818f02c48b04033849e0352000c00119d6032493d800119d6032401e80331a1a15c42b685731a3a050468c80c7190625ec691893104ca32ec47185771a3e14645a1823d0766341468883d30749031e0008ceb0192031c13286e48193031c0198d0d000233ac2b68c63019205bc1418d1d04c2091c10582ed1906347c08482f52456346217ac51913290a0e0008ceb018e318c0198d0d0ada19b48e78267028a348c372914b0f96504c0078c8305da346465d8d1f0a3215dc5a1823b0766341468883d319b903260008ceb018e318c0198d0d0ada0a0c33691cf04ce051469186e522961f2ca09802519060a741768d191976042468f851914961fec43e81310fc20322141c00119d6031c63180331a1a3474123820b1906098414e82ed1a3e194c0a08d1909aa51d428c91d111c2235c8d686a484c33474105800119d6031c63185ab0b4244f468c84fb09aa0a0c3cf94111a46098465d42839a32320c0198d0d1a3e0af45bb426198c60004675913d1a3213540198d0d048e15b42bb839f167a2de443a824d128e300c682836310e5082e0198d0d18c6091c0008ceb018e010c17584b10dca4434105929d227a093465d86511a463464682839f0d0607e692886a4818f15cc2b886050c0e031c0fc842e828b099ca4440c79a2615c42b983a71a220004675856d07560eb40638cbb1a46011c0a283f1252d05060008ceb0ada48aa019c00119d6097c0008ceb00660b7c30386050ae215cc0a083a703f30e941e8842c82830004675803305be344c68880c7800233ac1d583ad197650c46914033800233ac01982010002097c6754033800233ac691803304be0004a268cea80670004675803304c63472019ccbb000233ac12f91571a3215dc0198c630b56168434e84d509f6031c98f8c82818f15b45bc8c2901822aaa019c00119d607e40008ceb007a09849fe86050bea0b7c17187ac800300040638cba8003333c1a580330282347432c8001031a0bd41358091099a0a0c68282390d064b4c4e642838002063413582830c0e16bc1c0939103be0f640ec42f5800206341a58ca90776348c01981411a3a0a0c0f58d0d05ea090c01c89cd1026251c25a8d0504b24e7225ac683290d0d2e1dd8d2300020a0c0f5834b199e12d40c282f4896b00040c6828300b6050468e829d0b4209ac996809116ea133464184b5067a0cd46908d0504724d2225ac40b01e90d2e00083bb1a46016c019856d007e48cc26685ad0282347432c80011a1a090c4e6881b069622bc682936b04b2157217ac2f10f3e0bd21cbc03f27990d2e0a08d1d0d0608e4000803f103622bc4098947050607ac2b68d0d290e32a41a584b5099a05d21a5c671030a0bd20bac65904721a020a0c0c71976473c1dd8d22818f000401d8140800316ac2d08c6302ea0d2c68d80c71952041400086670cd6347c68c84f70a26134c4f9400182ea318c1cb82371a0a1a3c0008d0d0e4e1c840d943978696346c63180c71952041402885ab0c0614fc0008d0d02ea09b401589cd1382270c40c854d2845031e63181750002343418f8d05046e00ac4e6881923a20d2c68d86050c0615c42b7856d0e4e1c8468f86e1018e519458e8d1886970004686872b02eb00046868c630056347432c8245139a206440d87d7115e0d2c0ba84b100e2320c03b8ca9072e19ec341855f1a0905d668e8c63005609144e6881b115e19640ba8d1b0a5e19fa0bac34b18c600ac12289cd103622bc32c80011a1a0a0c0858105190632a41748d1f26de05d22afc253225514be00087231a190d2e631802b048a273440d88af10321f5c32c80011a1a0d2c68d852f0e463482297cc630056196412289cd103622bc33e83968697135c03c805100a632a40bacd0504a644ac33d86a48003318c0158283053a09044e68813103620544a388af107e05d468d810f000234840a783791a0a0bf41878d1712ba347432c84d726d5000663181751a36043c0158241139a205441f881b115e206444b87d705060a7462b85650696347426b80010d521eec1bf434b8d12463463181751a3600ac12089cd103247441af828303d615b42d585a11a3e0bd40638d190cd6011449484b482eb)))) (q (q (ReplayFast.packedGroup 6 0x2e44ce4b81a3f2110ca0381391702444c05c89dca227054488b882b22261fd428a931a97032f3ca038d5702a2445c3a2911321ea151c4358b8117564eb42d485bb22f52e0622c848f29b60d7ca0e8b80a80f47e4a03541d8df6112c39b941b8efe1e9aa03c44302722f6488b87f50fba31040da80bd14112e56230845717292376221813308c21d9c88b815111b94ffe05e8c40a7db005c11853eba87e010400e80cca7d311742474b1588722c52476c8ed14b14f9e5278b7714914f8e4ee93d713754f6e58893d717b1275e22e845713ad4f6624f851a91db2c444768bfaa79b135431953c988fa05a40e953c781de4c822c1c47d0b054ece5fd8a59186a366c5a851ef90ce21a48cb86ab23dd4dde0cc85c708864dda891c15122454eb60d5847b0ab54ad622592b4944b0e2c0cf844314494eae37e845b10214e662e19434a633155c05e9318a72b2f5c2288bf8a6ef2e0c6368854886f116421b46f9870a1be29bac4bb18654dbe46082f0a6d7021c139482b8c3647d4415898ea6bb3bbc7ca85771f3d378e7698de3208d4d4601c94c501994446881891d22214d3e06f83288aff186c09c857ea69b0bcc93a82f6a6930bcca0b82f6a68332a48b04a47946e291c526819f16ed2c0e5778acf1b362c0a99dc0c129954ce61b6848e90fb066443e50e9a672157a43ec85510fa23ba4dcc9b927ae276a58ac19f08a24802423c38b21d24ab442385970b2a2c52900d20110a9336e0a681990266186c66d81b88df31be435c8736989f30f46275333817a532a629d3c518a61edc61e8c5098a7313c3dc8c52a6530dc4337532581ae242a990c15d29a94c7e0cf843903752db65b681b4a61f1114002491b92362f4a97fc5070dc11cc601d8731011d4bf62608716a5e3003ca6952e3859e034296ec6090c1610aa96cc5f70c121ea227bc19f28ad09de27b8276a5a74b2c91781d6a59321648c0491b92362f0a92bc7b9158511d692b8474961b1ee458652c38a8a01f261ed2c30f7230f2961cc1f0f6a30825c4cbaf105e2e22957c8bb21ea22c2953cc6d0a0930f661087bb18a530ee05d81b4981b303461d8c3ca52702ec6fe4c3b8f7230ea93bd27725263fcc1628e40a5270b041618e8ea4ef3ab480582bf217d458e20f841d015a183a29cc0670b56183c29c916285e34a8c1788844a4eb010ca444817826616223d6c8170f5a283a48fc0050eca247a938c81d0f4d496e87283f2a43f487c9d55251a4a21eec3dc8bb4a4a32ecc3db8bb09673514c59c521f8f761edc5a8507f81964c1a32ad21f046a08dc32a442f8bf610ba723ce4720fe0acc15a8e94a0ff4ccc8464e479ff23f8c15c8e4693133dc47a5829f1f011f362eb81890b710a864c482a1054e1f32150c2a11fe1231e46380049fd30eec83f4d1d9bfe34747814e399c723f5c15e8fe88fcf19043f3524f8dee4cf458c804916fa48fa926ceb307663a1a924c0431fc344e494e87a6929325244394fdd80a61a0c96146559b6a0a9c6d545ad8caa1ddc2d64fd1a0c60c447674fc5a42a0d52150c98905423f723e6d05d053e421229ec499093614f403e42bb800a1f349248fc505420aec7e84fc59fc20abc7e252498f9a4a9c16093eaa09b413400246dd814612dc36e87aaa1b7436c54d5247a6861c544b5853ea4670e5c27a4619a44a193a2bcc6190af148c62e89448a45b1ccc3448736a44b187c3c687530f51487e90f9013053e406290fc2b3054e404290ac71500fa4f22904c6fb25c547760cc814d19b606da3fbc5530fed43b6358821ca09b41348ee9209054643b2904d1dd20c20ae473451dd85760af41528e5ea0db41b478151db8612404a8e8d1770285473e2b694ce873b1dbc011839d0e85463e323877127d945f63cf879b22f946363cf8ca8a30f03045f7517d8e8621428bbc21d2385459600c800f028d25f609c861b12fa40a2895d22f223940362eb910c9edf00a47b7900d1efd3dbe0148f6ea01b0a7c7a34933a01a24cc7a382b51c59403679c944f1c3d32a68068ca8a22302ac0e8510d8c3e36e689e8db8a203187c2c75053827204c452a4e6da0a639b415e9074a1af435c15182b11e4d435e70282a51c2536e65b88db88b9f11b42e74ca99952435c1619100a1af38dc1558e5a9fab391c1518fd4a0db34441528f08a0d31e7c80650558aae2d1a81fc68d0d85032e00e801301953db68b28ed7a222224a682cd051ce5357e008930e9a47028c0f74d2186de38da68fc6ad103934761518f0096ab06845aa8a229a371d3c3aa86bd28f9346633b91368b13127c2a985889a2f0e8c1d0864b231d344e1558f269a233c6478a82b71e012e9609885d1174934361af810f020637e2682ce9d056e38f2675c7fb11f64aca66ec2870009333e2c380d499771e4417482cf0f4e36ec21791d51407007482a48bda9523db205cc55724b204e445c87dd01711fa6a59814d2411070e3f487ed226222f450181c2995340347f09051055239ea445c0bd100a222c90f9184990702f430e94ca98c7197443c84a2886b110c21a8a9897772eec574845115e10a5614b896b052a06bc3074c57a9c2537a614cc2918ae3f2c1588e3c98af0b0c1558e6098533a7480082a920d12e9e30f941c96f305a423e923096ef110c09c8855168744549294b3d8692016c29b8b1c8947197401884a2963b) (ReplayFast.packedGroup 6 0x4d5a02ac00d00b20fbc02a861b15c60fc49f183cb05924f5c593813906e61cea1e5caf315d61b2c56842c9a7ae2ef202ac3ef27b60fc41f78055088606642e0861b02724f5c42a88ef164e200440187dd0e8a21ec41a88b9256a47343178bcf16c2144c28a81ed06da0b2202acb09017226ea006c059001a01541e5874b08c61d1c3b687b9088621f43a288dc8797016400680550b8e2dec1e6876d07da1ee45778b03264605663a28b7c80ab015451c819f087215ec476405580aa0f2a006c05903b60564006874b0332118c3a383ed0f7215d40a18139088621547788eef0fba11dc22588692842123a250c6fd0f8a4ce2006c05902b22dec099805902b2076c2ba800d07da050c3dc8acf08863bbc225817103da3b94984913d0dca3be47798dfd0a322c1a006c05902b21ee4573800d160d05660ac8a1d14b206642e093d714661db422184a10a1d05669bb813303b615d4415876d07da050c56884431dde112c0b881ed1dca08045be815890572c440998aeb0886444c58443cd8f720f323a5c7b914351d1e3dc93d71461056650e8ad11612226c582415388c2118c56f409b88ba118c573405980b2026c1f783f102b2054c3dc80b9168e0dcc5e78b1517e1084e3c392c882a705641f883ef01361d1c0a984430c3604e43a58373091e1cec43487dd036a02f45f7415982b21ee40ac83f107de026c2ee861b042607cc09c844301722f3c5d58b471aba116410791ef0e8a211a109c1590b820fc404d861b105e4c849e3946102e2035c05d920f0aae154461c415987e20fbc04d861b02b220ac47582130272110c24788690fba06d405d80bd02e24ad45d48bcd168a1d1410791ee908f4ad48218171070e08ac06880bb1c9520ae4179321278e51840b880d7088a02ec09c81b510061f743f6886927d22f447f58bcc82b305645a8882f26424f1c09c844306e605c406b8c4b017606d440187ed1fd631023a5cb2b0fe22c923a3cbd917f62d44365c3731629084e230845d172107ce1b9836b164105665d98bd906d6116409c8443091e21a43ee93ff0369054e22e84571771026e41589c507de0fc43dc89d70c4a186c2b39289121e276c488844313c2270c42191a9027247fc0cf878902a60564423885d10be1d2c3a3884b225a20142f883bd078e06f4365809b03e6084c8a149d3a42a126c933807c938b20ac2ee83ef07e227143dc862b13a6276c4e189d50272110c1b3820f0df64ea422592b50bea27e4a0690191e1e40d465d91a71c9e146481749d582e2274c4ed89c3027211146ae88690fba06d44e7c0c113f127161f883ef03561e442ee8b8d08f620bc990818702e21ee44ed89c308ba04e41b681ed1e423c1c19782010406452c2188013238920ae527882b13aa278c2298a2507de2772415ca4f07de110c09c89d50c36277441583f1138a083c6ae886923de1f743a281b5256a44cc4e74b2d8586388a527ca4f0886278c0cf813910aa1ff4400919710960fbc4ee8451162a0e2c1e383bd046a0fc44e24a4f9412170441793c7139e28042228139226627f4526ced70369291e2a3872c946f0e140024a27817a438a510cbed165a2fc41b9870091d70dcc1b58b1e9057277422c89d4801b110c00647018aaa01cc08c46878d76102a0bdd0b91fe208e4818405980b21c043dc870102f620ac4758745027215d40a18a3708ae1e2421c819f0c36291c47793dd0d760fb42ca87fd14422414343873b0f661bec4c0c35f24f123ae3b688dd96fa291a415c17b0e0220ac51b48818c1a1e340e888ff109f16a42dd878490571fc4518473b8872480a380c17b147229640cf84390af7293c98c899c8a1f2df49f344a18e8a23ba0bdc4a10f72128402ac0550886171c099857b0e8a260447588a30d56067c3e988b917e2143c44986bb0bb22fcc0bd806d24f915ee3b685c702660fb45be850f033e15ec2c4927313ed1a1e22681710eca07b4782457b968e366c616450f97e216245f640558b8e04cc221850f033e01545e7927313b9143e0998bbd22262fc2250c13307960f3422184a10e8a260447588a3032e067c438884f0fa6160c5ca83c102f6123c120870089430f342ba814309421bec3b685c70266186c5be83ed0d0e1cec937857b0a1e078477c473b97d6226c59544a188861db4099861b089a0014250880110f626043a28b7d0f4e1bdc1f682050d0e3c1492981ed167d1c061f68b2a8d0f2fbc6158d9b168912866b2918703690f3622185c70c360f345e68bb9033e49bc2bd8b770a0612745e58bd109271aec2ec840a879b01540068bee87972fec0cf843900aa23ac5ec87450eda2df41f693b280b32e0402c87b923f229345188443027215d40a183cb144e03040da87dd10d24fa41b8899a8797112c0f08eee80b32e043dc91f91702110c09988dd001a01643a289811146201c0da80bd13b501662e381330c364ad45af80c1036a200487a887b02f64734929806d093a2f2c35d85d923162df2006c5c70266189430d85671aae054488b876708ba448c41587f30fea1f4c44084910cc212848cb89050fba0f2ca4183cd037247c439d80590d0e06740cd87b3001a450c380849291bb15d40a18133179a054488b876708ba23743f987f521ea2ea48cb89050fba21ac9d6847b290647c49f48ef1041a1ecc1af81cb28012e065c08a59149e)) (q (ReplayFast.packedGroup 6 0x175430f8757236e4b9c3fd8019034e047c96581d1079a11fc07a876d0b7a131429c87e104390f3623e83cc89b7110c5fa891b14a6050c22b81311de211f41f68b4b11d601bc45f41a584264b540d284db02ba46dc3ab861f078645340c3924f0f4a183444081d30a7f066c23f44dba36e4cf402487570c3e17541e181e10afd0f361a883390afa0fca0d2c44317ea4a048ff8a53234a21a49f483730349084e22192d511b6278410983cd07de276a1e6d1b702561d5c30f85d5108612cc37f835f0cd6410c8a6821d249e470a109d1b7267a01243ab861f0baa278431581e113364b9c47d9281023e4b2c0e889db08fa52a43b693fb0fc20f34a6b41f3806a003428e81f304261ee41f78bd283e714743dc844311b6084c26d8bad06d611743b3848f10ce21a443689050fba1fb40f98c45181a46142f787b30dfe14fc2a693a90bee20241f88c2f0e022d2a2a6c8db170e02ec06883f116960e1c10081ed1c6d14fe5d683c30bba0fc45a5820f108d07ce46d821309b62eb41b5845d091e219c41b81f30349136e41793c72642035c3dc844308ba2e1c6228371091e21b43f68feb1819084e28e821303c2234c3dc8bd2842714740f088db0f72084c5d6844306d6294c22e848f10d21f740a181311dde06d422580bb170d084e22e88d308f620bc5c383711eee0e0c1f941f38e064d3a0cec1ab05d900d6006803509b6175430f8757236e4cf4095849703e6067430b821307de27745de83f1229a410c6b28b27030e493c4018bcf06e6470c3f680bd0aae045406b88808427185c22191b702561d5c30f82130a7e359422887fd10b212cc8c083710f0e001437d87a48a7f4cf424e8497236e04ac3ab861f0baa2fc41f8914d2086493c2ab8b7323861fac10e85431441084e30b933d092e46dc09587570c3e17544f18d6508a24534821924f0ffa084c8e1419d89b607cc22191b702562fec50483ef17b20674259c451091e1cec43385e3259107ce8db933d009204ac3ab861f0baa078425986170a7e165422192e711f64b2c227854d1aca1f7443488b9091e170c2c183ed03e5170e51994b3179d15368db933d092e1d5c30f85d50a9a2ef22cad1b7267a01243ab861f0baa0f0c2bfd2e711f6047c96581d107e611fc1a883390afb4cf424b91b70eae187c8a6924f1e8114fe30b933d092e46dc09587570c3e17544f1899d1aca200487a853f13ba15363b6914d2086493c3f091d0896718ac2598bfa89b7236c6068c5117ee187405e8557263e1ff43ee84db232e22e452a862f0b2e16541f790ef17a900d600680350a3b244c2a644a581be47a20cec37307e22d420cdc13b027a48ba06cc6930b7900d622188db181a314401a91ed17a900d62ab80bd0c3a262c4c6857d14aa15fc5d7836b08b2123ca65886910da21bc2f6819d03361f7444387ed1b62222c28e81b5022a232c32e8035094a0364936457f85fa4f1c9908b89188e035c1b891e88afb18742bdd2af21ed15261f78a528a7f173494744dba3c217a42a9854900da30c44678c468967310430e91b70256359440090f50ffa465c99e80490eae187c2ea856d14b24b9c29f811f17b21db43c287e109b612ca2a6d1b70eae187c2b6862b03561e443d286d1249d14fe228854c8a1f14fc03e43cd8f1e46dc3ab85d50ada4b9c08f821d16321a343c243cb8f22535a0d2c3f11695026e3119238801b0f343dc83cd0c4a00340d284350c36159c5fc8139033e1e2422b809b161e35943fe913110b2241443281c72486103c280859d0f66149c18e8c4924a24c1461f8b771865026e1e681a5001a2fe422b8139086a186c6b287dd10d2281c04d89851761026e0068a07034a0f345fc87f117ae026c00681a5079a2fe422b861b02721fc45eb873b07830dcc28741a5834a1ee400683cb034b0f040068443034a2c3c0cc88550ffa44c49f98a06834b06ac0068c55078211843c884430af611e4503836b0afa112c2169081187e0b3c0d2457d8782003409c844318aa11845038b8b017606d43ee886929b515ee0068c550782110c09c8bd7187e281c1b580bd16da4fa22bad4db10d21f740da80bb140d0f0622183cd0f720f34006861b176204e41e08b0f03324ddc23187c310aa295c43e8bd70fba1d1443492b517164ce4287c3eb169d0f060068139035620bc5c583c1278e4c845038c4901ae0dc405d81b510061fb47f58c3e879b003462a83cb9eae02e450543c1801a0b262c183f683eb11742318ae882e306640cf8af08137003452b94ad24de31242818c3e80b3176c97d405596ce310a006c055001a01640b887b90136118c0cc861b0aea110c09c93d710aa1ff41f7913110b224142408bb9248601fc3c4859d01ae103c3d98275063a1bfc49486810e7505c602a8059001a1ee404d8463033204e422193d710fa21543a287fd0fba0fbc95a913110d22d7c5e6924301822ddc2cb88e51796127435d8b7d21d64ce459240b38df6044a04dc3ef01361ee457787f115cd026e1f782c90c361ee449e809b15ce04e422183cd0e8a1dfc0b885c313720dcc247920110d247bc0cd87dd10921aac10881b5078215fc0fa80b282e3110c09c82330c360f2c2be86fb114605c44389338879b08cc95a8171160e4ce40608b6c87971d9c22181390c3615f44778899114617bc48288710f6626049f442c987e2) (q (ReplayFast.packedGroup 6 0x61c969443580aa00d40068bf918aa115c0cf84390a3e320c61f43bda30a30fa01bc055006a00345fc8bd7272a4602006c035001a30f402a8035094210d429482c90bae015401a8439033e187c3dc8549006e377c2c59497093a2f6c3118451071611fc928909f06d611341fa838520f100de2a487b9087210d430b8035001a04ac6b287fd1002200c3ee88591096222445c88cb17b60e2c2598451077a43fc1b883731eae00dc2f58a268a931ee401a8a0a886b015401a84a1033e14a430f82c902ba00d44b887b9141610d49f883eb16a60dcc2a4844f08a64b4c9284435806a14a43dc8a0b033e015416484350c3e175c2ba845324a2061c2c5849d0c47188c61b8b691eae313449d91848c471ee401a8617119622e43ee9185188515d601a87b91416067c164854906e60fac5a94549806a1ee45058055086a185c9998f568a5300d402a84a100aa00d42948bbb059210d430f81dd0bae185c24087b917b62c4c1c587c31f0a04aca4c4529806a0154250803500aa10d43dc803500aa05c430b82c91626282c22a83eb16a60dcca6580bd1885141e3dc8b1289431ee45fe41f38d1e318208cc1f30ff9015616480350942175c02a81190886187c3c893a9000a141c05d837103ba15d45878549033214a423b862d24a115d608c850703ba128401a80550c3e4ea400280bb0592175c88687b907d62d4c06881ed1c311526587846318a914a69c5930d1c49141e25080350c3e4ea400284430232141c92883630a3e185c3dc8b130332117c99d8c428a3f00d45034507806a3dac250803500aa187c9d480050f224c043c9844302322c3c62a92150332118c61f94410ffa1f74898886900fe4ce406b942f169d12d6314877128b90466164805502c212842eb856d006a18ac0d5847921ca04643dc89910c3e1e443c993a90c1e4434002930d096a494429c896b08c216f4614877110a112d61648055006a04643dc8a070942187c9d4800506e2264487280d703564f1c0cd8c49035a30fc2a58b79277e01349ba41f58a6a16f208cc05521ca11e416481ab0c56058425085d70ada00d408c8a0b0c3e1e449d4860f0a0212d429c896b0b7a0f5c2184119806a315202ac4a1006a015408c81f50c3e1ee49d48bd7140e2c3c221800503324ca208cc055059212842eb856d006a18ac0ae81ab0ee61ee45eb8a070886187c3c8845d0c1e4ea49808501000a4c3405d8371091e21a443787dd110e06d4095858b1bbe12743a9811924a214a46248507187e193c30e851f11161c4434686e3148d14a601a8a070f7e30fa08cc47b28c639ca02ac03502322c4c5ed8a0b0886015208cc2c90942175c2b680350c5606ac62a8bdb1416185c221861f0f22183c28084b5176a11641b5848f10da21bc3f68db10ca230dc6218557094a04644458c4d00da12742b08900896b185c01a882f26424f1c5c780d7189a02ec1b88551241e04542c985288943003401a8c4e859300d41648a5a879b1bfc39942c9879a1ee41e682c9006a2c3c2218131096a52da1e6c2c9006a31545898443026204da164c03514b6003401a8c53088604c416486170f7212845fe8d650fba21a41e6925108a6123c1b58a0a879b2ff48f0854726222f6c4b885830c1a0f341c086fb245a1ccc38791c2879b2ff400283cd1885128601a82c90f7204c4221800d18a6187c9d4800503c2282c46980bb17b606d463688b0859300d40988c550592494423084a117f2281c1b5873b096b187461f4277833e09dca6d44a1806a0b24928813108860034629861f2752001401a8c5508c215d2164c03518aa2644098844305922fe4940845717ae05a423e81e125a63e4c778844d0092010437d8fa11c4a3e9428c8c3e859306ac16443cd833e173430b84f71eda1f7462688b916d243dc2a98c36878f190c32689d2850f112c00242818932126c96142118b52156a097c757025d06ee88f8b590c9d02de22d866e806b00d405b85d50c3e1d5c8db933d229a410c24b804903761db41f7857f16fa48fc8e841bb84224cf43ab83f10f96125c2ea90430c3e45348db924f030e470c2a786090c1a1e443a081ba84234cf424b85d50eae410c30f914d236e076c974924f238647443c8867903771204571811283471d5c99e8497025f46dc30f914d0f22493c3d241139f523cfc1d88f84816f003401a80b707de04bc08987b9088629548298137a54e257a097cb0d022702dc5858c5108c615242218622816f068c3dc81a3050e2c34221946b0332303430b8bd5131a262c37e8eed0cde202c4069131025e04dc1af87dd234a44b443383f1288206ec5a68005016202dc6ae86fb175e044c5fb838b096a10241e3878b0502084437542878c2e2c34a3587b9079a29520d1cb0b17a6110c0cc845b0dfa19bc898835f10ce31440d18bf50c4a0fc45a584a11aba2e1c49486fb256a112c14393488c4b2c2c5298623a8f6170e30e8c0c894311145858bd31696116c25045959ee63e041d88f388aff17543ac86b50f09153603e8629130d136e2ea8784879b110ca3d421386861c5a0f9c85923fd0696a548de6806b003401a81f30f724b5410981a50eae46dc99e83cd172a0fbc23f83f10f96061c79f891507623ea21e6d1b70eae187c0cd914d030e493c44087a4834b084c0d283ef1235084e0d2821325aa18ac0f084db0ada) (ReplayFast.packedGroup 6 0x98225bc66705ba017c9cb8821007212dc8cc88f29043097412447eb80be09743f548098d2a1b6c29b8716900b06340f042e985d2034230cc6730c31200e27291748fd700e49d1428382060a0a0bac23902ea4b444f547e18ce60b8c55940c38ca6146406146718ce248a23e2c9a3135a1c0c4d94071934228340388a748f871df434547bf95ea50f460447938b8e2e0a067c29d019d1e1e3c3928d153611745464787952a2aa42338a8e8ec71d8c229846115351d8e541845715151d1e4cc8a3b00e6287a070c747173a036c07089e88e8f26dc57c80df15b51d0655c849f15611cee7de91448e170af4775466f9bfa389c2bb8e308c5b41b4688829f1a25188e0148ef88bc7388c2a4c2b51e7911467cd8b2d1e79110e2eb913d16e2079a107c20f1c9510de72183b11d0d09de70c8e3111c60ec420b8e20836b003405d80c113cd06b67fb8e930552418a0cbc56d0359052ea488e2281f303e44df807513c903e6038806f165d02ce88f874680ab43d48d840358ac201549fd400d81664c3c07c8035001a1edc0598005174a0304a6e40358c4602cc002800d0f6e065c22180f902de00d45888993029611345fd819f08a246f45ec8c5308fa05a42c19225034e36ec4288225231d052e07c813102de00349d6814b25d61fd43ee81b5018231020cbc00d0f6e2ecc13b80b3000a0d8c00687b701f212ac5fd81310e76178c0cb4277801a1edc5d980b3000a0d8c00687b7088603e42e8816f162204c413b91f917b109de21b928e832f114c13b41539f3a0c5c7b240b38c46054c0cb800d0f6e02cc2a484551621054e311819702a6152600680f90ba21edca248b1082a7507c0a98b10832f188c00687b701f205bc01a866f088615242c181970262264c23e838102d2078450492d307fa087c0fd862d01f2216c4ba806d186a1afc139466f8c4600d407c816f0a9247e400684ab0f6e49444048bfa8c5b1874620445188a203e40a8800d0ba21d8a0d3c163034e156a059c035001a1eec3db80f917f60e0405993a9105e02c430f8b1123ba314a2a4c0f902de1c2a07cc623001a1edc07c44bb82c21e442b685d70f26256425a864e81f303e45044439a0be42ac1899032881b472c8f9419b83fa001207cc0f90f7e10340cd8443283210e41b98802887300340cc87ea881b03e400692b1033503e621c87bf001a12ec0b087910336264ca6e84430cde10346288c4b0ada175c3c980f90e2a12d4327885105224bfa0cdc19b162112ee0cd8b1108864f6c5ec8c512756187c1b88445a752001221cc443033610e41b58bb2887300d45889251283e0664316419b801a1edc0cd42ed9b6a0b1e07e8ed28337188c3df82c7087228241b880bb088a0a743e28c510bae066c30f910d05da11340688e3b07d607b45a842ed9326057400681ab278e4c8401b8c4b01ae53741768549009a12ec61a419b81761f1462885d706e2111414e803517b20fd4886819b089a2fec1c5922507060e8c83b419b81761f1462883711326111414e93210e82066c06883831ce238dc702879f075e32a420b8e6e8873188c21c4741a78e01f499085d70c3e066c6ef4439858e1efc38280050f0e1bec1c08bfb033e10e44c9847d02ba18ac0068035237a314425085d70c3e2e9c6ef858b0ea61d04a3f9215043e089439984e50d851e1e504803517f600345ec92c718a2175c37d838113260fd43c387150e5e208435891c305124bfa3c3c03517f610e40068bd9258e31442eb83f508a2067c4c987c30f0e460442f88050fc1208630f872f0cd643b23e1c61f0df60e043d280f90ea651fc90a86bf12451c164178004858f188c16342198432209438244f78176273a163c7c30f7e0b1c2558bfb17660034a6d88690fba13dca6e480d8f3e1e8c8f242c7901a0fac50480bb0f8a31442eb856d101a06ac5d98363088a0a743158bd908b2123c43487dd106606d409587910c3e4434986860f1bbe25ac163918d1ce10b1e3c8812b0356057492f8253058e10b43d58e5f039a1c742b78df6858f1e7c61481cd08224c4c1d782c71c660c546f7480d801a11145a881ed262e31442eb8bb306c60a743158a09070e02ec3c8861f221a4c3471b47c38c461f0a404ca0906d6443c43487dd033e10e43f0800c90070fac5a847c38f8600345d98a0917f612ac1b58439033e1fae24788690fba1f868c294dc8f8700140068a092752187ca6e87c318a11f160068443291d1f0e22180bd291e00323dfc00d0f6e00343dd8a588b87186c2e1478ba44e46123b9c2e500091d666b78f2f0216382a3a5c6f900091d1e450842c8e831bec2b687530eb651fc7e2868d051245da385c03507ed14f615e90fc8a3f180c28f44c78a7a131a2d7c5af10450f1e24c83c68dfb0b6469146eb80562732251c51909451b5e3b489308d97186c4c7468180ca51ba337c8210019190e02291408c4b15844bf46238f76003201ac775006902d601380b482ef11940bb40e5847e03922bac18b129915262a593be8a5316d47c6443f861210fa28fc5f70dad12ae5ca870a886b0bac06843c18cb24a6a1dec06d1f750b2693f915f0206352a0d6d0e1095501562db876f243900de09d81ac801b00d402a800d0a3e2fe421c819f18aa1e24164803710be20141de42c9859200d4006851f078210d2259c38101a5128609e816108fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3dd2003c93b02ce422401888ab0f4e253484387370dde001c488836b282e4ff43e5893f1ce200f484180c31da5001e0188167127622ac3779089129a421c3d387570eaa1dd446f82f7000e22fa46fc2330ca6239489b9047053a43ec46f919f0d521a8c2668683246a4064841824f09aa36d2377c94d210e1e9c3ab855f117e1a54388901926561bba4a6c6890d7a22fc1b540c39b6a025c07e80c2915f08dc6da42ed85da39c2251d4170f4d0b1e84386530466158c26686a511a221dc2519083268a138c6da8083058d1bbe844855f12963f647f294090cbe0a7484181e310361f3c45786ef0dd2144c31b90850e3e421c35284cd0ac524fe1a78b3d203208fc6da4923820a3b4a48ac0a3258209ca488d38714e50dae49187a682cf1e9c49d81670eaa00c43a7921506cd059e3d3893b0eaa00c43a7921506d622ac49e87a70eaa1d3c90a89150d2a001c2af891105ed001e38886950f4e1d5c39b8563000e48ac0b3400792964dac00349158f4e1d543a79215117e157c17b804307da245249eca8915161ee4542418f925a1ee4492417f831e05fc2de436b86d649a43d38031242a1d3c49dd3a112761eec3dc8ac892772b14498c7b7158d22ae455892492533e6c7ca85131f2d248e2af93490ec922fe36d927086d70d9c35e88bf27420dac928491b8abe1b6c874490fa5820a0a1b3c90f14de0dac1b389a0922b03349f6891092270a2c902491180862394066809f060522064678880921f2a145398369135124064808235047a3fca480cfb7048640ca476d25126e51a4685c90312162195c35044c38bb223b402585d9295600f447641678bb20994a5540838db60d2458e89010e2e059c041862b0d22130c91548fb91f642ca480c349236523ee76d9191205d23ce4e38af891db4ff482148eba4b6077a472c2d51fc92376348871686070c0c76782ff1d990c0e18191da919f043c0848e8c86f30de46e581071ac51f0e3e18ebe91633edc7638ff30b5a3fe2109c6db0d2a084a42dd2190d45200e01e939c842b146428b908310064212018c21510b622c4844908b0d8e1ccc39786bd1006420c336877f282649d48468f1f006239c2458c72f0e66216c84482151162200c84192751ce2146455a8ab70f6a2ae2458c21504ce1cba44dc7bb156921f64b8899312de1edc4c842198d0a0862430c7850eda0fca031c0f300c621820bbc15702ed216e42d872e80f3009c03c40f1814e03c242dc85b042a1fe64bd87a6894f50c43fc40318a3200c42bb84a690b7506c44d821510b60bdc39988b10ac61334272887910fa22fe4d889a90f7626ba43ec871049222fa43ccd531b9e374443e8dc909461b1c28c865d10f122fe0848e4f1c4608ec5b28e8909162ce2458c66d282615848ba86c30c8e1e9c3fcd2970ff20ff244dc2670429222e6a98dcf0a323722440cd53021a0022438c8711aa603fc6b142f785ee413243ed4c91aa521c608181091bed216e39782150086099c425d3fd0f4d20de123823b2065018e03180f2861713545b5414f829e0c2c8c947c3820635f23c1c68f0f061f0a40acdad1b9e24e46b145af9fa20c141818ee28623417c6e690bf111e3b7a10ac21504660c442d7883720324cac843873309e2205404848378b5e017c4a5803906220854119808b102b06347ba45af862236d4188908b0abe3f6410a823720320914843881521021ec41198d270d1e16bc692894b01461ccc066800f27360f8426e89b300e62ac2188c31129ca252a40fc091106e207a188c55f1296028c9608310906f0634a5f4311842a0c447fb82411ba10c46188873286f70dec6c882471fe50dee12182411b990c4641b82150506252c2af872f0c86212c7fa8d911fde3b1c363865d02060c4440a8fed09160dea425c94b0e5e085414182330abe028c12080cd001e01049cd8d6d07a60ebc6df4837842a0a0c119855f04921cba141cd9d048208d46d0421592960a0c10a8db5106b00e4003855e87930f2481642158506157c4a580a3042a4b046e842158506157c4a580a3106a0a740668025007201146c88dcf127e1b1c32f8214906b00148ce80391b220adc6e7481f831a3cf240ac33f12b906160c28c68872340bc425902c81e30d0407842838e5e252c141873286f3043c0818edc850720d406880530c86157c14e820b1fb2422c015893f1026251c9b493671da60c8484088371ee9082e14e884904160a0c7718ff706120de40158391127d0a0e0a7881f128e205441e84cf05063b1a424d0c31fea053c01591c7127d082e14e820b1fde3fdc32e86c70892053a105c29d0abe00ac49f8813102a251c41f814f041642bc41b8f9c908f211c7db4835906a0342423d019056e40d241ac29d106a211c42490191f6e40d481b8ecd099e0e441414849853a190c2af884905fa0cfc42d8fd91fea3fbc7fb8fed0d8e197424587c090b70bf4015885b127e205441f887106f3040c1bc4871a11221b691e908a90b73b6c7698ee31db2212e0f18391079121262af868f045a003c0034847853a157c12490191f6e40d481b84cf102a20fc1e4902d1ea620de1a280a3039a475a41ac29d04b63edc81a923d206d20ce01c93349057500c3c88294904b1b2415883f890470cc436d826e83f307e4540482189ae0392137c2cf24c10986137868f0656035212ec68904ba) (ReplayFast.packedGroup 6 0x38c0048383070a2314487823d217e3a440179343012e00144098f6901762a1a017c25f1dc23a441c28005070608cc7fa89cd005e09ac6e780fd10263f744ac84d70e4642ea11ec009070a243c46287d504be08f241ac8491b8d08f69a1800504663b2c135823c8fab231400480e304be0e140028383046649dc4e6826b106a1f5439188df10f2135c7ee802b004e38ea3eac99d00ae27344ac87d50d41243e462800904be24fa481cd53056236b2462c0090fc70e1406847d58eea23b2071c26d0011025e3ea88c480ef03f404b81e103ba05bc0e080e300ed1f567ef8f9a81c7038c3f187d49027274400689a285cf0b9c40984ce90f321e474680fd1db921e608581051bed21267ef8d7c847b20d4029823d1326266a41acd910586354a02ec05d12050c0e181894e8a2f00f49fe44b1906a252a004c0090962145a3fcc6c90f8114ee8448db5210e420c32984d5005a3f7228bc009131513968c988728417406481a884704163eda258c53b0f4d0c86399864329ca212211ec6c70f620c8410c420b8056454a022c94b008a082a10ac71f1ba10296258823d04763732004c90f001202943fc8da0814b0024487884b014a406481a8007001a012c021902f1c9e042428c89e68013243c0528009042a00f44254215842a08f411d941b1b9908566da823f2836421a004c90f014a1fe400384a30012085411e823b18d231ac6e6866d0e3e35f40f08181032240fc26684e510f108566938d25211236d4738823f210e19b438f908b0d8e3dd40f08181032240fc26684e5036a085463190828013001c0068517110208ec0048a2713cd145e003800d211236d48428e710216145c4f3490f814a252c2af80a3139e243c80c49cf814a252c2af80a3258222be14188af1fb101e60298078923f33340f04203939e393a062c205040618fc94540a5818a02941658764814b247c0528721106502960528a311439029605289db14631cac41949db9276003439684390ade4cdc4ed8e57144e08dc7fa85171c75289e6e785171aa527160ae81d8818b031448fc7a7131614ee3ab8a1a818b029449f87a712f6031221ccc13181e1ed460840c5814a24fc3d38677123e0e0451080c5138a1c8439184390cf2082427c800f0022005429d80f5243628963889270887324ec00684391c9e3684818810b13ab27bc4f887b513d910e65128fdf13aa08fc21c4a259f3208fc6be49c5923e0e045108153018b247c1c0829d014a24fc3d38a2112f60dac39087232782271481a8e4f20260fe46d090310ca6009c04c86c90a2e03124e2c23f138928863d388ed127a1d5c0068b9f1742274405c8b9a923f029448f4a0d8ac61cb24bfcc250e06305a052d2e3014903963d88c24814b02949da87a6814b039405287210f4e1d5c4bf49c38bb251cc46492fc92ff286c419c34b100a271a052ca0b01ca1c8449d898b11da36ec006834b007220cc9a8933f019a270c9e08017014a08e4a4992111d9a0744070478f9742003454440e5941a282c1c38a210e560a743d387572812039401c8885019a25fc052878f0dc128865068a1da8361cb250dc911001a2cd459b8b31017226fa506ca0b12bb25744764a0b87020342503c5d90121278e01c93f493b7276c6e549e183061dec5ae49dd80ca2c7233cc679009645aa4eacdad0626371a38bc71713a907e634184d503f1276e7f8823720610c8e85b902f06463b6a4ebcdcb1aa604046b148c5a18640d419090ac82cf059c81846659342430476f832521550f561ea8dd08617019496b40e586960c2c07290b5216e48f46e440e58696078c332881b0f9e23144eb90bf09aa03924ebc98721f6418a4eac4d71b911c5e26884d31b9909e634a86db06621c8c1199023045a09e41e9801722064b749a587168ddf1bbc4e7810113a73b7c11c8ec6939f38ec11c8e8e939b194c32c8ff4938f3cf47a982391f3127166b183151b59270e7e48fb7062a3b1a18cc3250632418a4dcd05f063642aa462cdcf1ba223146e6430b9fea3fdc7f98d9106163fba4d8cb1b16421ee458f497f8f4e1d54140897e935b17fc30290412722035402f808f02c213bca16497f92fe49c24c5d21f167125064a08e4e92bb0dac0a9c98b1fbe054a2b7c56f2176257474849a1934209146e88d63064a371a4d0cff71d8e0c947f6498d8d06196435192d1268d0d2e4c6834a933b3b846fb82c31d8d266e7f690ad05863a224acc94112b20b0c86183231dc1264e7ef8450931b263411c823f1b21039686190bf1fea41846e790350cb203924c8c659048a4ef437543d59b5a0f546b1498f9b5a374418e8d62931b3fcc6e68237206523862b688e082a7054c7a9498b931a262c81b831320c5263682c90af062e40b2442c8850ac252c24c5c3210636404a4c3c6c70dd2231432f8ff2930b15144c0cca70ac525fe58c869b098225d6262856292bb145485a49599fee0c8c763494d9c9e0b0c7db49419d260c8c6fb493f85f22502472d0bb11bf3fc41618e8c8ddf393c0808ecc8adf509428b85131d15014618f868f01aa3b846e780510a4a04143f243f9a06236840828ecc86d70dac81b9013063a3b321b5c36b0ade0c5c771436ba0c60c8c7674167a17a0c8c76e403180863f0406880cd208e0a7404f86c907f23b4a003c93b0062001c38987150e1e01f493840c383b6)) (q (ReplayFast.packedGroup 6 0x17dc7d985870a8a26142b185db07f504b601580090656092c09680f10d8a277431e86450c8e1924a4f88d303c20fbc3d384bb0eb904b6019802b059e025c125829d00124084195825701aa04b212bc03300560b3c04b824b0e5a0024810832b0c8a1a6434b822704ae0984008803b053643940ee83d31f050986047808b09de058492087ab195e17d4a164257806600ac167809704960a740049021025b354c6c88c6b1ba231a46e68257025a206a12bc02b0012408419589eb07b20e3c4d0825684970024015832b0726479c9c88229045631ac6e88c691ac601a434b940d04ae0c946e3891f23f9025e004802b06561a3c18f82610e564e3c140800f0032131c028887924d2474c7d9856f012d078e00689e680a3372c6e88d6313ae14943e2800d13d100ce004802b06560e1a015c009005624fc12582c70702078c163838100660024015893f20c2014469f8d410496430c39682691b9e0b9c830800914420c6c34090ac84d3017c401803d04d2023a028ce9104960c7c390872b1dc2430c85d810105da0a741c0805085db1cac125800522ae15bc0da89aa80670024015893f049600cc19b81e38d2a08b4007884a806700241638381005624fc12581e300660b9c362864723ce1e9c6dd80c910960fbc9f781e102d21a040e942e7927e1cb403680090f4e32bc9fe800f009608b4323869901921e044c28603071d03269fe804b094d00ce1638009005624fc1258381019200f4019863d04110326163838105ce032451042e7931e2882163c009005624fc12582c70cee1e9a163c205127d078e0f18009005624fc1258381271e003ca4441e3805624fc004831f049600148ab93a712061cac2b78879012f27e44fe87b913cd00ae0048253012e034483082e11fea0a74004838103c61c8434a806b0e460d3c85f822d1b9e42ec770804f0dd600ac12284d7020a31c20f1c38105c23fd414e8d3f1a82002486181e3217e1cb433e82151b9e41044f1826981aa4e440b084ef0b0d078e39580512175025e0048253012e002419b8695030b4bc411640c99b5a09a46e840978012094c064872d0012078c19a80650d8a027c442830b23ce503c34c8697012e18a40b4818503fa0b9c16390c1048a3fda173c98b11c2286a163c3d9137209147e4831b1fd906160048335061618a436281851b5a37442c3825704d30c6c41a425791da082e3c087a683c70324396800901a20b841c081e32082278c06a9391007226b40b084ef195e1eac2fa858683c70024978829d03c608a4116867b03fa082c8608ff7042b264412287751315082e14e820b1dbe3b1c122923c84170c6418e83d920b107f640989b1127a23b4037800d07de28aa0f1c3d51ba220c4096c7cf130d0326a7280050012095c1c08045a5e24e3a017c737167a1cba013c2ab05cd00260648775004e40d40179019000e00340048233008a0bdc4a58e4f057a07f4819812d0a7a4aec1bf90311d9a04246d08f53167a3f7c1e49036825b194c0964045808a07f40f1800883fb002435e80c8825b210441f919f11661aa435184cd025a46b2064c02f001203240fe8265129507f6064800903fa078e13281e283fb00bc00480c904d212c2064c027005e40640038da1008a393c0848214808b00bc004804504e6010c01390351b4240641198fc12026223c97b8ecc808b00bc00480c9008904b628c9175205d03260138da1005e4064003800d001208cc1338fb70416211c081810f1d9a3d4c8188fdf0e3e190c1c89036810721c417640318b921fda013c02f0062252c0048265025a00bc004803105ee1cbc39b85471296001c01380c907e20fb40fe85610bb209f4041887084fb00344f6899913b2185c2bd41fd83c20bdc39786db0e6e001c00685630bc22892064c009005e00c40968027129608cc00382f70e5e09f40fe829d0e6e03241638561042a21c408480831c46176c0f042c7805e0bdc39786db0e6e252c003800d22ea158c43e843925e61c4410e91c310e223ec46d849f13c90326119800705ee1cbc13e829d0e6e252c0068d531b9a03246b192f30ac610e404184e31115009e4a582f71ce2009c1f881e11ee9009e6da8027210e1a0c84486530e5e1cdc1198311099a15841638fdc8623001c0069175087202f429d427d801a00149a181b51bee39c47478d5310e20c244a4412d805e00c4004804584ce252a018c02f001208cc02281e304fa0a7416a82650086001c00692f7008604b4181803109ca0c42018d08900621a0c843427d808a49240f1c02f001224542af40458012099c022412d9b6a36b417f8377107a45bc97b8814808b00bc258802f001208cc0f1827d008a4224190810f0e3e42ea022c009005e157c35f86bd0d721ac43e18045123a0d2436d871f0146001c00687a71b761e44066812d002a4fbc327873d087210ac0e689288f87002401781e304fa011438f8379087f248c8424045805e002406881e3053a157c0518233019a01144368fd884fb1af40038215801a27520f1c009005e034414e855f01461af4003800d046636d46e78d910cbe1f0c10a81e30e660d246be81dd039a441447641e38cbe1c7c3218dd11b9209f40f142159ac60de421f82148f8708cc8ec8025019908f63e18f7481c71354a738a80805f00bc81a8009070a0014462825f1299025e170926a805f) (q (ReplayFast.packedGroup 6 0x80c42b8775012a1ca437d838705fa0cb41698397009e04b49bc817b20621a4402b8edc809f02340038095009e03ea169c729069600cc9bc812c84d3080c42b8775012a1ca437d82dd12864f3c17e832d069604b49bc817b07f2372c02986908407025437d80050daa080c1c1826f11da09844a042038df600144c5834b1286098410141fd800e02340fe82f11f82530439282d310c61af4128424b821a03fc76e41fd84d207f412580070e4e1aec35e881e84d307f413880070e4e07f44c580070df602344a1826884af33d469282b5191907f612b82f103fa092e35d80070e4a1af442b822d1662092ca158b3524aa2cba178c727000d0b4e16982f1210a233c6e542f1821604346da42d39ce2233c6a94257800e1c94393825684f3523c60e4257800e1bec06882788297030c0a5935d11b5029637d8fe0812f02941699018811b095c0038097011a1bec002830b07e20bc2185c2e7000d0bc60f086a685db420c28a908485cf1bec9844257812e097c12b42e384ca081a169c0a5106e3682141ce091d1615dc74a4231910236d4738810b2109054e00386fb000a19cc1778207131600f41308e711c9e08ec6a9408d800e1bec0028153011a23b4118836306ca2752046c15306aa001c04686fb000a3f7c35342798df6001449d8261001a39c46a988cf13a909a637d8005127609840068e7106de2752130c93b001a030421c415382a6095e04b800705c64c22128c9d5030b003449d415387062572046c30306ae23b2030c08d0ac601842a24097812e0942000c0011382323204bc0970706095c1c2800504c206140a988ec84c3025c1c2825707060dac4768005012e06161f881e10309097634d881c84af1f8c04b4251800e093e10c8564847b3fcc74782a920bd07c67f6905905523a220c2cfab1c45025e04b81f1030a08f2125c98b045a1aec59b8b310aa62cba11ec0070df600144d8823106ca0d8c4df4231a032411c18b908a830b001c04b821303fa07c437d8185000a0c0c951803927a2023c35d88ec845b003448841f1812e07c4178800704331bec06842158d5a347c906421392024064995908683fb22bc141901883e3001c04b8357030b1bec00292a3013e468c45786551f6d025e04b800702ff1bec1c340f1903a483204bc09706720bf400387270e520e0400280f113161dd4096937902f642e480e90311fe21964350839500a6372a0bdc17b168a215c2aa854b167e2d2425f94730bb20e5c205417b8f724152096cb37137e2cc459d855721521ec485e409786d6025c07889b081f7274c76640f1800e1c9c419409786d6001c3938729012e3b347718ec71dba3b7c3428659047201a4006937914f21ee43dd85510e1233f43514069966e01a44df4097800e1ca4393836b009e025c9bc80f1206e43047fb90bd078215642aa8b4481e30dac07890311fe2417485c80570d9a196435087b7043103c629280f11692477c5a28555167d03c629287b90f76156438488e9233e466c35493692065025e1b58b37137e01a48188ff120ba42e402b86590d421ed485e86cd043101a62ab8b30809f001c3948727069605ec04b852500d2013c37789c7031a077c048910714021ee44ff4097a06e430411c8ff680d3001c393872902f60d2c02786ef13d2477c16989c6809f001c393834b0072271ca498017250d01160a58f74805716bc6f1401b8bfe1eaa004c37b1fb236d41229086800f00ac02787370012011403482130ac214cc078880900361a54003800d01f6093c7e08083121a025a07dc009008a4d8400d86950056252c48d863525e24ea411885f50c3e0fac1f683e107be177a034c01b005601a400440f1803600ac0228009068601a6126855e80370024022834f00561a54003800d00d20bdc1a180d5045a020c00d8097917e2752034c009008a1a540348343030901a6015855f008600ac425855e809f002412d80450056001c0068009069e01a417b894b0686097436d866d0106013c9c44069808a1c7c004869500d20d0c109938f2696006c2fb91d280d300ac034407786f210fc6da4045805600243978733008a0bdc4a5825104920a04004802b05ee252c12882490d1e001c0068097010601dc425800f271d025e12884f1007a4fd203bc9d50eca0a249384045801200ac397825b008901ae2358c24808b00ac39792690012011403580090056001c006872f0e66092414087eb0d1e0344978828927361ce43278571009e08f40f081dd02c218ac26e83ef0d85013e4f689f10f4e1d3c027406b80561cbc034c0090abe094493a404f8f6a27ba019c87913ad00ae0158253001100ae019800900560cac04b882304f21a540358213069e1c8c748822d1b9e1484770934b009e01a4078860b00ee074204bc0332186002401590211fea34fc6a0832b070e0a741678097217e1cb433e82151b9e092c02f80d503e21a6434b80f102d2098413f801109de0a6c048817f11a503c60ee8f9a80670024015832b006609e434a898b045a006c45f4033806600ac004832b025a01b412b81fd01e21b1407d80a70c8a1a6434b829b08f2234c0d581e1199a0f4c302842a83fb01b412b802b059e025c0049021065607f413482c79316215c50d426987b2199212bc02b059e025c004832b06ea479c114822b001e01a4004863d07261cb465793a90bea) (ReplayFast.packedGroup 6 0x1a64126856504ae4ebc4da896b010e00447d989848003005402b8337008a001c3f0832b0666000412887290702001406180d1017e3a340f881ad0a96155c2aa87b101e2477c625400180ae00540228255003e001c000904113c6176c1f7872910ae0e4c919400180ae001c02287e1002a095419b82810656007c39483810dee1bc442b8005072e0974000824b0122176427a8699137903c66198c350f6e3012022c045000e0ba402b4045802a015c19b832b0666007c003872907060e04019800526f64c24019823d203a01140f881ad048a135c3d88ec713ee14948ef8a0080af001c10c800700ae094407886fb000a262c061836f017e39c2078c01504b2015c00386fb04a203440414057800e1bec0688007002a007c02b80f102f60a0437886fb000a1bdc58c87350406159412b93af067e092c37d805f01224cb404583270bb245c400985bd11d64b3c1ef816c82f7017c1a193a507de2dd4401856481e3001c10c80f080c308c481384d500c103c602b801f0106025600386fb26f64c240044057802a09640038015003e088402b80778e6a0a0437b86f10afa09944de85a50bb250ac4c24057802a088410f80070e360d0c1a680570d9e1bdc37d885102f603c40658564803f0054003868f0cce0a0c39387190e4a0a0404a86c304a2007c03b82ef096e4e5c27984e106b20f941f386fb10a200142b893bb0b790256003871905021c9c1418667002a1bec3788269000a08542fd829307de4c240f0858301290a4e00a80070e320a0433386f1042a17cc34788510ae21e0c141c25b002908c61188db484d3199c34786fb0de22074428821d16321d0c9e8939b07360f8c9e94265903a4b62125c3ef0495097667b8c8f1a29092e02f85dd221101160228d52846336b414f8d9080c33fbc0309082842730243da8c0681e3087407886d725ca0e82108c24d0029081e2a58557182d080e33981fd807a1bec103401f803e13c4041414b87e2076a096cc23023b0034562408da23a47f4489847e809f176498140459b5a0aa46c8401f808a092c0464015800e1bec0278007003e1c749a1814b0029025e05f92bc802b007c09680070e361b3c38c811d138600140279343012e19cc38e929110ae0294a0a8231001e004400a804701ea204c46d88f90e9e0a0c99781b506c626a208ec007003e04b4002804f2686025c38e88ed023a09847388e4f05fe397a04bc71d0e32025c38d86cf0aca409c15082731316270c338871702a72cbc5a087b9167d04b600386fb003e013c1a480070e3a04b40a5c1530ce6052a0a9c3950ac904b6002801f0e2a01f4389804f06920d4400386cf025a19cc90a815302f7087407886d725ca44d41f6820482a7001c00281fd025b001c00f871d0e32025c38a804f06921c6c150827313164d540bd937a809f001c37d8007009e19cc0a5812d000e013c00f871d014a4a440088083136a0c0c409412d800e013c339801f0e36015c36787130c32054c096814b807a0b8a096c007009e007c339871b00ae1c4c1a38fc124561c6438e86cf012e04b40418251014a2c6440e80f107e2011c3c285fb0422052a0a9c04f000e007c367871b00ae1c4c30c922b0ce6087490a87190e3a0d4c0a980a525222c6440e86d7008e00f43c283d1226a177423d814b83c2052a0a9c04f000e007c38e815304ca013c00381fd803e1c7438d800704a24a44118404f800e007c38d8057009d059e2ea87510f0903ee0b194ae80c30a7c82d40578932126c287404f800e1bec00286f7003e1c6438e82130e361b3c02b824f05ba0a5c9d782571f8e0044043879d1f66391c027826100c22c645be82ed210a420c268899480af001c37d80050dee007c38c871d01f609cc38d86cf0e26059c90a821d03fa0fb41f88b19103a1b5c3c28d170b52250c02b41fd8df609cc061800504a2250c05f8045808a37da0b3c01f000e1bec38e80d10ac903ee00f80070e321c7410986fb01f6059c38a807d0259059e002821305ba4ebc12b8fc7010e24443ce800d1c8e2cc4060804e825b001c37b86cf13162c6438d8719068e1c54389881d01e21e142fd85a90bba24442ad81db001a4d547cb40fb800e007c38c871d04261bec002871b05420c0c4d88715045a4d52046ced302024212043c6d51055018615a88b080af20149d68094808b39c40838e8c803f015c1198061011a001c00f82d703fa3f0404380a5002200f402589b505fa0fc40f080451c4635f47cc8f53279a3e52043c01f011a001c02b806104ca021a061c4391eae1edc3dc8c3e810f09447e082d7000a020c05389b5068a01140f0900d030e24ec130800d1d263a24a3687b11841018600f825f00af001c0468863003d014600983a0809f39c472785ad1bed007e0fe8007011a1bec002804f00a2015c00386fb04e6250c1f887350dee1b5400f8791100a018405389b5068a02541e392cb245e03bc0438562812b178c061406185022c64030881d0f0a2df43d485a5207a158a030c69b09be25d200fd2f5053245441498011003e018458c84df04ba2df202bc04f03fa0144003808d04e61bec4a1800504c22014711405183fa013c10982c6809f001c37d86f703fa023436a8729012a080c42b804f070609bc4b589b50a8200443ef826b00662d5c02888131282059c4fd8322809f001c04681fd04d2)))) (q (q (ReplayFast.packedGroup 6 0x26c10183fb11b6003409c890d07de078c2ed820f0e8a1d54a5189e90d0e1cfc074420f801a27444ec9043256a0fc4115851101a226fc1c380c106c2083a1fdc1e313ea236c1f0c1390b110f2695a80048527003460a8c0d2382300a08cc55101be1c0c92c88b7111a241429585eb079103a62ee86bb24fa0214040802301d21424908409b809e04642eb856d0526067c1ff815d0c56185c00686fb05a625c421e825107c2084c2a180c30aae46143fe87dd10b222e431785910b96309c3c491ff01360f1c188942d00690f8621e819f0ca222e41efc7dd230a030a169c61f02ba46dc3ab933d07de1e9424b860d030e43cc29f81d082330f7c08c8c3d0172030a08cc3df033e013c00685dd05a60fbc21e83e117863034610811923090f8621e86bb033e185c2e09323027221543a288010fba2df443d88b90b6e473492c849d0a8e13d2169c3df033e185c00682e3087a0b4c00688550fba22e418f42d385a62d6c60643df84a20a4c37d819f009e185c310800d07be1aec1f788db13e227642b38789108647fc37f885f0e5a17c44f385610a0627a21efc04f001a236c4f889f502720fbc4ec91ff10ba21ec92989e685270ffc2268423000109f62a880df06d2483a010c5430c3e15b435d91b70eae0154010914d137909961b48700828f18e49b681d68043008424b933d028d097694884a280ab1dac637404f809e0fdc02a81310b9a013c00681e111a609449e1819f044349cc0614055809e00341e0404f84420974149804f0a3a04c42e6800d03c2050c13292b50e8a09f405c94b31786015445d427d801a30346ab8bc0809f1734006862113b2243413e89f102a246c409785470ece1fcc3fa90f511b61aac45d85670d96229424e83f3063e12e4027429387c20f7c2a383fb0aae0a4c2ea861f0eae25e41f9914d20861af437c89bc87f70034101931113b10976110800d0c2e26645228a2f04aa1bcc51a851d147e02e451e422183c205a4469876d07be1bec201822104ba17542a6857f0c3e1d5c1fd91b684bb003412a876d028632cc12e8439139622ec87a83ed02922ca221cc5590aa22f74a4e8be084bb173430b800d033e10f4383927304b908862e6876d001a080c11083ed16fa03e42f44403801a095430b8999146a4f7440087dd10f622e43288a3b16fa1d143ab8399147d0fee821914d23a10fe62a880bb06de483a1f3c56109f10f962238c3a87c71c44386927087c3173400689cb23c222ec02a8bb687bf0034288844d07ab111c00043c98ece11c4a6843c797921ed45e343c194861ed4522439da0464ec439742c78aae0b1a1cbc2391319053e11d814e82d7502c0b54027846e009a1cac00d0ec50d261c08348872317f428f43218eb60c820b3c76902cd0e163c686d686ff526c675437b847e3f721bcc79516b106fe00681be86ef110499c436b8c9a0e721a7c5b10a710d262259208867f08fc3194337a5423f52192c23714090c8e2358218864312b4880431f8c2e0b8c18c862f2442154c4f2431993ce19445ff431198361ed460c430b925600344b74303978a003454842f194da0034580406181760182176c5511815085615e821482db115c0b642e795fa003453442e38b824e3216bc46516a90b4ea1c8c0c858f185405f920e854315642ab8bfe8527170c0068a3d178230345ef85c723ed0a0e408856a8503115436c4269913e17b47b1426581a24a4c002424f849e01c40398a1084bb0fb459841bd913e228c44488070a3617b40de4257825646dca224255825646dc3d6424f82de01bc038424b8866523a11ec1a1152908c60a8882c80ef2b8c03b42218e8a1d5c99188da84331e24207421585863f6a108cafb001a299a101c9df001a269a0fec9b7001a267a0bfcaf5001a298a0bdc4031c5900560cc8aec8013002400a416d88da11ac56d41538dce3e441dd8f3a81e334d467f8ca081ab35e47be82451e7102967bb8e25021235fa04bcacd27062ca203bc0771a122f2203bc95700ed025651a846d1431020e965912a80ef45b4572406182664c748fa400b9b2a35c41d7800a80bf0f6c1fb4057895200d2022c107021a351a019c10b1be500ae2318a5e803f35346ad82ab1a9d005e55089a90a962a7a004c00905560aa47584015a0e639ac1618fd28013403c1588e44800f001c73281051be1001e07e810b1da1000600080070012005419a86fb070e002412980148013001c00a8001002e0024015801f00ca4e3c1a787350df6259c4428564803f1b1431e81fc8013005400b8001005601949c7834f000e007c17782dd0012262c37d88570e6a00149e7806125ae15840a9402b800e086400080150682005c00382e70ac9007e00380150002005c37d89672612159200bc0150002001c108824f0df648ea000c015002e0004003801f04aa05fa00fc015002e00040038033003e035434a86fb000a094406188ed00560b7404b4033802a005c02f8001000e007c9c883ef04062dd499685650df626d200fc01504b2005e00386fb01a2005c003801f0e5200cc128401f802e020c1284017800e1bec068801f000e1bec0008387003e001c00080150106005c9c78094802f1bec0078017014a26d42b2401f800e1bec068801504a61af400386fb002a007c39a824d07da10942b2401f8d7a001c37d8005002a1bdc000871b00ee) (ReplayFast.packedGroup 6 0x4fdc1c340a98c561cb490a84831a0e4e2a047c62b0c3e46540f381dd227e19e4031ccc919ce0ec466c40378bae191c026861f011e02bc0548063011e187c1f581e30ee2192402681610bae15b43c880370252108437d8caf05f216f4870874c82531e443b886491eb2132465785bc8153023c30f85d70c8e013405480afa27e47ca054c6470c7a006c1f58387242a089403187710c92013430f8791006e11dc14784c927721a6a031c08f0c3e0fac0f1801b0bae15b40b084b50c92013405783870252191c31e9215044a1dc422681dd0f2211dc20c841706ba12cc0318cd1199227cc63c40638ada473c0548062825301340b0844d006e0672057c08f07d6006c2eb856d02c212d4323844b074e03a469c81dd07a20e040d2408f87d6006c2eb856d02c212d43b88649009a023c3e383e90c5617f43008225044e03dc0948387004606bc17282cd015d06be1f5801b02c21dc404783e9044a0e1c37d856d0bae12d414d87c6811f0fac00d83ef011e0e1c23b844d009d023e00d81af08960e0424185d70ada058425a83eb0c3e078c1f783d90c561a343b885bd0d260134264808f131624ec0c288ed128a00844bf41af80360e043b88649009a05842eb856d195e16f426481af233247ec24141af809a05842b685d70ee232bc2de84c907de19240948023035e000449d818503e710f49e14177888e10ec2208a94815b2b340068a5c8037175c2b681610c3e0fbc1f581e3015a1a342c3801b232a0624460898a803705842b685d70ee202b42de86930d1a28a400d40ad8c3e0fac0f183ef003619243238645009a175c056879f02ee07cc4c58c6128ca06248f941f39a16262a0bbc6950d1e1cba056c61f07d6078c1f79195031207cc4c5401b803640343b881610bae15b41f580ad0b0e089434783d907a617fc300842b1a0e33e40bb8d3d1a86090c42240ad87d60fbc00d900d0bae187c05682bb05f63184685818909d6162a17dc3ef07d6262a15dd00d1316187c3e68c60815b006c80680ad0aba02b400d900d0c3e0bec3c886dd05750bee056804d003615b42eb81610ee216f4264900d0c92191430f90e1004600dc14c82ba815b01342b685d702c250b43b885bd09920bec324861f0f2e02b433890e12396162a056c04d00360fac2b685d702c250b434682fb0f2e403430f80ad0f9a4dba17dc63d0c3e0bce8ca912703cd006e37d861f003601342b685d702c250b43b885bd09921bec324861f06320bec17980a308190c6630f82d387d6078a056c5d70ada058425a80ad0ee21924a1685bd0c1e47cc26480ab23950a4e1de8de123923652026c13d064246dc30f804d0ada05842eb83eb052640fc96d890727e207740c2893b0186262c1288021017a308c60280730d3e35620f9c1f318bd013e027893a853717fc30f87aa852718ac30f816103ba4fc213fccc918f20b0c672426584ca0b0415f8e2c84cb38641628f4684831c2c6fe420f9c3e388c1598e18835f06bc1459182840718142ff868d0439078e2eb87cb25de4ff40f341b78b8a1d2409c858c832f1cec14d4129827604a202ac5d900a905de6958d2904fd01460288de882e71e243b38176825f1d843bc40d581aa04bc6ba82471e8904ce32083a4825f035412182411b0504667f683af213d03a600c8674809f013c00040d1917643d445c87dd116e44c40cc8133029a482c0b981b681374a6488c8578809f111c0024021813606ac068804f01d2175c08c80210c56003461385cb0c3e1e448e793a90a02144405d8c13244222e43ee888707ca04ac90390e281d30344010800d01d10466010800d01a2026c4b9812f01d3308405c8c1281a3008400689f08137008404d800d17d1008604d804f0c5600343da80d10c3e175c08c80e900422f9c3c893a9032e144488680c30176155c0f1856100b238fc0f6898a83c703440278021001a1ed404d8be70c3e4ea428884470002030c2eb910d0c5604643c881970ada06ac3078311015a078c476932101ae039c8f4906923c9078e1b284a48043013c068861f01d201342eb815d0c560082074c00d009e026c3da80d10232175c2b6861f0c56185c0748be7042606ac3c893a91196183c28888b90a0202ec3ee888707ca04ac2c5849d21c6304208cc2510a3a277a074d1b7027a4cf41e5923f05a503463da800d01d204641078119009e078c2ed80e902ba18ac0068203052625b4068882f27524ad45cf85f507e2015459a881d06d218942528c1481a30034027851101a24c845b483f101ae30541328b3481a3034405e8557009e00345cf8365094a30542b08059070e39da149c119017203a2132c36f23d1080e08c80e90136003405c8be282331ed40068c11181a17040f180e90136013c30b800d040604e408c882f26422da41f8851101ae302c1fc8b3082330fbc5e086bb0bb62e6c08c8c0b00b249f459893910312063453f4203801a2f7a0f1c0e90f6a003410181e3041f02e460f41e381d2080c00682e3244222dc446855703c6013c05c820f173e4c849e380d70525083e00680e904060b8c910804f0172300c46187ef04ca0fc459a420383c603a4606800d05420c6409c88b91b521f743a283e5256a14420f1c09b001a2f8c5ee83e117bd03a6128809b04060fec0f1800d11b6170409c80e9105e2da428889e90182111c52640e9809e)) (q (ReplayFast.packedGroup 6 0xc0c08e800d05020fb453c4281823a02dc18183ef001a28540b9843305020a0e1b989ae823b04740068930841b0f641ab4173830a05cc1f781c9816e0c0c00687b9152505ce0b9855b02e600340bcc7b9153505ce0b981a3030905ce0bc817306b6118c0068287142a2b040c2879321ea21ac1f6837714f105e605b800d0f722a4c00687b91586184c2e08a17200a1e4c09a87450fea1aac8e6800d030a1d043b68b7c82e70c0c05bc00d02e61ee40c280b714f605e41f88a1682f305cc0c287b902f20034143825721b502de0b987b9001a26cc21981730f72116c0068373091e02dc141886710de17945459131039236c4465944b157e4fe4558417382f200342198ac702e60a1c54b41c1834644920bcc20d0f7200344d98179041a116c1e783bd10ce44c4a2580d710de36c421980b70bca1ee41e181c1050607244658363001a2afa1b1c00d156201642b091210ad212145d58557212105e6106845b079e0ef443391312896035c4378db110d643d421980b70bca1ee41b182830392232c0bc8a2d14a2448452441798b9a43dc0828178879f08341b88363801a1ee44d9420d841a0d6e0068ac6841b1d9c0ab845b001a10cc1b19125030a1e3c0d18ac10aee44c48cb890521ce512c1e785e50bda17bc06b820d0f661bfc1ad835f27d226bc43480dd110e2aec890808f155a155405f93d886b70d5c209835a8aef003489281a31582219c3f983770f2629e41f88a1486c71d9c0ab845b08660d8c9f480b710ce17bc8989197120a4a0ca25456f8aa21c0c360456b8ca61a0c11f86a48abf34346fc80fd1ced0a6636d82988abb2f942adc00d152d153684a901f062641422a2c379052915068c1842d08f2475229fce6d213a0ac473f43e5a08a0f941588e6e86f7195c26a837a8a7b00343dc8ab8895b2c243dc8af6853b495c5514225853a0892002c4ad000914ee14e8db8809f0a7402740c5853a0312043c29d010d0236046800488870a742214539853a4032059c0b3000914ce14e89b48a574d340024529a6920012292c29d1fc1148614e907e86930d24002451f853a491a28ac29d1a310a5614e82948a230a7488640cb853a032a287c29d276d142614e892686cb0a741b24501853a513227cc29d229513d614e8764897b0a7425e4263853a098a100c29d040111de23b800489e70a744b544ef853a4a72275c29d2271139e14e941089cb32bc00244e3853a4c52069c29d01a5138614e930889bf0a7494f44d1a5520012264c29d1bc9131e14e917e83df0a740f74425853a109225dc29d22ad12e614e9148896f0a748c444b3853a437a0fdc1fb00090b7e16f800485d70bac00242d585aa001216cc2d900090b86170800488530a7421442cb85960012167c2cf00090a261448004851b0a3400242cd859a0012102c29d04090e061c0800485330a7414c4297853a0a5a145c28b00090ef6220848e8507116414142159a0a08541de44b1860e167a21dca9707162a421d3c9a50716269a190d3a508750c7e1d783a705860c7a18cc3210631080e36d82c480fb01f410144ad80fa2282076c07d01d90f8e03e83e2810701f4041405780fa015a046c07d011900d603e8034816701f405941bb80fa06ea250c07d094112a603e9270894f01f468f44a580fa4742251c07d22f9126e03e8d1a893301f458c449780fa2142246c07d2409121e03e852888ef01f4a3f446980fa121a22bc07d2385114603e9464889b01f48b4416580fa0592225c07d2239087603e821c887f01f447f43fb80fa2072162c07d0c9d008e03e8022858323941fd82c1058a38fa21dd39b0e5d04fe09f8143009244ea21ccaf7001a299221bc16d08d22c02215c42b18f90c6e7178e1d06363892215c2a319e1108e52587be881b4b2c208915c8807321467682b51a1d0ffe7e982bf1cd50fee80382bf1d4d0996132845087f30a941588d50867f135419f43e5a0f63a1c15190568797435c78c43bda002341415a9094874f38e483d82b51d0d0e1e962933086c33c0478482b11bfd0cde6778cff18f50c8615a82c3213a0ec483d4319863210dc1d8831f856e39ba18cceb3056e39fa185d011057a392217dd3931cc50be680f909915aa426a02ac07d00aa2072172c33725563f8a168d0d320de0aac80442bb8eda11fa14dc16107d108c63098230851f08fc6c542438e5224fa113c3d122b908963c8948081a30774471403182ae00c203ec87d061601f44b9800d125901f63dc807d126a0084492407d80fa173424b87b9121a4cf44b6896924420344492407d80fa24640068916831f13446eb407d892e4cf42ee807d0c524f7c185818f1156003449a895b12e641f489888b70d0e0c7a0c7c30b0042063a0f3c48d0001078e7eb8fe307663c0a0d7d04920360c5476a41a5890201dc7bb419d97c62f7424f8bde815f02bc56c8b9708c62e4a057c0af08be33a2057caf308c22bb2054c15124c5023e607800d156900de5f3800d1531006e0b085d70c3e15b400d8037285a17fc300808f07d602a422580af05a2209a057c42d07a2460a054c6af0c8e13041c382250ee218f490a869a811f00dc260856d0bae0584a16801b0c92191c3229465011e15d401b84c10c8e1924322946507de15b42eb8161285a18ac00d863d0c3e162c1f580af0152139c094c1dd170902be3b886fb0e3a) (q (ReplayFast.packedGroup 6 0x27820fcc383093505ce388817283d30dc41de410f8bf210ba086c2ab1bdd041e11c8da2820703e4006824e81ff301c0068aae81f303e43a3404581fe01146f6810d1d75011608394bc80672b747bd8ec302063602015c00d006600ac545403388be118417840038066000c22980451ac100ce087803283cb079410782b90a9107961078f75057e3ce20b9c4c50d62088a08dc02114e5038e5e480b715d502d655380211845026680f909b05f202fc19f40258402099c12683910f3e05cc11984ef007a0094008851509be1e643d0829904f602d4793901f03ca02644c1841320f642541e2811b09c502663cf867709be14542778011004a00f4100823302e60e4412682670f321e8414c827b016a026439e84b709d20fb42a68fc511d902d60fc85150f3e137c2778011004a00f4100823302e60e4412682670f321e8414c827b0ad6437415880b50132413c808904b096e0fb41bd80bb127502d60fc84df0a2a13bc0088025007a080411981730f3e0e4412682670f321e8414c827b21ba260c20980e3016a0e32071ccbd197e3c8c7858f2506f2167c17e8296816b137c28a84ef0022009401e8201046605cc3cf8391049a099c3cc87a1053209ec07182ff0169038e00681f90a2a1e7c26f84ef0022009401e8201046605cc1c8824d04ce1e643d0829904f615ac86e82ff03d2146444d80e285ff1e7c10084f3093606120fcc4df0a2a13bc0088025007a080411981730f3e0e4412682670f321e8414c827b1b7a0fe46b581f91b561b7c279849b0e5e1c4c49d845705f704e4629427ba1ba0bec4c1841305fe0c2c15e827b1a92355424586df092213ca185cdd9079635ca17fd0dd05f6104c17f830b0212178c2588307097221cc4a3883d09160df225cc3cb1e6512c678883cb89160e363d682550a22110c1fb430b9d3a3a8c72a8ead0cae135434183071e990bfe15e82ff06160de414a82fd071a3a6c728859f1d2d0e3615e84b107960e3470644b1871a3842248c7ad0e5e1c4c22b43cb85fa0af42cf8e01071b1cbc389848b08ae1eb2185c2bd193a325463f84b119210bfe15e8c931902325c2588c9e85330804133879f09de004425c809905321cba13dcc5918b6183a0fccc6718ca183a0f4cd2f0b3502d66988d330c1d02661008267049a1e7c11984ef007a009486e851505f615ac1f2939301320ac4185865d0a32413c0fc8daa81331e7c86e85150ad64e4c24881e90402099c126823309de00f401284df079641446de901f2136046c04c84d500a61a0c32b84e30f9202d41c6887304f622a217dc2fb057a0a8c2f481091b650bee17d8e691ab63a8c72a8ead05fe0d9626a86570d063d3217dc2a506160bec7338d4f0b3e0d941bd44438b4e519a1c8c2010cee0fc429c937d08860644100826707e21e7c0b984ef007a004486e87990f4214e490984fb1b8a18a41c8860e89f713ec25f85b12565110e10082670f3e05cc277803d09be4f941ac87990f42183c00883918e6e0e4439740459a1a01120b9c79f02e510a6152830b05f6398473384b11a9d05ce28a81730bca44940ed841d18ad05ce0b985fb0886145490984290bca17ae0ee8c568bd30a8c9c99071202a0dec6d944e3840208cc277803d21ba14542b58dbd2132407c84d8053225e195c26a80b482e71454100877f07e2179439784e302e517960d5912489c7183430086070bf6107427145e39bb24324868837b2075080e34482028bc31d543a787a10f3215ac654877f190e322439786db242a0a522b5d0dd1cea39ec32e84ef007a354426f8e05004a08041198267049a39e472584d500a615ac46888d710ee1f5c45a45df978a008454745c983ba3d2a2d7c9ed004226a2298c583032d1436298850c8b5b1e9430f85208b4b40741968e988b2744c445b880f1122224c2c991ae8b470fbc2ee814b0e8a1d3c3ab87550efe12042d185a500ee1dd42d681dd087619fc7aa45ad85be1dcc0ee8e251eaa3cfc1cb8fa28b4b1694114815f22ca07740ca45a59c3611da2d1c3ef090201dc0c681890296145c1f794970b233e1479f83af1de11156006843326460054477443b8af611540068b2916c62cd20a5c3ed146e386c1f8814b09360a1c3a78757015e120c1d181431de23e1412a800d016e10ec2c6c7b905e1162e6838cde8ae71ffc3c2455f87ea0fdc0c482728ab709641c74453820e04046a8410f820a157a019cdf9021e00ca1bbc3771d7110de2b98f4282db07740a940af815e10dc0b68453016e2b820f1c1e30ab63c741d88f288ab70ebc7f444638ab6118a2c3c437015d15f637a873d126e13a40e9415382a615f22bfc3e906260e3a2bed3d51df915ee52e80b714e5019603292de8af32a8c20cd0f7223602a2093c419024e0e821aac3d307a20d522bbc41109010d662d185b50329083610683588ae73bd41d78f888ab7156c80183b31fcd156e1dd83af214d118e7958f0707623cc207fcf7b1c5203fc761441b835618ac2b9915d0da2106c959445b816e2a9222acacf016e2cda1e7cb07016e303a1bbceb5075e3af21b1c2f50627331c65983af19ad0a066648cb7075e336212bcfc31dfe0ecc7da41c98626167a0d0c1a11f9e0b0c73341a185560ac4720417383be315a05bc1c9016e05cc0d08455001a1ee40c283ef142e173412b8838823b042470540b7816e) (ReplayFast.packedGroup 6 0xccc1e981ad03e23a0421387b108022fa2100c0bf153d01a603d8381070601a47548e3f1ca63a942d2823911e101a6034838103da38cc720823f1a9a201470c412980f60e04077893f02520cb41978200846f17742809353032903ae075807b070618f432084970c7e12a41fa42019b762712075c38301d60fd20e5c54b0aae081c62487b7189506861098c04820f041c81c82371bad041e122810682f7072c7ff40eb80f60e041c1820507e6068410081ed00021104223817713522a94a728a9f02f61ca409480eb127d080603d838107060d7c10083d514e50806006844114f629c453c845d1392215c53b41cb9f7208fc6c941a18342072a034c38300d1072e03d8000834301ec1c08441088e2a944d485570aa2302c01f82a08253077413240ef83c20992075c32f2641039e20b912481cb046c0ee407b870601ec094811b0702449423d85e512160cbc07380ef066a0804315829b04c620140f0819101d603940d0820703961aec06141cb83da44943c884fd0b565394406828e81d707b4394872b29ca0a3a072c38302520e042f2912504c607840c8847b1216072c402807b023607b407780eb066a08043158cfb052603941fa877f0efa258a131d3c9171a0fca08dc11b166d039603d8129070217942c183ef224a11ec485832f067a08041c1872705a25394072422f85424f2a100c381224a0e0409485e5070601ec1318201066208bc1978339067605a428084bb03d610cc9d6910107de0d6e0ef80b48677179409991250f2210c2117c2050c7a35dc00785e5195608bc19d832d1216142219dc35d08f64492198c383067a0cec65581d907ea16ec2b941dfa78a4c5c49d417b817e155c71f412987020e0c03d812902f6077c0f6829b03ba539470c82c7817e02ec54f41df966a2cdc14d857b01722cc20bdc381038205ea0d0d4c70ab230020bdc12907020e0c1fa83fd02f6449430f801b0f220e6c24b87a482f705ec1c081dd0f3e5394471417b87060fd42b68381065a0cac0bd914f0b0a068489285b30ede1dc43ad841d037505ee1c1838107fa175c1fa8ba700361d4c1628291224904a609483830702077437284e1005205ea094c38107060814320850126a601ec196832b291a077c2d382c702520ff2163c50126a61db41f981dd246d0a6e1fc89f083bf080428093530976098c0d0857307de0fa40ef92cd01f2361c6bd83b31acd06861fa829b07f901ee1c1838108ca0d6c16381a103da282c22883310e421cac22988e31c323d1c7a48f43065e0cac75c807b1e690cc61c1838108ca0d6c16381a103da282c22880b703ba0bf44718e191e8e3d14198832d0f723d2479f89bb0d8e236405f88e7264d114e0d081dc88a307b405b87270e521bdc3cf86f108a23d0c3dc84ad0aae26ea228c0b703be106c3dd8506883712641f7857283430e04a72838108ca07b41ad82c7224a11ec485832f066a03bc0d087910bca10c4073800d0706114424690f30322061c0c684530f3e1e8c20d91c51275114600687270e56238c721900703c206343dc8d99021626ca0d0c00d005207840c681a10e5610bc3dc89b30aa22afa0d0c6e303410a3e22981a188a20684158828f1f610b1e1ad800d07020e0c25d85010402440414e838106b61ee422f80b7001a1704536835f224a2ae423d9325058d0d6e05b835b05cd124609a8148824b177409283a10746525c074876916f90d6e1ad83f914110d6e1c0838306b605bc2f2848d8b060fca1adc381224a1e4423d85e512160cbc2188335001a28545c6835b08ca0e0c402818503da00341f78a91026611747dc8d93047e01cc7ff86bb15591196006838314f200341c19384855f23041c0871d06620cf419d872305260abc0f68ec908ca365a157c1ed091a08fc1578d911aea485c892448d9b123b14232c10508c30fe44f8845f801a26ca229cfbf201608fc6cc44519c8238cc11f801e81cb0fd423e893b18520084072442f9f9a0ac471f407989aa234446b88770fae2a0405f8078885710ac5dd8aff08ca2f1a215cbbb17cd102e205842b19820ed4679442b87560ea465c440b9a7633d41d78cc2880b0fe44d94403933200344cb402380b6008a1fcc3f9001a1ee44d743f98806236c1fc89ed04a216bc4d481fd02720fbc4ec915b13cd100e1fc825103460fbc4ef89d90b5e26a4a5081fc87f327b4128899907f2068c8db89df02562dfc20143f99332236c4f683f90e8a4014201c5af136d0fe646d899907f210cc2d789a919b607f21ffc9ed0dee1bc44f3849916fa16244f243f98f4e386c1ea89a887971b6c39743bd804224ea0cec40503390a9e30285f50f55093e51f800d1425012e025804318ee3174670825f049a099c6698ccb19c6042412741f183e23f2c15f82a6855b100c21582a9053e32220f8c1f1055a0a9a1c8c4f7156a02fc4d742a783e239841538e3c871b38c470c83b11c410df63bb8e30835b06b41ff82ad054e3912016c4d5150200b43ec437ba1e224bc24642af9b160abc6cc424384861592099cd77040a004c099433f8a660044a38403f89261aec2b085d9119200fc42b9442861703dc76042ffa42a1cba17cc7110e1a0fea14cce1b146e3d0202bc6250ada174c9fd84b50ede015c228840a84f71acc261425d820a114a127c02d06f502a62e380a884471b9412e420f8f02))))) (q (q (q (ReplayFast.packedGroup 6 0x634034809308c21e1434586b5043a1e942fb80992852000c978896281331ad4034828707e210cc2a3871f06ae09d414482c5070a0e2404c829d24b222dc42c8409022d02662198aa50aba02642974109801a00842ef8c250aba1fc460e40a580d20d141a8872f202e1ccc3be81b305a216f200ec3ef050e0cec0498e1b00a243cc0c3801c81271e1c00680210bbe3094233855c80a317ec049401d87e20fbc14385dd08c20cec028815d1c36153c82191b708c60e8c09382f507420494320864b0ed2076400e8013031a106c5be85bd095e03341688759014a04241dd90cb1d3e27ec86741099ff638f44fd8ffc814b364c1dd8ddc80a30574372805105be02948ae8109031a00f431c80230895042608e833d06ba04240d2435d9bba0ecc6e0433d9d3e0ecc741411d9ade047479040a5830e0624052433b87e2118414383ef03ba01dc24081251f52044c7c286e505be0ecc05281891de10ce61978f3e866b4254739908f03fe41220c7c18f1baa431426a90cc831f063c6e984d7218d063e269818e86671d4c3ad82c483eb18a40fa43319e6a3d441d88f5e865f3bc41dd8fa8864b116c173429f856a0a7c70142b19c020eec72c428f816e2c2a141cf7107763ba20fecfad1c5a3d1c1cb8f5a82170e340858d7b1aea0ec46c341c98f72116454541a5a12e0ecc83c4099801a0a0c53c4079a1ba44940fe81a5082214fca61828f013201e472d8e791cea39cc6a881c91c9501e632d82b1272640448278dab047e01e204cce7b213236f42a68098834f076c0d3832527590cb67378e7f07663812195ce851c220ecc75743258b5204fa035c4ab174201ac5f241fd834a14fc1f283b303f90c8e66c8cb70766339a07ece211af603f475e431d83d609dc892430587760ec478b406580ca157a0f7c7fb0a72357a04bc097016e4e045654179843a1e9208bc1791529040e89280210aba0c940cf823d0262008405a85d10f321e7c2198745184a07bc3c48761025e05a431d88f511fa314c42c89050fda1d4c980812111da0c8c23594770f66305c37f8305063a015c397872d04a228dc2a38103022d0c96010855d033e08f409880b50ba244943cc879f08661d141fe90f9184a1ac43b0812f0c7623d447b8c5310b21f7422b896501624d0413a8324847b283c0108a40802b08f40cf8014847b08f4530432586460a2447642ff816a2bfa16dc3c114810b4603384dd0a6a132a164cfa51eaa3cfc7d38d7f0cb60c92055d0e1015645820b1c16302ba21fa163c13918390aae00680b714d61eec17342a59bce0772136c26d07e90a8e608800d156d08ee0cc81b683fb435c78a41a5a1ba00940d281fd21ae0a949268ea308223a7418094c31ab60a3c72a823b06ca3ab4150c26709f10a3e1e9824d026507f601281a521ba39a47368e030766397420894c303fa13e409983d3085107f6133824d0851069615182bd0349041644b8105058610ba0d2d07503fa3c6486e906b0cc2140486e906b298606946d941fda1ba41ac33083b320ae530c6d981a509f204cc83883c307a60e7c80a88750d0608fc4a39370834b08cc133824d20e2405403cc4d50d0601e4352410d8556380a082ce3f1d4e0aac73240078a8e04144718fdf000e04346fd40ab815644a2091c75b0ea6006c1624033834a0034091811f0f3e1d140959125278601a40dd81fd18460a3c173847d02d200cc1f5821f0286069c8c7875b0ea612941448fc4806704ac08f8123034a07f4892800d27861d140dd8c23051e0b9c612876100d20ff4a1891bf13160624250803324ba30741a0861b1b1a2272147c00d184a1e240cf879f0f3210cca0c923114820faca18803304ea0a24207885d10f640a460e801b08ad00ce034879f006507f6034800d27861e7c21980210c2e07f43da878915fe11b428281c50ffa1f742cb859d120a22e43d9862f0dfe179a0fec02100d200343cf84330e8a0bc46138b6f0b9611542a38c3d0e661d6c3a99214837700349e1843303de00841e381bb00ee1ed44a982f083df00342198bc5184a47fc1c583bf10b906ee010800d15fe2f1c2158952834b048c49d403380664582091c79f0e9e1d543bf812180d20bfa08fc11f030e0a1c26f879f02420a1c01980a303dd047e14384df0f3e1e840a1856d0eae1d6c3a983f707fa521410f811f236a048c2f2858282474e7c090c0691265047e090811f02460fa446685b303750356164829b016e07f2019c0690f3e00cc397877f00d203541fa8ad704190356034872f04b62b5c1ab40338f3e1e643a280690e261c5438783fb08ae050c6af9165260e06240c381210a420a1c17581a507ea4f24079843b01aa1c7c0198250834b1c54034823307d60694240835122f10696879807701e63d9c0d28d7f1f4a223c7604269882e1b5416d87a3094616cc2264265966e003453c426380d215a2112c50f044a09162098417083a151206cc6db000a126406c420783323d72100c0bd0c3a4e64929849f04d107c6006825482f741946d784d520cd041e083817a81f3234c1fb40eb8aae2a7a03ac1b501d501c608180f9080627d4006807500e101a6034807b07020e0c27a41cb8186072c1284069941601a20d6c4890001005e00b85af004204a6103808e81d708044d4406980f60e0409487270e3a1ca400080eb08820a6c16380690656) (ReplayFast.packedGroup 6 0x30403086fd08c6078c183813280c3085418c8e33060e38da024c00310c1006600c8049224a386c3ab861f0f4a1e34030876d087e136a030c003003202941f940498092147400cc0030092006404b80210866018460e861b0236008411e81e105361c1c1f9819f0301018600c8049012e008460e8003086608f414d83ed0bbe04240a88061050d025e04b80950032000c024823d05362a9430985c707da2a3c0758418812f0064552809500061eb4024823d0286046c0f0829b092201bc1f987f51ace1db4355809102b20e6200cc0030286003404a8099026a025c488800d00060784202837307e6006477540978006025c04cc00d142a1ee450b4097801a02542e3813507da1af40068433012e184c3dc8a93046202a420c87450fea43d42a386ab10d6473404c835f00d2072424740998e6e1cd436786f709322df43a0409787da00345638a9108ba02a43b387f321ea465c4358d850aba0a1c0f489ae812b0a745604049812e012408b80030286076c04a828703da027419280990f5a3b943e586e509c23bcc6fe8ef90a32007204ec003028607c477283f30dca138400c82411df1025e0248117000610cc13280ad0af6026459a8cdb143d02560248117000610cc04a8265015a15ec04b8617013251ec50f40958092000c219813f001a07c404a855d146a04dc57640958006012409f800d086602546128a4105ce173c60e4095800601240a181db022e03ec00c8eeb224a386c77c8cb5196204fc00680150866185c0dc87fd10021f74898885910f622e40a5824f148a286404a85c1239a49643c4807f0432144c432809d0d9224e429184948297185c00684330e0e0a6a09fc32501321eb45078aa914c22dfc54a4049814a46dc00181db0382386c99e83f30f96012208bc13f064a000c0a181db07da026412a80fb050e44941f68003064a050c0ed829d0132283c53081172376257c778874521ea104c45d8623153e52cc1ff413f8006076c052814303e20fb46598cb701f61e4409282870f3e1e840fc81a4824b03ec1e481250182044ea728dfc81f701dc2408ef0814b044c35e80a500060782052c62b0382386c2ea80030a3a46dc3ab861f027e1e148218163259603ec05282ba8227070400181db0296175482183ed0d7a059c8db81a3228e436403b84810336044a0d2c2450c450606469855c82cb011c0a241479d4a08e471f410187960bda07ec25f04c5022e40c87fb06d60fda013c3ed0033003c8928e1b0006078400c8169004e0f442be805103a5009e007801908c205a4315800303c2449470d82df00920b343b9876d0eea0c4c0a990f90f021e843cc80690b7a0e3c2bf81fd00ce073c1bb8027064e10dc0808e191c420ebc6fe402786ee03f40138f351e8a3cdc70c8d75047e1a0c4124027875e359c77480271dcd019e1a781d08033000c0f0800f224a386c16f80490032449416f8069090602bc2c840198006003c0f091251c360b7c02491b700ce1d1421d90f907a60f448ac80190026022c03480af020d019e8928e1b05be01240a983d1067201a405740498eda000c0a187fb0ada175499e87570c3e01243c292e900c61e9433481650d1a0872007c263050d000e00183f107de1dfc03386e50f9619dc10291ab27fa050470d800f0022051c0c087570e9e024c084872f064211dc17c836708fe03d40d78334830306940a3c00300ce19dc1f88205050d019e0a381811c36000c3bf806700d2458439782890e260fea072ce011c660ebc72640678302000c3bf83ef07e2177414381a5012611fc0ae81b323ce019c0e9818d020e0392033c181050e06940ae862b1c36000c3bf877b0bba181c0d485bd00ce03d417c81f50e5906ce0ae862b138a075c303818d01ca0e3c08341478302051c14381a4828f0604143818103661dcc70d80030efe1cbc0ae83ef000617743aa874f05f2485423f81470c7243540ca41b383021dcc001877f07de0fc40c687550e9e386c23b839d037d0606a7281bd03ba000c1f88263036606f40c681810efe1dec1f785dd0c5616f41c981bf918203920dec0030f3e0fc41318933037a000c3a787550f3e1e841f882630efe3dbc66a8121044906f61f88263000653940d9c79f066e03c416182b70bc1039611680e4834b000c89285a28267095c09983bb075e40aa099cf1307623c3208ec09300ed045e5548a8f08e62982001c0030bba410c1f883ef0382045c09280c1023a00c40998b7d0b761da4a7281dd092e0c7411b8e1882670034219817f18062efc1038c08823b0fc4006811b04c60472092c08f004204ca08ec1ed001a0fc41f7811c806304cc2e1912500620492099c00d0866303421c8bc1040e304a018c00d0182154c0998211178630842398030826710cc09c849f037a494a092c00d15fa30741e7819902722d0c0df411780060fc41f78911024a0db408b812787e2098a08bc91103da1184a728117072202fc00e412583da0fc41f78263023b1184a72807506de045e71b81330a020cb204cc0b70b19007629e8a9e8007177482183f107de386c143854f06760574028801d08fe02940e88187031a46dc084891101321e1400185f50ae210fa04cc0691c360fc42db877d0e6e1cbc38a834d055e1f2c4c0400387de0fc42ee82870676057470d80512086153c00e847f014a07440c391b70212)) (q (ReplayFast.packedGroup 6 0x18c0c6801100060a1c16c82cd123a1c7c0228250805f00441668e1b0e6e151c05486db014600bc0318183032606240c6807d00060fd40c2893b01820a1c0a0825106c6029c68580cf068e1c543898f8f0b7a0f5c1bb816d0b221d1409188f3278a037409c8da905cd033e0518063031a000c0088287059a120c05788ed1d823d541848f76814f4d841a18cce8147004414382d9059a028c054891d0125028e00882871c360b6416681dd01aa029c48e8733019e028c2b086b70d5e03cc07b821d22ca0a2422b40a380c6000c0088141019e062c14382cd05b2077406a891d014601f41fa816107861a7449d81852786067c70d84330fce4dfc89f949f068a00cc1f4875f0ee252d489d93c50c76309c57f80ff08da0b244bb40cf80220b3470d828705b2077406a891d0e66028c03e8063000605041fa8185278624ec2198b850b7e175c27693c526fe186c09c949f068a110c1c4884d255a309c57f874508da0ce2062c1232329028e008807d05b20b34124809383ba035203ec06300060614062801100c6000c05a815d050e386c1668275086624ec9e18021033e309405180930bbe08648d492c7108621742cb93c50dfe229c30f85d7015219ac03e869d0f4a1d1409740c580c6000c008828704ea10cc06293c3019e0b9c61191e307d60c0a067c0c500220a1c0318003278609d421980cf0f6a0bc48f183eb01c5033e0628011050e018c00193c304ea10cc6138aff0f120b5c1f58bc6818b018c00182aa8183018c001898a815724740eb83472221028e1f580638022028c00c806305b224ec0c2823d0262030c0f092b90535028e008801900c60a1c0a087fb014600cc88180a90d3a24ec0c281028153004470d82cd0e5d028e00881430c3e15b43fd80630c560a1c70d80510a620fda031c011050e050470d82cd03b6018c3fd8143036215b430f801905560ff41fb82330786028c17e82890066087c3d2878d227e0cc42ca82170cf618c431b8683094a1f0435c8fac8147120c2c5819680c7006405180ab0e7a004414380a907a20aac1fe81db1c360b3449d82db2786018c09885471de24784a0c82e68157004414380a301520f4415583fd04660f4c1e181db0282386c1668339127602bc16d82fd02623bf47738eeb1df23b943319363042d02a600c83f68147004470d81db050e05041b182cd0502054c3d0879901561d1421980a30db6440c00c82ab12760b6c9e1871327c2115c62940a38022386c0ed82cd00320aac1fe893b05b61cbc098827104b63b9c6b38eeb029e3bea04bc62b090501867128e1f061a37b2025cc7318f60ebc645403d9bde37ac1d78df48023025c892803d009601ec892841f083a13cc03084ef0cee004414b864b00321d743d0910b0a7501862799125083e107402587a10032442c03080a304de484c96d80ce80c3449400c87a109e6107c20e80a9239e091490982971abe0184056c2fb127502a631581dd04fd01866398cc5058632e2025d12500960094a72879f00c203c419b82c3056e321a030c04b0f3e104c3d0841f00c202b4054801900960094a728061006623b46568d03194a0b0c6a240ad815a012c00c841300c2453c01280c10b6a4d8401983e926be157a060c04b0f42107c0548060815b012c3d0841f00c216cc054c11f04890186030809d80320982030d12529ca012c012806101ce027471b879f1bfe31ec209841d083e085424587a1048a0de400c893b027204c49e282db0eb61d4c199812302421ac41fa409d81ce012c01294e5012e0c7c1c340978f3e012a030c04b004a53940308c7d19120adc3cf8ca280c3012c03082c3056a1e7c69b40618096009467882bd0f3e3402025d125007b006404b80610282107c20e8417013a139c27084eb067e1e8c008803d00960a840548359246e2b4c307916309464b84286851e8153105c0308097013a050427384eb09c200f402587a30ce61b541fb839b058a0c8c0b99162813b02740308261028102760308141083e1e9430f8fc1012e437420b82a1013a0cac1be866f189d027603081411f820a8420f87a50c3e025c209812b0a02011c0a183eb06f638ac1be8c4f018624ec0c28c2718462f1c8ad8afe812f01840a08413012e12cc0f78297030e069a04bc061028209840f0806102823f0486e91011276105c03081eb0826003404b83f5049a4f14006843302724c5c7038e0b1c020f145e34097801a105c030814105420caca6183eb278a262c062813900d23524123832c80c3018414380c312760614060809d07d6262c0f68097030e46549e28139014b53946ff4097850e24ec06180c1082e025a04ec93b050e030c060841703c2025e1c686fd02a5018e39b87330e96080a030c01900c20a1c20983f507ee018c04b855f030e062426386ed0dfa035204bc41d082e104c8ca846303c6122c49d93c50272025c476816d02ba43cc0ec834112a9025e1868307061e04cc21284c71d6d018e20f809700d2018c16e85ac812f105c219919502da24ec0c281b5278a523c05a4063883e105c20981870dda025c36a87a30a660044031949b0529025e155807504ed018600c826d050e107c20b801907ea0fdc030829100631a7435886bf0d7224ec0c282c512c24f143a1875f0c7602d401880fe80c30a1c279841708260fd412d893b11da1ac435c82690186) (q (ReplayFast.packedGroup 6 0x4c48ca82da804f07743158007003224ec0c29125001204c43c8856d0c3e030416d401b83ba001c00884330c5a006c0588019127606143cf8021016a1e8c14282788037347414f895080130064056400780124e7c00d80071c360044a728a7c8037001c174807b000e1c7400d80071c36004400c88ed04c20c6a00dc00700f61e7c0048e1b01c6121401382610719002600f8009000e386c00c91250dda03e2004c0071c36003c00c91250bca061402f86f70de211e4208847b082a1e7c3d1826100920fdc0188187006a4f14179802f00ce1ca48b340078256006449d8185000e0a1c9e18251003e002400d80290c2e18741e740298032061449d82872786067c219801127ba1ff4898890500520b9c61294190f5e288c3b087890f66071c3c783030dfe035c034820c8053172c110401b833e003c2198c23184e2bfc30b846d0a0a1ebc0e287fd0fba23b42cb9131117201a431781c701ae2b72004c01f0032094449d8185000e0a1c9e1819f016a006c004401f830e078200dc4330c3e006a004c019000e061414393c3127602d4128819f0866002400dd3c512fa02f406140098032001c00f8a3707fa062c4c5804912760084143807b00d61dcc1288009001e15b409e813b00360e3c014810707a200cc3068799043a00e4085854301da158c14940338032001c00f8a3707fa15b4004804900f6062c1c7893b00420a1c035800f1316006c014810707ba214c0be801108ae019c30586e10e461c340e58292805304ec09e80110e421cac334821d0d861e9422b91a70dc2142c234401f8032061405a893b000e0a1c9e1819f025600bc03193c50c3e007c02481bb0d621ae43a28178803f006449d8007050e00449a08041016204ac0b48029003e24243ee8964805311f4041401f803206149e1893b0042309405a876111da51dc60b924521a9002600382870c56153c9cf8033012e162a003c007003224ec008825103c2539405d80291c59001e008800729ca0342003c187002217948bc8007268201040694007a24a061c00c8185127600846128b8d0f1e17948799179001e004412894e5017600d400f93c5000e04f409d810501da1c8c60b87030011003e007818900321604028800f003216040c480111c3600ec26482ac8077006437886f70f461e6c3cf800f03120ff41fb803b01160dfc0b982c48073112c0e883db08fd008e24180af01c20c2a007c019007224ec135800f04a20ff40c6807b0fb6030c05e8023090602bc7124023803200e449d8251018602f4135800f030a4f0c0cf83fd0326060c0c6807b00461e844c580490fb610cc31580b50afa25f402593c5199e029c3ad929501ca015c0b593370396051a01cc01100461e7c9a0880500721e643d08045050e280c066915905020d8c8704051927606140089341016201b421986d305b5011600880230f3e20147b74023804610cc00c8251008a09ac03d83fd001e23b48ca818512764f0c9e2861b02721d243d782fe808b011440280110d4d011600c880500da00442198e1b00a20a1c9a0854f030a24ec0b680b105ea038c369833905b601dc057819307ae0f4c1aa871500ba4d941a94023900a004402280d500a20b942f2912511a61034024802304e203ca028ce1b00224d04075804904e2014407880f383aa0744427805e81e3004470d933f268103ae0b4805101ba074c113802281ab0114135804902d2098c70d805101aa074a06ec05103a1011606e87db002226240a980e30089039e031806481c70f442bb4045808a012412c801901c501161e980e300060fb404886bb0089038e70d8011030a1724141832f1f023d7c7d78301046a197c3fc40dd802203749a082e51c3503760a9826b0092098c1e8807b050e1724057832e81ab0f440a940a19abe4352032c2ab00ca02846278c1107c203fa067c011075e0b0c78c40c7802238d41d78e02818b004478083051e35030625e929481573c641548e12815330943b085d70bb630149e2869f0c75028e8aa90fa8143308c0018a40813f06443c083fc80bf057402f407d801a0084163406594d602dc55340238072027c011404d862e07fa024c3f300060fd2022c003140e0122017c02f008a44940f080f8808b00bc1288e1b050e1cbc49d8185016a07849e186ff0042067c61280630ec21e244218c53060605a402287b3089e01ac0e987130e1e183422b404588660f7c484402f8c5600440c2802f1c360a1c3978737127602d49e186ff0042067c612884306060fac4c58063278a15b430f85d705a601348b08045071e2304442818d014245e2022c70f0089018e70d801108664c5c4be81eb018d011625080c4805f0614017815d04a218ac008893b224a02ec01a93c50ada175ca7293410f3e46540c392a51b4e234c0324035816a092c49d402f830a10cc0f5853906b500462198011050e018c001893b030a4f0c0cf802f02ba008405a8c25006a02a437f86db0156210c18191bd278a048c0c39194806b018c0018011030a00bc05a893b004230943b0807d02ba030470d82d9059a1a7431d83f5278a187c2eb801b0cd20874361803508ae305c14486db0186094447680bd0e060da473e402f80c6000c00881851276386c16680a300da06240c9802f0d3a0114399854709e2030c05393c5027213640d040a78c3e16e2022c02f0146) (ReplayFast.packedGroup 6 0x1b603c806900aa0004008844100da24440f694e500ea348414d406d8002015403480cf02ee11040d183ed07e209540a1806d05660ae4052406d9e060ea41db82bf1e3a3ca403680cb23a9033e35e80799c3601a403c4055819e01a402a807981a21cba02ac0cf00aa01a435e86ad00f2034e144806681a31c4c387806680ef01dc03c8784819f386c02ad4c321ba033c27092910ce6139c35e80630de20fc424c8011000202542208a9f0f5a01d46398e0d18ea127c54e8b7d259a0152067c00703f20182066c1290aae0bb2064c0c707520ed411c8f8b23423bda063cf3507520ed47a891a11dcd03162208000804b370485090a31d064094852851900490306538800d164502fe0b0815b0749014e54f8021011d009602980248177424c6db84d5211d02de0068aac8137026c1dc85888007000c12140b380060402057c003054d02b600181ac8157000c20540a980060d2a053c00301dd00fe001803e8147000c087409d80061492027c003009d025e00184d08127000c463408b8006079a041c003058101f600183e280f7000c0594079800614aa03bc0030a5101b6001888280d7000c8c14067800612a2032c0031b75018e001885680c3000c27a405f8006252a02ec00309c9016e001901c80af000c7c1405180064a12025c0032371012600187aa808b000c49f404180063cf201ec0031ddd00ee001842c8073000c7cf403580063a32019cc0500422a72018c00d0042305a017c3950b0d00b6001802d02323cb2016c02d1e0e0eac7f3402d876a4ada014caed087a2982013c0030f2206ac2a04025847e00b2011c0032962016c58e893e8037016c99680f48033000ca0d401180060f52007c00303ba0792004c003041500060018000800f1e9c001c01904a2001c0018e1b21ba139c00780252202314c0619291017e3a840018e1b018602fc00390dd09ce003c012910125220dc49e2893b001202e470b87491845000e00c8003001e001c00d927b005d000e00c801100060b9c05b8325001e001c00d927b0e5e1cdc1758c23050e00a40138033004500a619282e703321662011c007003649ec0114003802200a400182871276003c003801b24f61cbc39b82eb006200ce29b87150186077423088ed090602f40304031802200a400182ab050e005449d800f000e006c93d872f0dfe10cc0118311278a11848de852d15fd00a60078007003649ec39b854700220064155893b05b60a1c8f093c28037006400780290e5e1cdc003801105d6006c01880230a6e024a011c03100220a1c0c2800f0e5e1cdc0ee80230e261c3c22b821d0a86158a018c00f005d006e008801a80530044018801b8052006a018c031000e099c3a980c9000d00c600880330062006e155800705d6003c219893b00124f1400d82870ace186c57f8037184e308c0b886270a0a1e2423681c50ffa1f742ce81552262216448288651172071c20787b30a4e496412e87e4806700a4018c0070cda187ca2a87a50b421ac410e4029830a006c05a4027851e3072008c027001e001c1508025002244943c887a50c3e01e40a18003005e17aa013c435000d006e00381eb0866077a007c00701fa0b7a003c01b000e003c219801912760614013803302de00a44c58b850bae176c9e280311c3607b498b80648063006401980070036003c0148b850bae0024013803100f600e414380af09063bc2018c019030a00cc003801b001e00a45c285d7278a00242ed816f004e24ec008862d050e00540734029802208cc01a8e1b146e4d0401880330032006c003800f001200a430f85d70f3200f40ca40358066009c00d8007001e00448928791006a00ec004861f0bae0654068803d8bae4b6c243403b806a00e600d80070022188a01ac03307d6009c00c893b0036001c3cf8029232a0492019c019030a24ec00d800700220ff416d823302623b9477480310552044a018c007003600447748ee5001e359c70d8ef9099e197c05140278032061449d801b000e004401080b5004e0ff41fb816911a644942ae8e1b146e067c9a08063278a187c01880dd25f2163a018c019004e0ff400d83f711a6449451b81851276040c34e802e804f00640c280b51276008400d8007001e10cc0ae81950b7e175c054807d278a262c30d8749262e0fac95681bb07120a1c01a82a9018a1e7c067401b800e10cc0ee801b004e006449d8185004202d4143948f0aba4f140cf861f03c24a54128849d02ba00e4024803300621e2c06140398032061421980271276077405a948f278a187c00381e1252a008400d82870aba309470d8011146e0fac9a0802f0606190c1e68842806700640c281dd1276008460281e102ba10cc01380b5291e4f140038191174e09442b6801b0c56003c08d903f00e61a7c01787731ab100c600c81851276015c06181cb25da305a013c1dd08c2006449d8185004202f4607401b813a001c008802729ca00c400d8dff03da07dc00c8011000e380c6ff800f1a92262c3cf87290e3a1c9c12982b11c1e38544108e1080630d8405582c30219009e0ee8007001246dc1de801b00f6001c00491b711da00c401381dd0022078449d8185224a118413180bb184a094c1f58bc508e230a420881cd2626039401e8315018d00c600c803080370064008801b004e4d04018c79f0053001c49d81850012)))) (q (q (ReplayFast.packedGroup 6 0x12145018026802f061400d80010882007c00b8e1b0031005e00b80550002110470d8009073a088c007401f80160fc40f0401b900a002a00bc18500160004056808b00aa0fbc1f68079002e201400d801f00c6050a00fc01f212e3ca41e894a6803f0eb41dc8f2107a23c7200dc3ed013e1dfca0b88c118be0f64694838e802f000422080088017000422080ad0116002c0c2801b002e002200dc0010882002c0c280ad003e006c1708008803f0004220818500160fbc004806327d5006e02b83d11e7e0ed4778401787863ddc1e883d91ee63d3c1d583a9075a3bac79c8f8102ca0b54948897b1efa3d847bf8d790d92194c224821a8017061404580010882005c51b800b049a3d3c0fd81451efa1a0c119877500120b549488f611efe1b24329885b0dd1005e0058001088202b404580171eee0fcc1fa85dd00aa121423f815d1b4e002402182d524ea082431f82ef00aa01dc39792f311b9005e005800108820b8400483f48017000422080ad0116007c51b806907ea006c1f98079002e002c02883c91b49005e00b877f01923d146638f3f047e121423f8d7502ba06ac0c481d100ae4754074820f2951007e79c83b7076a0ea47c08eeb23423dca00dc3f507260fcc02a85dd0452479c115815f23fa1dac2034017818e3cd41db8f5e802722e43559028801f23041398078801b28dc932400b801600e402083bb0079002e0058f4b07723b92005c3b7076a3bf2004c00b1c36001c3ab805500ba050c00481e1001a37f477c8cb3001e359c0488517099a176435d8ee50ab63bdc0ba8ee6801f32cc03c80710bb21aec77b823f071e3b9a006c7ad03e2026409a80948013386c00387570d7a0a6451b80b30e6e0be402f8067001225ec2b1922b2955002e70d800b07e2177400387550e9e01540248013001a1dec00c83ef001e1f2c13d8d2d043a0fec05980a30e461b82007c0791c36001c032805d012e011400d800f09fe0e3c2ba80aa801f003c00284c115561a6a009ce1b00160fc403c800700aa145c02280130d7600fc1f78081010a2c749c88805030602348fe80010056032479f40139c36001c28b8016801b00441f885dd02de386c003875500aa019402e877b00320fbc00580210f9608240578013071e4754006801f00d50036006836700f20e5423f818f0176009439180a3074e05ec0398ddb1bb235546e9804d1b45008670d83ef0032001c3bd83f100aa011400f83751c3601141f78019000e1dec1f8805500f2002c007801f9c3602242fa80070eaa1d3c00285dd00aa019402e801b009612140ae85bd01b21314506401ba1b20082007c39508fe041a005c29b07e201e42ee8e1b000e1d543a7805500ca01740058045001e0044039801700361dec00c83ef004202aca06801e8043525c21080bf074a517c03d81950b7a1314a5482a4803f02a46cf8d8f075635a200dc3f10016386c007801700f20a6c0088073000e1d5c3a7805522ca00641f7801f21b208a40548d9f1ae9005e70d80070eae03a43988e1b000e0fbc40291d500ad003e14d80791c36001c02a80650d7600fc1f7800f2722008c0c48017100a000407080c91d71003e01f829b00f20fbc3ab8055001e46848b288bd045202a46cf817d003e07440708eb8801f177400b81dd032a1bd402b400b87e20a6c70d80070eaa50c410485170032002c3e592cd002e0774490400b8bba386c00383f12862145c3aa820900260fbc8ea801900ba02bc02a838f00f205bc14d875700ca00448b9822f00e6002c2b1807d0e5e0004051806b023a11fc6e98daf033a0092001c03f05360334a7280750006018404e83f1008e09540f08dfc80070154001801b001e029c093805e801f0154031829b0a661ca46af8017001d006e64c8c9b1c7e00d40418087076e1e7475540038006016a00bc05500da00fc01880df002e0fb41f78079047a078412a806f1d6a006c6b34017807e00c402a806d01be02d438185df08e200841f88079065220ec3e88053002e4afa010c3f30466078411e85df007e1aec26680630eea095477b86a911aa22b43de801700421734a528578816b2aa40108c24814b061449d80a503e5028e13182ca80ff386c03240498bee18240244037830a00dc4f74059809e386a01bc12d006e155c1514037806e2e8c05a8aff154e0664096861700b2004423a8c2680b30a8c55380b515fe06640968617006e2e8c06d81c300fe1fa405e8a43022a0da402c807880ff00dc5d180b515fe036c0968aa7014614b415191e90b260c3c03f40a3957a003460c40378002028c01b80b7887a24ea051c0a5009e33741e48349088a370c05140a58c3e013c222403180622a82019c0210ab9004605b80a504262a740608bbf006605fc02a8b99014a516c40591a50fba11bc0ab806318060b8c7bc801110522f743a283c88183015454e803302fe108c0318c0307de3e1c51d40b7814a1ee40068ab0814b02dc6024093804e456203cc22d00f2287c08d8acd14e6099459d898b00c62cd409c8b3122b60fbc0604079931629cc13280791662018c01f8b35102e2cba03ccb3302362b3453982650c2e06644df814d0aa22c5c925406d97420084542405580da1ab402a80930002111c03c4093812601b43568055018a01e2049c06d0d762a7c54e8aa50002018c04d8aa280f301a470d80d30125) (ReplayFast.packedGroup 4 0x30745cf819901b61fa4127400f801a000c0048a031c36001c002802700c64c1c978800b00aa004c5528139002d001670d80070e9e1d54004828d05163f041678005094e4b0400786950e5d005e3c7846103ba503c00b8afc8027003403180030012280c98392f1001601542308013003a014c5cd813903ba503c256801781b63ad2009c5c100060034222861100160154230855701722aa45428013007e2a8428188950add004e00b800080070034031800b0002111c5528aa300060072006c461001a004400080a518a624ec061855502720802006c461127600dc00080a518a640a444f88890fda2264446801b009e11142fb8139001a06140098c250ec2170c06180bd036e007c2f6870500da146c24e9405182e008434e930a8043484491183e6801b00dc0c28013184a1d8400080a518a624ec061854700b2012402781392052003444f88a313161fb43e9863b0d3a1cdc23081cb06be02f40a484bf24220b6c06b811122cd004e06180130aae1182009c0011276029462980370b8a170c009862e803f3074047823b15f9006e0c293c3016e0002001c003002f026c008400b8002110470d801700d2002c0c28009059e006c8f580188037002c0008441002e061400480631c360b3c17080a1000e02b401681dd1406024a00cc00708fe)) (q (ReplayFast.packedGroup 2 0x4e002800f0006386c0038745001a0024058800b00aa1184000802f005200540098aa9154a2a14309935908ea2a8401f8010802710f409c855d073244549ad400f801a018c0058001012a10f45f140058006386c003807f001a0024031800b00aa11843c88a03000a00ec0138019001e2bec1f78095181a) (q (ReplayFast.packedGroup 1 0x455280030022026c00e4003800a003c0058aa50b82184c0068055002601b40018e1b000e1d1400480b108c200fc550855104fa51a403c83f1141d) (ReplayFast.packedGroup 0 0x1000a004c001843d0065000e0058005001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34813 : (runProg 6 (evenMask 217) (s34813,get4 s34813 0) p34813).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1848 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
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
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6169 := (m.poolC false [9, 15] [40] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 15] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 30, 33] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [30, 33, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  intro h16 h26 h64 h72 h78 h81 h90 h92 h96 h102 h112 h120 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s34813 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3454,Z7464,(R u1 Z3 1)⟩,⟨Z928,(R (R Z4888 u72 72) u127 127),Z928,Z928⟩,⟨Z1467,(R Z5754 u96 96),Z1467,Z1467⟩,⟨(R u109 Z2321 109),Z6903,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z176,Z3651,Z7652,Z176⟩,⟨Z1065,(R (R Z5101 u78 78) u127 127),Z1065,Z1065⟩,⟨(R (R Z1621 u96 96) u127 127),Z6048,(R (R Z1621 u96 96) u127 127),(R (R Z1621 u96 96) u127 127)⟩,⟨(R u49 Z2578 49),Z6983,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z357,Z3868,Z357,Z357⟩,⟨Z1150,(R (R Z5276 u96 96) u127 127),Z1150,Z1150⟩,⟨Z1890,Z6336,Z1890,Z1890⟩,⟨Z2801,Z7189,Z2801,Z2801⟩⟩,⟨⟨(R u92 Z597 92),(R (R Z4632 u102 102) u112 112),(R u92 Z597 92),(R u92 Z597 92)⟩,⟨(R u120 Z1231 120),(R (R Z5487 u102 102) u127 127),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z2196,(R Z6773 u16 16),Z2196,Z2196⟩,⟨(R u92 Z3094 92),(R Z7341 u16 16),(R u92 Z3094 92),(R u92 Z3094 92)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3501,Z7509,(R u65 Z32 65)⟩,⟨Z969,(R Z4947 u112 112),Z969,Z969⟩,⟨Z1503,(R (R Z5778 u96 96) u127 127),Z1503,Z1503⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6921 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R u65 Z225 65),Z3713,Z7705,(R u65 Z225 65)⟩,⟨Z1097,(R (R Z5150 u78 78) u96 96),Z1097,Z1097⟩,⟨Z1749,Z6086,Z1749,Z1749⟩,⟨(R Z2649 u56 56),Z7016,(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4124 u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1166,(R Z5339 u127 127),Z1166,Z1166⟩,⟨Z1996,Z6438,Z1996,Z1996⟩,⟨(R u120 Z2873 120),Z7230,(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4752 u72 72) u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R Z1301 u81 81) u90 90),(R (R Z5546 u96 96) u112 112),(R (R Z1301 u81 81) u90 90),(R (R Z1301 u81 81) u90 90)⟩,⟨(R u107 Z2226 107),Z6797,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 Z3203 126),(R Z7370 u16 16),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3547,Z7558,(R u65 Z66 65)⟩,⟨Z1001,(R (R Z5016 u96 96) u112 112),Z1001,Z1001⟩,⟨(R u26 Z1530 26),(R (R (R Z5831 u102 102) u112 112) u127 127),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u113 Z2508 113),Z6941,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z267,Z3763,Z7788,Z267⟩,⟨Z1113,(R (R Z5178 u78 78) u112 112),Z1113,Z1113⟩,⟨(R u107 Z1818 107),Z6190,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2674,(R Z7060 u16 16),Z2674,Z2674⟩⟩,⟨⟨(R Z507 u78 78),(R Z4252 u127 127),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1186,(R Z5389 u127 127),Z1186,Z1186⟩,⟨Z2046,Z6588,Z2046,Z2046⟩,⟨(R u113 Z2937 113),(R Z7300 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z724,(R Z4792 u72 72),Z724,Z724⟩,⟨(R (R u26 Z1333 26) u28 28),(R (R Z5664 u96 96) u102 102),(R (R u26 Z1333 26) u28 28),(R (R u26 Z1333 26) u28 28)⟩,⟨(R u43 Z2243 43),Z6831,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3318,Z7408,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3598,Z7601,(R u65 Z118 65)⟩,⟨Z1027,(R (R Z5063 u78 78) u96 96),Z1027,Z1027⟩,⟨Z1581,Z5976,Z1581,Z1581⟩,⟨(R u49 Z2530 49),Z6963,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z320,Z3816,Z320,Z320⟩,⟨Z1133,(R Z5234 u127 127),Z1133,Z1133⟩,⟨Z1873,(R Z6266 u16 16),Z1873,Z1873⟩,⟨Z2731,Z7141,Z2731,Z2731⟩⟩,⟨⟨(R u107 Z548 107),(R Z4516 u96 96),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1202,(R Z5453 u127 127),Z1202,Z1202⟩,⟨(R u120 Z2081 120),Z6736,(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R u43 Z3005 43),(R Z7320 u16 16),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R (R (R (R Z829 u72 72) u78 78) u96 96) u112 112),(R (R Z4854 u72 72) u112 112),(R (R (R (R Z829 u72 72) u78 78) u96 96) u112 112),(R (R (R (R Z829 u72 72) u78 78) u96 96) u112 112)⟩,⟨(R u92 Z1395 92),(R Z5710 u96 96),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u45 Z2299 45),Z6869,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3380,Z7430,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3460,Z7476,(R u1 Z11 1)⟩,⟨(R (R Z933 u81 81) u90 90),(R (R (R Z4897 u72 72) u112 112) u127 127),(R (R Z933 u81 81) u90 90),(R (R Z933 u81 81) u90 90)⟩,⟨Z1487,(R (R Z5760 u96 96) u127 127),Z1487,Z1487⟩,⟨(R u109 Z2325 109),Z6908,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z187,Z3675,Z7656,Z187⟩,⟨Z1072,(R (R Z5110 u78 78) u112 112),Z1072,Z1072⟩,⟨(R u64 Z1629 64),Z6056,(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u113 Z2602 113),Z7001,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z365,Z3882,Z365,Z365⟩,⟨Z1154,(R (R Z5291 u102 102) u127 127),Z1154,Z1154⟩,⟨(R u109 Z1931 109),Z6372,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2811 u56 56),Z7198,(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩,⟨⟨(R u92 Z605 92),(R Z4676 u112 112),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1254,(R Z5498 u127 127),Z1254,Z1254⟩,⟨Z2202,Z6779,Z2202,Z2202⟩,⟨(R u45 Z3121 45),(R Z7347 u16 16),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3517,Z7519,(R u1 Z37 1)⟩,⟨(R Z983 u81 81),(R Z4965 u127 127),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1514,(R Z5790 u102 102),Z1514,Z1514⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6926 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3721,Z7770,(R u65 Z233 65)⟩,⟨Z1101,(R (R (R Z5156 u78 78) u96 96) u127 127),Z1101,Z1101⟩,⟨Z1771,Z6118,Z1771,Z1771⟩,⟨(R Z2653 u56 56),Z7024,(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨Z455,(R Z4168 u78 78),Z455,Z455⟩,⟨Z1173,(R Z5363 u96 96),Z1173,Z1173⟩,⟨Z2018,Z6462,Z2018,Z2018⟩,⟨(R u120 Z2882 120),Z7236,(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨(R u109 Z659 109),(R (R (R Z4758 u72 72) u78 78) u96 96),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u26 Z1312 26),(R (R Z5561 u102 102) u112 112),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u107 Z2230 107),Z6803,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R u126 Z3207 126) u128 128),(R Z7375 u16 16),(R (R u126 Z3207 126) u128 128),(R (R u126 Z3207 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3564,Z7570,(R u65 Z70 65)⟩,⟨(R Z1014 u28 28),(R Z5028 u127 127),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨(R Z1543 u62 62),(R Z5844 u112 112),(R Z1543 u62 62),(R Z1543 u62 62)⟩,⟨(R u113 Z2513 113),Z6946,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z273,Z3769,Z7799,Z273⟩,⟨Z1121,(R (R Z5191 u78 78) u127 127),Z1121,Z1121⟩,⟨(R u107 Z1830 107),(R Z6236 u16 16),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2688 49),Z7077,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R Z4339 u102 102),(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨Z1190,(R Z5398 u112 112),Z1190,Z1190⟩,⟨Z2051,Z6714,Z2051,Z2051⟩,⟨(R u26 Z2962 26),(R Z7304 u16 16),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z4805 u72 72) u102 102),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1382 u28 28),(R (R Z5671 u96 96) u127 127),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u43 Z2247 43),Z6849,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3325,Z7414,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3615,Z7608,(R u65 Z128 65)⟩,⟨Z1031,(R (R Z5068 u78 78) u112 112),Z1031,Z1031⟩,⟨Z1586,Z5994,Z1586,Z1586⟩,⟨(R u113 Z2550 113),Z6967,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z341,Z3821,Z341,Z341⟩,⟨Z1137,Z5255,Z1137,Z1137⟩,⟨Z1877,Z6296,Z1877,Z1877⟩,⟨(R (R Z2756 u56 56) u62 62),(R Z7175 u16 16),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4560 u96 96) u102 102),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1207,(R Z5464 u96 96),Z1207,Z1207⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6749,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u107 Z3028 107),(R Z7325 u16 16),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4861 u72 72) u96 96),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1412,(R (R Z5716 u96 96) u127 127),Z1412,Z1412⟩,⟨(R u45 Z2308 45),Z6875,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3392,Z7440,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3465,Z7489,(R u65 Z20 65)⟩,⟨Z944,(R Z4912 u78 78),Z944,Z944⟩,⟨Z1493,(R (R Z5765 u96 96) u102 102),Z1493,Z1493⟩,⟨Z2329,Z6912,Z2329,Z2329⟩⟩,⟨⟨(R Z192 u72 72),Z3684,Z7661,(R Z192 u72 72)⟩,⟨Z1083,(R (R Z5133 u78 78) u112 112),Z1083,Z1083⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6070,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2612 113),Z7005,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z374 u16 16),(R (R Z4031 u72 72) u112 112),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1158,(R (R Z5306 u112 112) u127 127),Z1158,Z1158⟩,⟨Z1950,Z6406,Z1950,Z1950⟩,⟨(R u120 Z2819 120),Z7211,(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R u92 Z610 92),(R Z4700 u112 112),(R u92 Z610 92),(R u92 Z610 92)⟩,⟨(R u26 Z1261 26),(R Z5527 u112 112),(R u26 Z1261 26),(R u26 Z1261 26)⟩,⟨(R u43 Z2210 43),Z6784,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u126 (R u109 Z3141 109) 126),(R Z7351 u16 16),(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3525,Z7533,(R u1 Z42 1)⟩,⟨(R Z988 u81 81),(R Z4997 u112 112),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1518,(R Z5806 u127 127),Z1518,Z1518⟩,⟨(R u49 Z2490 49),(R Z6930 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z247,Z3735,Z7776,Z247⟩,⟨Z1105,(R (R Z5164 u78 78) u127 127),Z1105,Z1105⟩,⟨(R Z1779 u102 102),(R Z6169 u16 16),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u120 Z2661 120),Z7031,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R u26 Z471 26),Z4200,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1178,(R (R Z5374 u96 96) u102 102),Z1178,Z1178⟩,⟨Z2025,Z6474,Z2025,Z2025⟩,⟨(R u120 Z2889 120),Z7270,(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨(R Z665 u78 78),(R (R Z4765 u72 72) u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u26 Z1316 26),(R Z5578 u112 112),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u107 Z2235 107),Z6812,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u64 Z3220 64),Z7398,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3572,Z7574,(R u1 Z89 1)⟩,⟨Z1019,(R Z5041 u127 127),Z1019,Z1019⟩,⟨Z1573,(R (R Z5856 u112 112) u127 127),Z1573,Z1573⟩,⟨Z2522,Z6951,Z2522,Z2522⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u102 102),Z3794,Z7808,(R (R (R Z297 u72 72) u78 78) u102 102)⟩,⟨Z1125,(R Z5207 u127 127),Z1125,Z1125⟩,⟨Z1849,(R Z6244 u16 16),Z1849,Z1849⟩,⟨(R u113 Z2712 113),Z7101,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4352 u112 112),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1194,(R (R Z5411 u112 112) u127 127),Z1194,Z1194⟩,⟨Z2058,Z6719,Z2058,Z2058⟩,⟨Z2975,(R Z7309 u16 16),Z2975,Z2975⟩⟩,⟨⟨Z772,(R (R Z4816 u72 72) u96 96),Z772,Z772⟩,⟨(R u92 Z1387 92),(R Z5688 u112 112),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u43 Z2252 43),Z6853,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3337,Z7419,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z159,Z3619,Z7623,Z159⟩,⟨(R u92 Z1035 92),(R Z5076 u78 78),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z1590,Z6012,Z1590,Z1590⟩,⟨(R u113 Z2554 113),Z6973,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3842,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1142,Z5265,Z1142,Z1142⟩,⟨Z1882,Z6304,Z1882,Z1882⟩,⟨(R u126 (R u120 Z2762 120) 126),(R Z7180 u16 16),(R u126 (R u120 Z2762 120) 126),(R u126 (R u120 Z2762 120) 126)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R Z4580 u96 96),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1215,(R (R Z5468 u96 96) u112 112),Z1215,Z1215⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6758,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u107 Z3045 107),(R Z7330 u16 16),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z896,(R (R (R Z4867 u72 72) u96 96) u127 127),Z896,Z896⟩,⟨(R u92 Z1459 92),(R (R Z5731 u102 102) u127 127),(R u92 Z1459 92),(R u92 Z1459 92)⟩,⟨(R u45 Z2312 45),Z6888,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3401,Z7455,Z3401,Z3401⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3495,Z7503,(R u65 Z25 65)⟩,⟨Z959,(R Z4927 u96 96),Z959,Z959⟩,⟨Z1498,(R Z5771 u96 96),Z1498,Z1498⟩,⟨(R u45 Z2334 45),(R Z6917 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u1 Z200 1),Z3707,Z7669,(R u1 Z200 1)⟩,⟨(R Z1093 u81 81),(R Z5145 u78 78),(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6078,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2617 113),Z7010,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z379 u16 16),(R Z4084 u96 96),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1162,(R Z5326 u127 127),Z1162,Z1162⟩,⟨Z1962,Z6422,Z1962,Z1962⟩,⟨(R u120 Z2867 120),Z7223,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u45 Z622 45),(R (R Z4741 u72 72) u96 96),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1292,(R Z5542 u96 96),Z1292,Z1292⟩,⟨(R u43 Z2218 43),Z6789,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u126 Z3191 126),(R Z7365 u16 16),(R u126 Z3191 126),(R u126 Z3191 126)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3539,Z7541,(R u65 Z62 65)⟩,⟨Z993,(R Z5011 u127 127),Z993,Z993⟩,⟨Z1522,(R (R Z5822 u102 102) u127 127),Z1522,Z1522⟩,⟨(R u49 Z2496 49),Z6935,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z258,Z3759,Z7782,Z258⟩,⟨Z1109,(R (R (R Z5171 u78 78) u102 102) u127 127),Z1109,Z1109⟩,⟨Z1784,Z6174,Z1784,Z1784⟩,⟨(R u120 Z2667 120),(R Z7053 u16 16),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R u26 Z478 26),(R Z4224 u102 102),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1182,(R Z5379 u96 96),Z1182,Z1182⟩,⟨Z2035,Z6482,Z2035,Z2035⟩,⟨Z2893,(R Z7295 u16 16),Z2893,Z2893⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4779 u72 72) u112 112),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u26 Z1326 26),(R Z5658 u112 112),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u107 Z2239 107),Z6823,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u64 Z3274 64),Z7403,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3589,Z7597,(R u1 Z104 1)⟩,⟨(R u92 Z1023 92),(R (R Z5050 u112 112) u127 127),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1577,Z5954,Z1577,Z1577⟩,⟨(R u49 Z2526 49),Z6957,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z306,Z3800,Z306,Z306⟩,⟨Z1129,Z5224,Z1129,Z1129⟩,⟨Z1863,(R Z6252 u16 16),Z1863,Z1863⟩,⟨(R u113 Z2719 113),Z7137,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u43 Z532 43),(R Z4420 u127 127),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1198,(R Z5426 u112 112),Z1198,Z1198⟩,⟨Z2067,Z6726,Z2067,Z2067⟩,⟨Z2986,(R Z7314 u16 16),Z2986,Z2986⟩⟩,⟨⟨Z776,(R (R Z4839 u72 72) u96 96),Z776,Z776⟩,⟨(R u92 Z1391 92),(R (R Z5701 u112 112) u127 127),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u107 Z2276 107),Z6859,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3359,Z7425,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z164,Z3635,Z7635,Z164⟩,⟨Z1045,(R (R Z5083 u78 78) u112 112),Z1045,Z1045⟩,⟨Z1610,(R Z6040 u16 16),Z1610,Z1610⟩,⟨(R u113 Z2558 113),Z6977,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z351 u72 72),Z3860,(R Z351 u72 72),(R Z351 u72 72)⟩,⟨Z1146,(R Z5270 u96 96),Z1146,Z1146⟩,⟨Z1886,Z6320,Z1886,Z1886⟩,⟨(R u120 Z2773 120),(R Z7184 u16 16),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R Z4604 u112 112),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R Z1224 u56 56),Z5475,(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z2176,(R Z6767 u16 16),Z2176,Z2176⟩,⟨(R Z3076 u28 28),(R Z7336 u16 16),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨Z906,(R (R (R Z4878 u72 72) u102 102) u112 112),Z906,Z906⟩,⟨(R u92 (R Z1463 u90 90) 92),(R Z5744 u112 112),(R u92 (R Z1463 u90 90) 92),(R u92 (R Z1463 u90 90) 92)⟩,⟨(R u109 Z2316 109),Z6895,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3437,Z7459,Z3437,Z3437⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3455,Z7466,(R u1 Z4 1)⟩,⟨(R (R Z930 u81 81) u90 90),(R (R Z4889 u72 72) u112 112),(R (R Z930 u81 81) u90 90),(R (R Z930 u81 81) u90 90)⟩,⟨Z1468,(R Z5755 u96 96),Z1468,Z1468⟩,⟨(R u109 Z2322 109),Z6904,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z177,Z3653,Z7653,Z177⟩,⟨Z1067,(R Z5104 u78 78),Z1067,Z1067⟩,⟨(R (R Z1622 u96 96) u127 127),Z6050,(R (R Z1622 u96 96) u127 127),(R (R Z1622 u96 96) u127 127)⟩,⟨(R u49 Z2579 49),Z6984,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z359,Z3875,Z359,Z359⟩,⟨Z1151,(R Z5280 u112 112),Z1151,Z1151⟩,⟨(R u45 Z1892 45),Z6340,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2807,Z7190,Z2807,Z2807⟩⟩,⟨⟨(R u92 Z599 92),(R (R Z4648 u102 102) u127 127),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R u120 Z1234 120),(R Z5489 u112 112),(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨Z2199,(R Z6774 u16 16),Z2199,Z2199⟩,⟨(R u92 Z3098 92),(R Z7344 u16 16),(R u92 Z3098 92),(R u92 Z3098 92)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3505,Z7510,(R (R u65 Z34 65) u81 81)⟩,⟨Z971,(R Z4956 u96 96),Z971,Z971⟩,⟨Z1509,(R (R Z5780 u96 96) u112 112),Z1509,Z1509⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6923 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3715,Z7707,(R u65 Z226 65)⟩,⟨Z1098,(R (R Z5151 u78 78) u96 96),Z1098,Z1098⟩,⟨Z1754,Z6088,Z1754,Z1754⟩,⟨(R Z2650 u56 56),Z7018,(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4132 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1167,(R Z5353 u96 96),Z1167,Z1167⟩,⟨Z2000,Z6442,Z2000,Z2000⟩,⟨(R u120 Z2876 120),Z7231,(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨(R u45 Z637 45),(R (R Z4754 u72 72) u78 78),(R u45 Z637 45),(R u45 Z637 45)⟩,⟨(R (R Z1302 u81 81) u90 90),(R Z5548 u96 96),(R (R Z1302 u81 81) u90 90),(R (R Z1302 u81 81) u90 90)⟩,⟨(R u107 Z2227 107),Z6798,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u126 Z3204 126),(R Z7372 u16 16),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3555,Z7564,(R u65 Z67 65)⟩,⟨Z1002,(R Z5018 u96 96),Z1002,Z1002⟩,⟨(R u26 Z1531 26),(R (R Z5836 u102 102) u127 127),(R u26 Z1531 26),(R u26 Z1531 26)⟩,⟨(R u113 Z2509 113),Z6942,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z269,Z3764,Z7791,Z269⟩,⟨Z1114,(R (R Z5182 u78 78) u127 127),Z1114,Z1114⟩,⟨(R u107 Z1819 107),Z6198,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2678,(R Z7062 u16 16),Z2678,Z2678⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R Z4296 u112 112),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨Z1187,(R Z5391 u102 102),Z1187,Z1187⟩,⟨Z2047,Z6612,Z2047,Z2047⟩,⟨Z2942,(R Z7301 u16 16),Z2942,Z2942⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4794 u72 72) u112 112),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1360,(R Z5666 u96 96),Z1360,Z1360⟩,⟨(R u43 Z2244 43),Z6833,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3319,Z7409,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3599,Z7602,(R u65 Z125 65)⟩,⟨Z1028,(R Z5064 u78 78),Z1028,Z1028⟩,⟨Z1582,Z5978,Z1582,Z1582⟩,⟨(R u49 Z2531 49),Z6964,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z322,Z3817,Z322,Z322⟩,⟨Z1134,Z5247,Z1134,Z1134⟩,⟨Z1874,(R Z6274 u16 16),Z1874,Z1874⟩,⟨Z2734,Z7142,Z2734,Z2734⟩⟩,⟨⟨(R u107 Z551 107),(R Z4536 u112 112),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1203,(R Z5454 u96 96),Z1203,Z1203⟩,⟨(R (R (R Z2097 u72 72) u102 102) u112 112),Z6739,(R (R (R Z2097 u72 72) u102 102) u112 112),(R (R (R Z2097 u72 72) u102 102) u112 112)⟩,⟨(R u43 Z3009 43),(R Z7321 u16 16),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4858 u72 72) u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1397,(R Z5711 u96 96),Z1397,Z1397⟩,⟨(R u45 Z2300 45),Z6870,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3382,Z7432,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3462,Z7479,(R u1 Z14 1)⟩,⟨(R (R Z934 u81 81) u90 90),(R (R Z4902 u72 72) u127 127),(R (R Z934 u81 81) u90 90),(R (R Z934 u81 81) u90 90)⟩,⟨Z1488,(R (R Z5761 u96 96) u102 102),Z1488,Z1488⟩,⟨(R u109 Z2326 109),Z6909,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R Z188 u72 72),Z3677,Z7657,(R Z188 u72 72)⟩,⟨Z1076,(R (R Z5114 u78 78) u127 127),Z1076,Z1076⟩,⟨(R u64 Z1634 64),Z6058,(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u113 Z2603 113),Z7002,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z366,Z3890,Z366,Z366⟩,⟨Z1155,(R Z5298 u112 112),Z1155,Z1155⟩,⟨(R u109 Z1936 109),Z6384,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R Z2812 u56 56),Z7203,(R Z2812 u56 56),(R Z2812 u56 56)⟩⟩,⟨⟨(R u92 Z607 92),(R Z4689 u127 127),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨(R u26 Z1255 26),(R Z5500 u112 112),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2203,Z6780,Z2203,Z2203⟩,⟨(R u45 Z3125 45),(R Z7348 u16 16),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3519,Z7520,(R u1 Z38 1)⟩,⟨(R Z984 u81 81),(R Z4969 u96 96),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1515,(R (R Z5791 u102 102) u112 112),Z1515,Z1515⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6927 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R u65 Z237 65),Z3722,Z7771,(R u65 Z237 65)⟩,⟨Z1102,(R Z5159 u78 78),Z1102,Z1102⟩,⟨Z1772,Z6122,Z1772,Z1772⟩,⟨(R Z2654 u56 56),Z7025,(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨Z459,(R (R Z4172 u78 78) u112 112),Z459,Z459⟩,⟨Z1175,(R Z5368 u112 112),Z1175,Z1175⟩,⟨Z2020,Z6464,Z2020,Z2020⟩,⟨(R u120 Z2885 120),Z7240,(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨(R u109 Z660 109),(R (R (R Z4760 u72 72) u78 78) u102 102),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u26 Z1313 26),(R (R Z5565 u102 102) u127 127),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u107 Z2232 107),Z6806,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R u126 Z3208 126) u128 128),(R Z7379 u16 16),(R (R u126 Z3208 126) u128 128),(R (R u126 Z3208 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3566,Z7571,(R u65 Z71 65)⟩,⟨Z1016,(R Z5030 u102 102),Z1016,Z1016⟩,⟨(R u126 Z1554 126),(R (R Z5846 u112 112) u127 127),(R u126 Z1554 126),(R u126 Z1554 126)⟩,⟨(R u113 Z2515 113),Z6947,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3773,Z7801,(R (R Z294 u72 72) u78 78)⟩,⟨Z1122,Z5197,Z1122,Z1122⟩,⟨Z1833,(R Z6238 u16 16),Z1833,Z1833⟩,⟨(R u49 Z2693 49),Z7083,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z512,(R Z4340 u102 102),Z512,Z512⟩,⟨Z1191,(R Z5403 u112 112),Z1191,Z1191⟩,⟨Z2053,(R Z6715 u16 16),Z2053,Z2053⟩,⟨(R u26 Z2966 26),(R Z7305 u16 16),(R u26 Z2966 26),(R u26 Z2966 26)⟩⟩,⟨⟨Z755,(R (R Z4808 u72 72) u112 112),Z755,Z755⟩,⟨(R Z1383 u28 28),(R Z5675 u112 112),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u43 Z2248 43),Z6850,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3326,Z7415,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3616,Z7614,(R u65 Z130 65)⟩,⟨(R u92 Z1032 92),(R Z5070 u78 78),(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨Z1587,Z5996,Z1587,Z1587⟩,⟨(R u113 Z2551 113),Z6968,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z343,Z3823,Z343,Z343⟩,⟨Z1138,(R Z5257 u127 127),Z1138,Z1138⟩,⟨Z1879,Z6298,Z1879,Z1879⟩,⟨(R Z2757 u56 56),(R Z7176 u16 16),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4564 u96 96),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1209,(R (R Z5465 u96 96) u102 102),Z1209,Z1209⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6752,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u107 Z3033 107),(R Z7326 u16 16),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z883,(R (R Z4862 u72 72) u96 96),Z883,Z883⟩,⟨(R u92 Z1447 92),(R Z5720 u112 112),(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨(R u45 Z2309 45),Z6884,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3393,Z7441,Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3488,Z7492,(R u65 Z21 65)⟩,⟨Z945,(R Z4915 u78 78),Z945,Z945⟩,⟨Z1494,(R (R (R Z5767 u96 96) u102 102) u127 127),Z1494,Z1494⟩,⟨(R u45 Z2330 45),Z6913,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R Z193 u72 72),Z3686,Z7662,(R Z193 u72 72)⟩,⟨(R Z1089 u81 81),(R (R Z5137 u78 78) u127 127),(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z6072,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2613 113),Z7006,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z375 u16 16),(R (R Z4032 u72 72) u112 112),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1159,(R Z5311 u127 127),Z1159,Z1159⟩,⟨Z1955,Z6414,Z1955,Z1955⟩,⟨(R u120 Z2820 120),Z7213,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u92 Z611 92),(R (R Z4708 u112 112) u127 127),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨Z1266,(R Z5532 u96 96),Z1266,Z1266⟩,⟨(R u43 Z2212 43),Z6785,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u109 Z3150 109),(R Z7362 u16 16),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3528,Z7534,(R u1 Z43 1)⟩,⟨Z989,(R Z5001 u127 127),Z989,Z989⟩,⟨Z1519,(R Z5808 u112 112),Z1519,Z1519⟩,⟨(R u49 Z2491 49),Z6932,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z249,Z3739,Z7777,Z249⟩,⟨Z1106,(R (R Z5166 u78 78) u102 102),Z1106,Z1106⟩,⟨(R Z1780 u102 102),(R Z6170 u16 16),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨Z2662,Z7032,Z2662,Z2662⟩⟩,⟨⟨Z472,Z4212,Z472,Z472⟩,⟨Z1179,(R Z5375 u96 96),Z1179,Z1179⟩,⟨Z2028,Z6476,Z2028,Z2028⟩,⟨(R (R u120 Z2890 120) u128 128),Z7283,(R (R u120 Z2890 120) u128 128),(R (R u120 Z2890 120) u128 128)⟩⟩,⟨⟨Z688,(R (R (R Z4767 u72 72) u78 78) u127 127),Z688,Z688⟩,⟨(R u26 Z1317 26),(R (R Z5580 u112 112) u127 127),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u107 Z2236 107),Z6814,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3237,Z7399,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3574,Z7576,(R u1 Z91 1)⟩,⟨(R u92 Z1020 92),(R Z5042 u112 112),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z1574,(R Z5861 u127 127),Z1574,Z1574⟩,⟨(R u49 Z2523 49),Z6953,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z3795,Z7837,(R (R Z298 u78 78) u102 102)⟩,⟨Z1126,(R Z5212 u96 96),Z1126,Z1126⟩,⟨Z1850,(R Z6246 u16 16),Z1850,Z1850⟩,⟨(R u113 Z2713 113),Z7109,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u43 Z528 43),(R Z4368 u127 127),(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1195,(R Z5416 u127 127),Z1195,Z1195⟩,⟨Z2060,Z6722,Z2060,Z2060⟩,⟨(R u126 Z2978 126),(R Z7311 u16 16),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z773,(R (R Z4821 u72 72) u112 112),Z773,Z773⟩,⟨(R u92 Z1388 92),(R Z5693 u112 112),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u107 Z2270 107),Z6856,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3339,Z7420,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z160,Z3620,Z7627,Z160⟩,⟨Z1038,(R (R Z5078 u78 78) u96 96),Z1038,Z1038⟩,⟨Z1591,Z6034,Z1591,Z1591⟩,⟨(R u113 Z2555 113),Z6974,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z348 u72 72),Z3854,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1143,(R Z5267 u127 127),Z1143,Z1143⟩,⟨Z1883,Z6306,Z1883,Z1883⟩,⟨(R u120 Z2764 120),(R Z7181 u16 16),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4588 u96 96) u127 127),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1218,(R Z5470 u96 96),Z1218,Z1218⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6760,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z3047 u127 127),(R Z7332 u16 16),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨(R u26 Z897 26),(R (R Z4868 u72 72) u102 102),(R u26 Z897 26),(R u26 Z897 26)⟩,⟨(R (R u92 (R Z1460 u90 90) 92) u96 96),(R Z5737 u127 127),(R (R u92 (R Z1460 u90 90) 92) u96 96),(R (R u92 (R Z1460 u90 90) 92) u96 96)⟩,⟨(R u109 Z2313 109),Z6889,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3432,Z7456,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3496,Z7504,(R u65 Z27 65)⟩,⟨Z960,(R Z4932 u112 112),Z960,Z960⟩,⟨Z1499,(R (R Z5773 u96 96) u127 127),Z1499,Z1499⟩,⟨(R u45 Z2336 45),(R Z6918 u16 16),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u1 Z201 1),Z3708,Z7678,(R u1 Z201 1)⟩,⟨(R Z1094 u81 81),(R (R Z5147 u78 78) u127 127),(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6080,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2626,Z7011,Z2626,Z2626⟩⟩,⟨⟨(R u1 Z414 1),Z4100,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1163,(R Z5330 u96 96),Z1163,Z1163⟩,⟨Z1965,Z6426,Z1965,Z1965⟩,⟨(R u120 Z2869 120),Z7225,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u45 Z625 45),(R (R Z4746 u72 72) u112 112),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1293,(R (R Z5543 u96 96) u102 102),Z1293,Z1293⟩,⟨(R u43 Z2223 43),Z6790,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u126 Z3193 126),(R Z7366 u16 16),(R u126 Z3193 126),(R u126 Z3193 126)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3542,Z7542,(R u65 Z63 65)⟩,⟨Z995,(R Z5012 u96 96),Z995,Z995⟩,⟨(R u26 Z1524 26),(R (R Z5823 u102 102) u112 112),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u49 Z2505 49),Z6937,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z261,Z3760,Z7783,Z261⟩,⟨Z1110,(R (R Z5173 u78 78) u112 112),Z1110,Z1110⟩,⟨(R u43 Z1789 43),Z6182,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u120 Z2671 120),(R Z7056 u16 16),(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨Z489,Z4232,Z489,Z489⟩,⟨Z1183,(R (R Z5381 u96 96) u127 127),Z1183,Z1183⟩,⟨Z2041,Z6498,Z2041,Z2041⟩,⟨(R u49 Z2902 49),(R Z7296 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4783 u72 72) u127 127),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u26 Z1327 26),Z5660,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u107 Z2240 107),Z6824,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u64 Z3283 64),Z7405,(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3591,Z7598,(R u65 Z115 65)⟩,⟨(R u92 Z1024 92),(R Z5055 u127 127),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1578,Z5956,Z1578,Z1578⟩,⟨(R u49 Z2527 49),Z6959,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z308,Z3810,Z308,Z308⟩,⟨Z1130,(R Z5225 u96 96),Z1130,Z1130⟩,⟨Z1866,(R Z6261 u16 16),Z1866,Z1866⟩,⟨(R u113 Z2720 113),Z7138,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4476 u96 96),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1199,(R Z5430 u127 127),Z1199,Z1199⟩,⟨(R Z2072 u56 56),Z6727,(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨(R u126 Z2989 126),(R Z7316 u16 16),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R (R (R Z826 u78 78) u96 96) u112 112),(R (R Z4844 u72 72) u112 112),(R (R (R Z826 u78 78) u96 96) u112 112),(R (R (R Z826 u78 78) u96 96) u112 112)⟩,⟨(R u92 Z1392 92),(R Z5706 u127 127),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u107 Z2277 107),Z6860,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3372,Z7426,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z165,Z3639,Z7639,Z165⟩,⟨Z1046,(R (R Z5087 u78 78) u127 127),Z1046,Z1046⟩,⟨Z1612,Z6042,Z1612,Z1612⟩,⟨Z2575,Z6978,Z2575,Z2575⟩⟩,⟨⟨Z352,Z3861,Z352,Z352⟩,⟨Z1147,(R Z5271 u96 96),Z1147,Z1147⟩,⟨Z1887,Z6326,Z1887,Z1887⟩,⟨(R u126 (R u120 Z2775 120) 126),(R Z7185 u16 16),(R u126 (R u120 Z2775 120) 126),(R u126 (R u120 Z2775 120) 126)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R Z4620 u127 127),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R Z1225 u56 56),(R Z5476 u112 112),(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨Z2177,(R Z6768 u16 16),Z2177,Z2177⟩,⟨(R u92 Z3082 92),(R Z7337 u16 16),(R u92 Z3082 92),(R u92 Z3082 92)⟩⟩,⟨⟨Z921,(R (R Z4880 u72 72) u102 102),Z921,Z921⟩,⟨(R (R u92 Z1464 92) u96 96),(R (R Z5746 u112 112) u127 127),(R (R u92 Z1464 92) u96 96),(R (R u92 Z1464 92) u96 96)⟩,⟨(R u109 Z2317 109),Z6897,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3439,Z7461,Z3439,Z3439⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3456,Z7474,(R u1 Z5 1)⟩,⟨(R (R Z931 u81 81) u90 90),(R (R Z4893 u72 72) u127 127),(R (R Z931 u81 81) u90 90),(R (R Z931 u81 81) u90 90)⟩,⟨Z1471,(R (R Z5756 u96 96) u112 112),Z1471,Z1471⟩,⟨(R u109 Z2323 109),Z6905,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z182,Z3670,Z7654,Z182⟩,⟨Z1068,(R (R Z5105 u78 78) u96 96),Z1068,Z1068⟩,⟨(R (R Z1623 u96 96) u127 127),Z6052,(R (R Z1623 u96 96) u127 127),(R (R Z1623 u96 96) u127 127)⟩,⟨(R u49 Z2588 49),Z6987,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z360,Z3880,Z360,Z360⟩,⟨Z1152,(R Z5284 u127 127),Z1152,Z1152⟩,⟨Z1913,Z6350,Z1913,Z1913⟩,⟨(R Z2809 u56 56),Z7193,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z602,(R Z4656 u112 112),Z602,Z602⟩,⟨(R u120 Z1240 120),(R Z5493 u127 127),(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨Z2200,(R Z6775 u16 16),Z2200,Z2200⟩,⟨(R Z3099 u128 128),(R Z7345 u16 16),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨Z35,Z3506,Z7514,Z35⟩,⟨Z980,Z4960,Z980,Z980⟩,⟨Z1510,(R (R (R Z5782 u96 96) u112 112) u127 127),Z1510,Z1510⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6924 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3716,Z7708,(R u65 Z227 65)⟩,⟨Z1099,(R (R (R Z5152 u78 78) u96 96) u112 112),Z1099,Z1099⟩,⟨Z1755,Z6092,Z1755,Z1755⟩,⟨(R Z2651 u56 56),Z7022,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4152 u78 78) u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1168,(R Z5358 u112 112),Z1168,Z1168⟩,⟨Z2006,Z6458,Z2006,Z2006⟩,⟨(R u120 Z2878 120),Z7233,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u45 Z638 45),(R (R Z4756 u72 72) u78 78),(R u45 Z638 45),(R u45 Z638 45)⟩,⟨(R (R Z1304 u81 81) u90 90),(R (R Z5550 u96 96) u127 127),(R (R Z1304 u81 81) u90 90),(R (R Z1304 u81 81) u90 90)⟩,⟨(R u107 Z2228 107),Z6800,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R u126 Z3205 126) u128 128),(R Z7373 u16 16),(R (R u126 Z3205 126) u128 128),(R (R u126 Z3205 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3557,Z7567,(R u65 Z68 65)⟩,⟨Z1005,(R (R Z5020 u96 96) u127 127),Z1005,Z1005⟩,⟨Z1533,(R Z5838 u112 112),Z1533,Z1533⟩,⟨(R u113 Z2511 113),Z6943,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z270,Z3765,Z7797,Z270⟩,⟨Z1115,(R (R Z5184 u78 78) u112 112),Z1115,Z1115⟩,⟨(R u107 Z1827 107),Z6218,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2681,Z7068,Z2681,Z2681⟩⟩,⟨⟨(R Z509 u90 90),(R Z4332 u96 96),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1188,(R (R Z5392 u102 102) u112 112),Z1188,Z1188⟩,⟨Z2048,Z6692,Z2048,Z2048⟩,⟨Z2946,(R Z7302 u16 16),Z2946,Z2946⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4798 u72 72) u127 127),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1371,(R (R Z5667 u96 96) u112 112),Z1371,Z1371⟩,⟨(R u43 Z2245 43),Z6834,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3320,Z7411,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3613,Z7605,(R u65 Z126 65)⟩,⟨(R u92 Z1029 92),(R (R Z5065 u78 78) u102 102),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1584,Z5982,Z1584,Z1584⟩,⟨(R u49 Z2532 49),Z6965,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z323,Z3818,Z323,Z323⟩,⟨Z1135,(R Z5248 u96 96),Z1135,Z1135⟩,⟨Z1875,(R Z6280 u16 16),Z1875,Z1875⟩,⟨Z2744,(R Z7173 u16 16),Z2744,Z2744⟩⟩,⟨⟨(R u107 Z554 107),(R Z4552 u127 127),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1204,(R Z5459 u112 112),Z1204,Z1204⟩,⟨Z2102,Z6742,Z2102,Z2102⟩,⟨(R u43 Z3015 43),(R Z7323 u16 16),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4859 u72 72) u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1403,(R (R Z5712 u96 96) u112 112),Z1403,Z1403⟩,⟨(R u45 Z2301 45),Z6871,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3388,Z7435,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3463,Z7480,(R u1 Z18 1)⟩,⟨Z936,(R Z4905 u78 78),Z936,Z936⟩,⟨Z1489,(R (R Z5762 u96 96) u102 102),Z1489,Z1489⟩,⟨(R u109 Z2327 109),Z6910,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨(R Z189 u72 72),Z3680,Z7658,(R Z189 u72 72)⟩,⟨Z1077,(R Z5127 u78 78),Z1077,Z1077⟩,⟨(R u64 Z1640 64),Z6066,(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u113 Z2604 113),Z7003,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z369,(R (R Z4012 u72 72) u96 96),Z369,Z369⟩,⟨Z1156,(R Z5302 u127 127),Z1156,Z1156⟩,⟨(R Z1939 u102 102),Z6402,(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u120 Z2816 120),Z7204,(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R u92 Z608 92),(R Z4691 u127 127),(R u92 Z608 92),(R u92 Z608 92)⟩,⟨(R u26 Z1258 26),(R (R Z5502 u112 112) u127 127),(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z2204,Z6781,Z2204,Z2204⟩,⟨(R u126 (R u109 Z3137 109) 126),(R Z7349 u16 16),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3521,Z7531,(R u1 Z39 1)⟩,⟨(R Z985 u81 81),(R Z4978 u127 127),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1516,(R (R Z5795 u102 102) u127 127),Z1516,Z1516⟩,⟨(R u64 Z2452 64),(R Z6928 u16 16),(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨(R u65 Z239 65),Z3724,Z7772,(R u65 Z239 65)⟩,⟨Z1103,(R (R Z5160 u78 78) u112 112),Z1103,Z1103⟩,⟨Z1777,Z6124,Z1777,Z1777⟩,⟨(R u120 Z2659 120),Z7027,(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨Z463,(R (R Z4188 u78 78) u127 127),Z463,Z463⟩,⟨Z1176,(R Z5372 u127 127),Z1176,Z1176⟩,⟨Z2021,Z6466,Z2021,Z2021⟩,⟨(R (R u120 Z2887 120) u128 128),Z7257,(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z4761 u72 72) u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u26 Z1314 26),(R Z5572 u112 112),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u107 Z2233 107),Z6809,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u126 Z3209 126),(R Z7388 u16 16),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩⟩,⟨⟨⟨Z87,Z3569,Z7572,Z87⟩,⟨(R u92 Z1017 92),(R (R Z5031 u102 102) u112 112),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨(R (R (R Z1566 u78 78) u90 90) u96 96),(R Z5851 u127 127),(R (R (R Z1566 u78 78) u90 90) u96 96),(R (R (R Z1566 u78 78) u90 90) u96 96)⟩,⟨(R u113 Z2518 113),Z6948,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),Z3774,Z7803,(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨Z1123,(R Z5198 u96 96),Z1123,Z1123⟩,⟨Z1837,(R Z6240 u16 16),Z1837,Z1837⟩,⟨(R u49 Z2694 49),Z7086,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4349 u112 112),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1192,(R Z5407 u127 127),Z1192,Z1192⟩,⟨Z2054,Z6716,Z2054,Z2054⟩,⟨(R Z2967 u62 62),(R Z7307 u16 16),(R Z2967 u62 62),(R Z2967 u62 62)⟩⟩,⟨⟨Z758,(R Z4810 u72 72),Z758,Z758⟩,⟨(R Z1384 u28 28),(R (R Z5682 u102 102) u112 112),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u43 Z2249 43),Z6851,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3327,Z7417,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z141,Z3617,Z7619,Z141⟩,⟨(R u92 Z1033 92),(R (R Z5072 u78 78) u127 127),(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨Z1588,Z6006,Z1588,Z1588⟩,⟨(R u113 Z2552 113),Z6969,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z344,Z3825,Z344,Z344⟩,⟨Z1139,(R Z5258 u96 96),Z1139,Z1139⟩,⟨Z1880,Z6300,Z1880,Z1880⟩,⟨(R Z2759 u62 62),(R Z7177 u16 16),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z559,(R Z4568 u96 96),Z559,Z559⟩,⟨Z1212,(R Z5466 u96 96),Z1212,Z1212⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6755,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u107 Z3035 107),(R Z7327 u16 16),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u26 Z894 26),(R (R (R Z4863 u72 72) u96 96) u112 112),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R u92 Z1448 92),(R Z5724 u127 127),(R u92 Z1448 92),(R u92 Z1448 92)⟩,⟨(R u45 Z2310 45),(R Z6885 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3395,Z7453,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3489,Z7497,(R u65 Z23 65)⟩,⟨Z957,(R (R Z4916 u78 78) u112 112),Z957,Z957⟩,⟨Z1496,(R Z5768 u96 96),Z1496,Z1496⟩,⟨(R u45 Z2331 45),Z6914,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z194,Z3691,Z7663,Z194⟩,⟨(R Z1090 u81 81),(R (R Z5138 u78 78) u96 96),(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z6074,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2614 113),Z7007,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z377 u16 16),(R (R Z4048 u72 72) u127 127),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1160,(R Z5317 u96 96),Z1160,Z1160⟩,⟨Z1956,Z6416,Z1956,Z1956⟩,⟨(R u120 Z2823 120),Z7215,(R u120 Z2823 120),(R u120 Z2823 120)⟩⟩,⟨⟨Z613,(R Z4728 u127 127),Z613,Z613⟩,⟨Z1270,(R Z5537 u112 112),Z1270,Z1270⟩,⟨(R u43 Z2213 43),Z6787,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u109 Z3151 109),(R Z7363 u16 16),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3531,Z7535,(R u1 Z44 1)⟩,⟨Z990,(R Z5002 u96 96),Z990,Z990⟩,⟨(R u26 Z1520 26),(R (R Z5810 u112 112) u127 127),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u49 Z2493 49),Z6933,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z251,Z3756,Z7778,Z251⟩,⟨Z1107,(R (R (R Z5167 u78 78) u102 102) u112 112),Z1107,Z1107⟩,⟨Z1781,(R Z6171 u16 16),Z1781,Z1781⟩,⟨(R u120 Z2665 120),(R Z7037 u16 16),(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨(R u26 Z475 26),(R Z4216 u96 96),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1180,(R Z5376 u96 96),Z1180,Z1180⟩,⟨Z2029,Z6478,Z2029,Z2029⟩,⟨(R (R u120 Z2891 120) u128 128),(R Z7293 u16 16),(R (R u120 Z2891 120) u128 128),(R (R u120 Z2891 120) u128 128)⟩⟩,⟨⟨(R Z692 u16 16),(R Z4769 u72 72),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u26 Z1324 26),(R Z5585 u127 127),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u107 Z2237 107),Z6820,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u64 Z3270 64),Z7400,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3575,Z7579,(R u1 Z92 1)⟩,⟨Z1021,(R Z5046 u127 127),Z1021,Z1021⟩,⟨Z1575,(R (R Z5867 u112 112) u127 127),Z1575,Z1575⟩,⟨(R u49 Z2524 49),Z6955,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u102 102),Z3797,(R (R (R Z299 u72 72) u78 78) u102 102),(R (R (R Z299 u72 72) u78 78) u102 102)⟩,⟨Z1127,(R Z5217 u112 112),Z1127,Z1127⟩,⟨Z1853,(R Z6248 u16 16),Z1853,Z1853⟩,⟨(R u113 Z2714 113),Z7110,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u43 Z530 43),(R Z4384 u96 96),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1196,(R Z5421 u96 96),Z1196,Z1196⟩,⟨Z2062,Z6723,Z2062,Z2062⟩,⟨(R u126 Z2983 126),(R Z7312 u16 16),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨Z774,(R (R Z4825 u72 72) u127 127),Z774,Z774⟩,⟨(R u92 Z1389 92),(R Z5697 u127 127),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u107 Z2271 107),Z6857,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3351,Z7421,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z161,Z3632,Z7628,Z161⟩,⟨Z1042,(R Z5079 u78 78),Z1042,Z1042⟩,⟨Z1592,Z6036,Z1592,Z1592⟩,⟨(R u113 Z2556 113),Z6975,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z349 u72 72),Z3858,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1144,(R Z5268 u96 96),Z1144,Z1144⟩,⟨Z1884,Z6314,Z1884,Z1884⟩,⟨(R u126 Z2769 126),(R Z7182 u16 16),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R Z4592 u102 102),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1222,(R (R Z5472 u96 96) u127 127),Z1222,Z1222⟩,⟨Z2155,(R Z6764 u16 16),Z2155,Z2155⟩,⟨Z3052,(R Z7334 u16 16),Z3052,Z3052⟩⟩,⟨⟨(R u26 Z898 26),(R (R Z4871 u72 72) u112 112),(R u26 Z898 26),(R u26 Z898 26)⟩,⟨(R (R u92 (R Z1461 u90 90) 92) u96 96),(R Z5738 u112 112),(R (R u92 (R Z1461 u90 90) 92) u96 96),(R (R u92 (R Z1461 u90 90) 92) u96 96)⟩,⟨(R u109 Z2314 109),Z6890,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3433,Z7457,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3498,Z7507,(R u65 Z28 65)⟩,⟨Z962,(R Z4936 u127 127),Z962,Z962⟩,⟨Z1500,(R (R Z5774 u96 96) u112 112),Z1500,Z1500⟩,⟨(R u45 Z2338 45),(R Z6919 u16 16),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u1 Z206 1),Z3710,Z7683,(R u1 Z206 1)⟩,⟨Z1095,(R (R Z5148 u78 78) u96 96),Z1095,Z1095⟩,⟨Z1731,Z6082,Z1731,Z1731⟩,⟨Z2628,Z7012,Z2628,Z2628⟩⟩,⟨⟨Z429,(R Z4104 u112 112),Z429,Z429⟩,⟨Z1164,(R Z5332 u102 102),Z1164,Z1164⟩,⟨Z1967,Z6430,Z1967,Z1967⟩,⟨(R u120 Z2870 120),Z7227,(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨(R u45 Z627 45),(R (R Z4750 u72 72) u127 127),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1296,(R Z5544 u96 96),Z1296,Z1296⟩,⟨(R u43 Z2224 43),Z6794,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u126 Z3201 126),(R Z7367 u16 16),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3545,Z7544,(R u65 Z64 65)⟩,⟨Z996,(R (R Z5013 u96 96) u102 102),Z996,Z996⟩,⟨(R u26 Z1525 26),(R (R Z5827 u102 102) u127 127),(R u26 Z1525 26),(R u26 Z1525 26)⟩,⟨(R u113 Z2506 113),Z6938,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z262,Z3761,Z7784,Z262⟩,⟨Z1111,(R Z5175 u78 78),Z1111,Z1111⟩,⟨Z1807,Z6186,Z1807,Z1807⟩,⟨(R u120 Z2672 120),(R Z7057 u16 16),(R u120 Z2672 120),(R u120 Z2672 120)⟩⟩,⟨⟨Z500,(R Z4233 u112 112),Z500,Z500⟩,⟨Z1184,Z5384,Z1184,Z1184⟩,⟨Z2043,Z6572,Z2043,Z2043⟩,⟨(R u113 Z2928 113),(R Z7298 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z696,(R Z4784 u72 72),Z696,Z696⟩,⟨(R (R u26 Z1328 26) u28 28),(R Z5662 u127 127),(R (R u26 Z1328 26) u28 28),(R (R u26 Z1328 26) u28 28)⟩,⟨(R u107 Z2241 107),Z6825,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u64 (R (R Z3290 u56 56) u62 62) 64),Z7406,(R u64 (R (R Z3290 u56 56) u62 62) 64),(R u64 (R (R Z3290 u56 56) u62 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3593,Z7599,(R u65 Z116 65)⟩,⟨Z1025,(R Z5057 u78 78),Z1025,Z1025⟩,⟨Z1579,(R Z5966 u16 16),Z1579,Z1579⟩,⟨(R u49 Z2528 49),Z6960,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z309,Z3811,Z309,Z309⟩,⟨Z1131,Z5226,Z1131,Z1131⟩,⟨Z1869,(R Z6262 u16 16),Z1869,Z1869⟩,⟨(R u113 Z2725 113),Z7139,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4496 u112 112),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1200,(R Z5444 u96 96),Z1200,Z1200⟩,⟨(R Z2074 u56 56),Z6728,(R Z2074 u56 56),(R Z2074 u56 56)⟩,⟨(R Z2996 u90 90),(R Z7317 u16 16),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R (R (R (R Z827 u72 72) u78 78) u96 96) u112 112),(R (R Z4848 u72 72) u127 127),(R (R (R (R Z827 u72 72) u78 78) u96 96) u112 112),(R (R (R (R Z827 u72 72) u78 78) u96 96) u112 112)⟩,⟨(R u92 Z1393 92),(R Z5708 u96 96),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u107 Z2278 107),Z6861,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3375,Z7428,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z166,Z3641,Z7640,Z166⟩,⟨Z1063,(R (R Z5092 u78 78) u96 96),Z1063,Z1063⟩,⟨Z1615,Z6044,Z1615,Z1615⟩,⟨(R u49 Z2576 49),Z6979,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z354,Z3862,Z354,Z354⟩,⟨Z1148,(R (R Z5272 u96 96) u112 112),Z1148,Z1148⟩,⟨Z1888,Z6332,Z1888,Z1888⟩,⟨(R u126 Z2778 126),(R Z7186 u16 16),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R u92 Z594 92),(R Z4624 u102 102),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R Z1226 u56 56),(R Z5480 u127 127),(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨Z2178,(R Z6770 u16 16),Z2178,Z2178⟩,⟨(R u92 Z3087 92),(R Z7338 u16 16),(R u92 Z3087 92),(R u92 Z3087 92)⟩⟩,⟨⟨Z922,(R (R (R Z4882 u72 72) u102 102) u127 127),Z922,Z922⟩,⟨(R (R u92 (R Z1465 u90 90) 92) u96 96),(R Z5751 u127 127),(R (R u92 (R Z1465 u90 90) 92) u96 96),(R (R u92 (R Z1465 u90 90) 92) u96 96)⟩,⟨(R u109 Z2319 109),(R Z6901 u16 16),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3451,Z7462,Z3451,Z3451⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3458,Z7475,(R u1 Z8 1)⟩,⟨(R Z932 u81 81),(R (R Z4895 u72 72) u112 112),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1477,(R Z5758 u96 96),Z1477,Z1477⟩,⟨(R u109 Z2324 109),Z6906,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z183,Z3672,Z7655,Z183⟩,⟨Z1070,(R (R Z5107 u78 78) u102 102),Z1070,Z1070⟩,⟨Z1627,Z6054,Z1627,Z1627⟩,⟨(R u49 Z2591 49),Z6988,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z363,Z3881,Z363,Z363⟩,⟨Z1153,(R (R Z5287 u102 102) u112 112),Z1153,Z1153⟩,⟨(R u109 Z1930 109),Z6356,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2810 u56 56),Z7194,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u92 Z603 92),(R Z4672 u127 127),(R u92 Z603 92),(R u92 Z603 92)⟩,⟨(R (R Z1248 u72 72) u96 96),(R Z5494 u112 112),(R (R Z1248 u72 72) u96 96),(R (R Z1248 u72 72) u96 96)⟩,⟨Z2201,(R Z6777 u16 16),Z2201,Z2201⟩,⟨Z3105,(R Z7346 u16 16),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3512,Z7517,(R u1 Z36 1)⟩,⟨Z982,(R Z4961 u112 112),Z982,Z982⟩,⟨Z1513,(R (R Z5787 u96 96) u127 127),Z1513,Z1513⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6925 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3719,Z7710,(R u65 Z232 65)⟩,⟨Z1100,(R (R Z5154 u78 78) u96 96),Z1100,Z1100⟩,⟨Z1756,(R Z6108 u16 16),Z1756,Z1756⟩,⟨Z2652,Z7023,Z2652,Z2652⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4160 u78 78) u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1169,(R Z5362 u127 127),Z1169,Z1169⟩,⟨Z2012,Z6460,Z2012,Z2012⟩,⟨(R u120 Z2879 120),Z7234,(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4757 u72 72) u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R Z1305 u81 81) u90 90),(R Z5558 u127 127),(R (R Z1305 u81 81) u90 90),(R (R Z1305 u81 81) u90 90)⟩,⟨(R u107 Z2229 107),Z6801,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R (R u126 Z3206 126) u128 128),(R Z7374 u16 16),(R (R u126 Z3206 126) u128 128),(R (R u126 Z3206 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3563,Z7569,(R u65 Z69 65)⟩,⟨Z1008,(R Z5024 u112 112),Z1008,Z1008⟩,⟨(R u26 Z1536 26),(R Z5842 u127 127),(R u26 Z1536 26),(R u26 Z1536 26)⟩,⟨(R u113 Z2512 113),Z6944,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z272,Z3767,Z7798,Z272⟩,⟨Z1116,(R (R (R Z5186 u78 78) u112 112) u127 127),Z1116,Z1116⟩,⟨(R u107 Z1828 107),(R Z6234 u16 16),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2682 49),Z7073,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R Z4337 u102 102),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z1189,(R (R Z5396 u102 102) u127 127),Z1189,Z1189⟩,⟨Z2049,Z6713,Z2049,Z2049⟩,⟨(R u26 Z2956 26),(R Z7303 u16 16),(R u26 Z2956 26),(R u26 Z2956 26)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4803 u72 72) u96 96),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1381 u28 28),(R Z5669 u96 96),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u43 Z2246 43),Z6848,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3322,Z7412,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3614,Z7607,(R u65 Z127 65)⟩,⟨(R u92 Z1030 92),(R Z5067 u78 78),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1585,Z5984,Z1585,Z1585⟩,⟨(R u113 Z2549 113),Z6966,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z340,Z3820,Z340,Z340⟩,⟨Z1136,(R Z5253 u112 112),Z1136,Z1136⟩,⟨Z1876,(R Z6288 u16 16),Z1876,Z1876⟩,⟨(R (R Z2755 u56 56) u62 62),(R Z7174 u16 16),(R (R Z2755 u56 56) u62 62),(R (R Z2755 u56 56) u62 62)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4556 u96 96),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1206,(R Z5463 u127 127),Z1206,Z1206⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6748 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u43 Z3018 43),(R Z7324 u16 16),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z4860 u72 72) u96 96) u102 102),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1404,(R Z5714 u96 96),Z1404,Z1404⟩,⟨(R u45 Z2305 45),Z6872,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3390,Z7436,Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3464,Z7483,(R u65 Z19 65)⟩,⟨Z941,(R (R Z4911 u78 78) u96 96),Z941,Z941⟩,⟨Z1490,(R (R (R Z5763 u96 96) u102 102) u112 112),Z1490,Z1490⟩,⟨(R u109 Z2328 109),Z6911,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R Z190 u72 72),Z3683,Z7660,(R Z190 u72 72)⟩,⟨Z1082,(R (R Z5128 u78 78) u96 96),Z1082,Z1082⟩,⟨(R (R Z1646 u16 16) u28 28),Z6068,(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,⟨(R u113 Z2605 113),Z7004,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z372,(R (R Z4029 u72 72) u112 112),Z372,Z372⟩,⟨Z1157,(R Z5304 u112 112),Z1157,Z1157⟩,⟨Z1949,Z6404,Z1949,Z1949⟩,⟨(R u120 Z2817 120),Z7206,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z609,(R Z4692 u127 127),Z609,Z609⟩,⟨(R u26 Z1260 26),(R Z5507 u127 127),(R u26 Z1260 26),(R u26 Z1260 26)⟩,⟨Z2206,Z6782,Z2206,Z2206⟩,⟨(R u126 (R u109 Z3139 109) 126),(R Z7350 u16 16),(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3524,Z7532,(R u1 Z41 1)⟩,⟨(R Z986 u81 81),(R Z4992 u96 96),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1517,(R Z5802 u112 112),Z1517,Z1517⟩,⟨(R Z2457 u16 16),(R Z6929 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z244,Z3733,Z7773,Z244⟩,⟨Z1104,(R Z5162 u78 78),Z1104,Z1104⟩,⟨(R Z1778 u102 102),Z6140,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u120 Z2660 120),Z7029,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u26 Z465 26),Z4196,(R u26 Z465 26),(R u26 Z465 26)⟩,⟨Z1177,(R Z5373 u96 96),Z1177,Z1177⟩,⟨Z2022,Z6468,Z2022,Z2022⟩,⟨(R (R u120 Z2888 120) u128 128),Z7266,(R (R u120 Z2888 120) u128 128),(R (R u120 Z2888 120) u128 128)⟩⟩,⟨⟨(R u109 Z664 109),(R (R (R Z4763 u72 72) u78 78) u112 112),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u26 Z1315 26),(R Z5576 u127 127),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u107 Z2234 107),Z6810,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R u126 Z3210 126) u128 128),(R Z7393 u16 16),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩⟩,⟨⟨⟨Z88,Z3570,Z7573,Z88⟩,⟨Z1018,(R (R Z5035 u102 102) u127 127),Z1018,Z1018⟩,⟨Z1572,(R Z5854 u112 112),Z1572,Z1572⟩,⟨(R u113 (R Z2521 u81 81) 113),Z6950,(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3793,Z7806,(R (R Z296 u72 72) u102 102)⟩,⟨Z1124,(R Z5203 u112 112),Z1124,Z1124⟩,⟨Z1848,(R Z6242 u16 16),Z1848,Z1848⟩,⟨(R u113 Z2708 113),Z7098,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u43 Z521 43),(R Z4351 u112 112),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1193,(R Z5409 u112 112),Z1193,Z1193⟩,⟨Z2056,Z6718,Z2056,Z2056⟩,⟨(R u126 Z2973 126),(R Z7308 u16 16),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨Z764,(R (R Z4812 u72 72) u127 127),Z764,Z764⟩,⟨(R Z1385 u28 28),(R (R Z5686 u102 102) u127 127),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u43 Z2251 43),Z6852,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3328,Z7418,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z158,Z3618,Z7620,Z158⟩,⟨Z1034,(R Z5074 u78 78),Z1034,Z1034⟩,⟨Z1589,Z6008,Z1589,Z1589⟩,⟨(R u113 Z2553 113),Z6971,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z346,Z3830,Z346,Z346⟩,⟨Z1140,(R Z5263 u112 112),Z1140,Z1140⟩,⟨Z1881,Z6302,Z1881,Z1881⟩,⟨(R (R Z2760 u56 56) u62 62),(R Z7179 u16 16),(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩⟩,⟨⟨Z565,(R (R Z4572 u96 96) u112 112),Z565,Z565⟩,⟨Z1213,(R Z5467 u96 96),Z1213,Z1213⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6756,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u107 Z3041 107),(R Z7328 u16 16),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z895,(R (R Z4865 u72 72) u96 96),Z895,Z895⟩,⟨(R u92 Z1449 92),(R (R Z5727 u102 102) u112 112),(R u92 Z1449 92),(R u92 Z1449 92)⟩,⟨(R u45 Z2311 45),Z6886,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3399,Z7454,Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3491,Z7501,(R u65 Z24 65)⟩,⟨Z958,(R (R Z4920 u78 78) u127 127),Z958,Z958⟩,⟨Z1497,(R (R Z5769 u96 96) u112 112),Z1497,Z1497⟩,⟨(R u45 Z2333 45),Z6915,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3694,Z7665,(R u1 Z195 1)⟩,⟨(R Z1091 u81 81),(R (R Z5143 u78 78) u112 112),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6076,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2616 113),Z7009,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z378 u16 16),(R Z4052 u78 78),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1161,(R Z5322 u112 112),Z1161,Z1161⟩,⟨Z1959,Z6418,Z1959,Z1959⟩,⟨(R Z2839 u127 127),Z7216,(R Z2839 u127 127),(R Z2839 u127 127)⟩⟩,⟨⟨Z618,(R (R Z4733 u72 72) u78 78),Z618,Z618⟩,⟨Z1280,(R Z5541 u127 127),Z1280,Z1280⟩,⟨(R u43 Z2214 43),Z6788,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u126 Z3189 126),(R Z7364 u16 16),(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3536,Z7536,(R u1 Z45 1)⟩,⟨Z992,(R Z5007 u112 112),Z992,Z992⟩,⟨Z1521,(R Z5815 u127 127),Z1521,Z1521⟩,⟨(R u49 Z2495 49),Z6934,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z256,Z3758,Z7779,Z256⟩,⟨Z1108,(R (R Z5169 u78 78) u102 102),Z1108,Z1108⟩,⟨(R Z1782 u102 102),(R Z6172 u16 16),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u120 Z2666 120),Z7050,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R u26 Z476 26),Z4220,(R u26 Z476 26),(R u26 Z476 26)⟩,⟨Z1181,(R (R Z5377 u96 96) u112 112),Z1181,Z1181⟩,⟨Z2032,Z6480,Z2032,Z2032⟩,⟨(R (R u120 Z2892 120) u128 128),(R Z7294 u16 16),(R (R u120 Z2892 120) u128 128),(R (R u120 Z2892 120) u128 128)⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4774 u72 72) u96 96),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u26 Z1325 26),(R Z5653 u96 96),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u107 Z2238 107),Z6821,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u64 Z3271 64),Z7402,(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3578,Z7584,(R u1 Z100 1)⟩,⟨Z1022,(R Z5048 u112 112),Z1022,Z1022⟩,⟨Z1576,Z5903,Z1576,Z1576⟩,⟨(R u49 Z2525 49),Z6956,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z300,Z3799,Z300,Z300⟩,⟨Z1128,(R Z5221 u127 127),Z1128,Z1128⟩,⟨Z1856,(R Z6250 u16 16),Z1856,Z1856⟩,⟨(R u113 Z2718 113),Z7112,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4404 u112 112),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1197,(R Z5423 u102 102),Z1197,Z1197⟩,⟨Z2064,Z6725,Z2064,Z2064⟩,⟨(R u126 Z2984 126),(R Z7313 u16 16),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨Z775,(R Z4838 u72 72),Z775,Z775⟩,⟨(R u92 Z1390 92),(R Z5699 u112 112),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u107 Z2272 107),Z6858,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3357,Z7423,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z162,Z3633,Z7634,Z162⟩,⟨Z1044,(R Z5082 u78 78),Z1044,Z1044⟩,⟨Z1609,(R Z6038 u16 16),Z1609,Z1609⟩,⟨(R u113 Z2557 113),Z6976,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z350 u72 72),Z3859,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1145,(R (R Z5269 u96 96) u102 102),Z1145,Z1145⟩,⟨Z1885,Z6316,Z1885,Z1885⟩,⟨(R u126 (R u120 Z2771 120) 126),(R Z7183 u16 16),(R u126 (R u120 Z2771 120) 126),(R u126 (R u120 Z2771 120) 126)⟩⟩,⟨⟨(R Z589 u28 28),Z4596,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R Z1223 u56 56),(R Z5473 u102 102),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z2175,(R Z6766 u16 16),Z2175,Z2175⟩,⟨(R u64 Z3063 64),(R Z7335 u16 16),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R u26 Z901 26),(R (R Z4875 u72 72) u127 127),(R u26 Z901 26),(R u26 Z901 26)⟩,⟨(R (R u92 (R Z1462 u90 90) 92) u96 96),(R Z5742 u127 127),(R (R u92 (R Z1462 u90 90) 92) u96 96),(R (R u92 (R Z1462 u90 90) 92) u96 96)⟩,⟨(R u109 Z2315 109),Z6892,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3434,Z7458,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3500,Z7508,(R u65 Z30 65)⟩,⟨Z967,(R Z4942 u96 96),Z967,Z967⟩,⟨Z1501,(R Z5776 u96 96),Z1501,Z1501⟩,⟨(R u126 (R u109 Z2361 109) 126),(R Z6920 u16 16),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨(R u65 Z221 65),Z3712,Z7697,(R u65 Z221 65)⟩,⟨Z1096,(R (R (R Z5149 u78 78) u96 96) u102 102),Z1096,Z1096⟩,⟨Z1742,Z6084,Z1742,Z1742⟩,⟨Z2648,Z7014,Z2648,Z2648⟩⟩,⟨⟨(R u65 Z434 65),(R Z4120 u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1165,(R Z5335 u112 112),Z1165,Z1165⟩,⟨Z1968,Z6434,Z1968,Z1968⟩,⟨(R u120 Z2872 120),Z7229,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u45 Z628 45),(R (R Z4751 u72 72) u78 78),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1299,(R Z5545 u96 96),Z1299,Z1299⟩,⟨(R u43 Z2225 43),Z6795,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u126 Z3202 126),(R Z7368 u16 16),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3546,Z7552,(R u65 Z65 65)⟩,⟨Z999,(R Z5015 u96 96),Z999,Z999⟩,⟨Z1527,(R (R Z5829 u102 102) u112 112),Z1527,Z1527⟩,⟨(R u113 Z2507 113),Z6940,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z263,Z3762,Z7787,Z263⟩,⟨Z1112,(R (R Z5177 u78 78) u127 127),Z1112,Z1112⟩,⟨(R u107 Z1815 107),Z6188,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u120 Z2673 120),(R Z7059 u16 16),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R Z4236 u112 112),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨Z1185,(R Z5385 u112 112),Z1185,Z1185⟩,⟨Z2044,Z6586,Z2044,Z2044⟩,⟨(R u113 Z2934 113),(R Z7299 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z697 u16 16),(R (R Z4789 u72 72) u96 96),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R (R u26 Z1330 26) u28 28),(R Z5663 u96 96),(R (R u26 Z1330 26) u28 28),(R (R u26 Z1330 26) u28 28)⟩,⟨Z2242,Z6830,Z2242,Z2242⟩,⟨Z3317,Z7407,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3595,Z7600,(R u65 Z117 65)⟩,⟨(R u92 Z1026 92),(R Z5059 u78 78),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z1580,Z5972,Z1580,Z1580⟩,⟨(R u49 Z2529 49),Z6962,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z310,Z3813,Z310,Z310⟩,⟨Z1132,(R Z5230 u112 112),Z1132,Z1132⟩,⟨Z1870,(R Z6264 u16 16),Z1870,Z1870⟩,⟨(R u113 Z2726 113),Z7140,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4512 u127 127),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1201,(R Z5449 u112 112),Z1201,Z1201⟩,⟨(R Z2075 u56 56),(R Z6732 u16 16),(R Z2075 u56 56),(R Z2075 u56 56)⟩,⟨Z2999,(R Z7318 u16 16),Z2999,Z2999⟩⟩,⟨⟨(R (R (R Z828 u72 72) u96 96) u112 112),(R (R Z4849 u72 72) u96 96),(R (R (R Z828 u72 72) u96 96) u112 112),(R (R (R Z828 u72 72) u96 96) u112 112)⟩,⟨(R u92 Z1394 92),(R (R Z5709 u96 96) u102 102),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R Z2294 u112 112),Z6863,(R Z2294 u112 112),(R Z2294 u112 112)⟩,⟨Z3378,Z7429,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z167,Z3649,Z7641,Z167⟩,⟨Z1064,(R (R Z5097 u78 78) u112 112),Z1064,Z1064⟩,⟨(R (R Z1620 u96 96) u127 127),Z6046,(R (R Z1620 u96 96) u127 127),(R (R Z1620 u96 96) u127 127)⟩,⟨(R u49 Z2577 49),Z6980,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z356,Z3866,Z356,Z356⟩,⟨Z1149,(R Z5274 u96 96),Z1149,Z1149⟩,⟨Z1889,Z6334,Z1889,Z1889⟩,⟨Z2787,Z7188,Z2787,Z2787⟩⟩,⟨⟨Z596,(R Z4628 u102 102),Z596,Z596⟩,⟨(R Z1227 u56 56),(R (R Z5483 u102 102) u112 112),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z2180,(R Z6771 u16 16),Z2180,Z2180⟩,⟨(R u92 Z3093 92),(R Z7339 u16 16),(R u92 Z3093 92),(R u92 Z3093 92)⟩⟩,⟨⟨Z925,(R (R Z4884 u72 72) u112 112),Z925,Z925⟩,⟨Z1466,(R (R Z5753 u96 96) u102 102),Z1466,Z1466⟩,⟨(R u109 Z2320 109),Z6902,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3452,Z7463,Z3452,Z3452⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34813 ok34813)
