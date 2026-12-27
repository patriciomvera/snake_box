import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1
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
private def s17822 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 927851485944463432) (lf 90117) (lf 90117)) (node (lf 34638576115755) (lf 8781496952580097933360) (lf 34638576115755) (lf 34638576115755)) (lf 15503777959) (lf 3285391)) (node (node (lf 13892706439) (lf 9150422830154240180278) (lf 13892706439) (lf 13892706439)) (lf 1630403) (lf 62129856913457) (lf 136350985904248)) (node (node (lf 352291) (lf 9150503904843137646664) (lf 352291) (lf 352291)) (lf 1062962225558880396) (lf 9445854496202495295672) (lf 1080973874818842696)) (node (node (lf 1450033) (lf 91268994875406) (lf 1450033) (lf 1450033)) (lf 2040025) (lf 3309861) (lf 7822257240352062128152))) (node (node (node (lf 7158066364012550996100) (lf 1135039059036438640) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 1548475) (lf 7315742763) (lf 3506553)) (node (node (lf 10268876947) (lf 9298086854736732602422) (lf 10268876947) (lf 10268876947)) (lf 5302198343) (lf 141303419117745) (lf 138549404860462)) (node (node (lf 10847144907794593103878) (lf 9298113888429124780108) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 14027448521) (lf 141304224768245) (lf 1080977173353726030)) (node (node (lf 16308986035) (lf 129753513033766) (lf 16308986035) (lf 16308986035)) (lf 8389369941) (lf 3244349) (lf 7600977376260437671960))) (node (node (node (lf 9597689991) (lf 1116994970222805038) (lf 9597689991) (lf 9597689991)) (lf 35738356244527) (lf 68727060930637) (lf 94568200822808)) (node (node (lf 12282175639) (lf 9298059835337991585850) (lf 12282175639) (lf 12282175639)) (lf 12101532535098123534344) (lf 16980549875) (lf 1116999922186387510)) (node (node (lf 1044936279761125512) (lf 14161412144) (lf 1044936279761125512) (lf 1044936279761125512)) (lf 134704470204565) (lf 17249050817) (lf 94568200912920)) (node (node (lf 1098981675520786580) (lf 17181311024) (lf 1098981675520786580) (lf 1098981675520786580)) (lf 1925351) (lf 3375437) (lf 102266124582958))) (node (node (node (lf 13624254603) (lf 1117004865827602478) (lf 13624254603) (lf 13624254603)) (lf 11806208975238779568176) (lf 62129856929871) (lf 1080953530968047640)) (node (node (lf 972878684850667668) (lf 7600977398250670227520) (lf 972878684850667668) (lf 972878684850667668)) (lf 7181295691) (lf 16712130743) (lf 918839888039215168)) (node (node (lf 130304007577765) (lf 129751499767816) (lf 130304007577765) (lf 130304007577765)) (lf 2023635) (lf 3440913) (lf 927825091356901400)) (node (node (lf 12953526455) (lf 13960200254) (lf 12953526455) (lf 12953526455)) (lf 15638241477) (lf 3490135) (lf 1135007173199233078)))) (node (node (node (node (lf 77978150488493595035746308) (lf 927853684967718988) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 94905178124558541550600218) (lf 1153052358302613552) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 62129454243913) (lf 3457393)) (node (node (lf 1225005487863463944) (lf 8855301946572114755638) (lf 1225005487863463944) (lf 1225005487863463944)) (lf 55531042054213) (lf 1657386792662138928) (lf 107214597963822)) (node (node (lf 1400995) (lf 9150512912042392404040) (lf 1400995) (lf 1400995)) (lf 1504262753983479822) (lf 1007675) (lf 1117002671837872200)) (node (node (lf 7583834161) (lf 127552879132686) (lf 7583834161) (lf 7583834161)) (lf 16711884953) (lf 3309863) (lf 7527136356769936703512))) (node (node (node (lf 4630814725) (lf 918834384642424878) (lf 4630814725) (lf 4630814725)) (lf 16980091067) (lf 16846266603) (lf 3391869)) (node (node (lf 1253525) (lf 9298239977124063477814) (lf 1253525) (lf 1253525)) (lf 5302181895) (lf 16846332147) (lf 878304194132918326)) (node (node (lf 127005875298439) (lf 8855392031758801862734) (lf 127005875298439) (lf 127005875298439)) (lf 16174948553) (lf 1153060609606975676) (lf 1135020368882270286)) (node (node (lf 12013838485) (lf 97867943788586) (lf 12013838485) (lf 12013838485)) (lf 1769680) (lf 3440961) (lf 9298077831044803428376))) (node (node (node (lf 4899020807) (lf 927847081589604398) (lf 4899020807) (lf 4899020807)) (lf 4362592303) (lf 132507057823917) (lf 107212584632344)) (node (node (lf 1499287) (lf 9150512904345811009594) (lf 1499287) (lf 1499287)) (lf 128107132035269) (lf 16712114389) (lf 900822190994817082)) (node (node (lf 10994736874783047434250) (lf 15973638254) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 729159) (lf 1157563659344281792) (lf 900814493675225112)) (node (node (lf 105015777091763) (lf 103366441533496) (lf 105015777091763) (lf 105015777091763)) (lf 1925315) (lf 3359055) (lf 113261241024558))) (node (node (node (lf 5167489035) (lf 1135020364117164078) (lf 5167489035) (lf 5167489035)) (lf 106115691421881) (lf 7449960527) (lf 1134996726496591896)) (node (node (lf 3959644171) (lf 9298077853035035983936) (lf 3959644171) (lf 3959644171)) (lf 1679437) (lf 2039929) (lf 954868685058244672)) (node (node (lf 8707709976289488486564) (lf 7231952413996934955016) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1777753) (lf 3227925) (lf 1134990677302951960)) (node (node (lf 12416639129) (lf 17181474884) (lf 12416639129) (lf 12416639129)) (lf 16443547845) (lf 3318163) (lf 954865387127341114)))) (node (node (node (node (lf 1138823) (lf 1135019267827138636) (lf 1138823) (lf 1138823)) (node (lf 855787295844221098) (lf 140753864622196) (lf 855787295844221098) (lf 855787295844221098)) (lf 13282160193960349040712) (lf 3277173)) (node (node (lf 149536802717704) (lf 9150485880549023481910) (lf 149536802717704) (lf 149536802717704)) (lf 97926681079912863791333380) (lf 141303419363537) (lf 112163272884270)) (node (node (lf 1315106069256880132) (lf 9150666034429723279432) (lf 1315106069256880132) (lf 1315106069256880132)) (lf 114912858267791) (lf 16846315707) (lf 954875282128011340)) (node (node (lf 16174817457) (lf 96768029491236) (lf 16174817457) (lf 16174817457)) (lf 1007699) (lf 3309867) (lf 9150449835259330035736))) (node (node (node (lf 10000375941) (lf 1116992771199516718) (lf 10000375941) (lf 10000375941)) (lf 12953559213) (lf 16040943819) (lf 3539325)) (node (node (lf 1220741) (lf 7600923351756606799930) (lf 1220741) (lf 1220741)) (lf 13490512007) (lf 66528306159701) (lf 900827140072210486)) (node (node (lf 12416508041) (lf 9298276019115222040654) (lf 12416508041) (lf 12416508041)) (lf 1728707) (lf 210014909153390) (lf 1117009268907638868)) (node (node (lf 12416491669) (lf 13960036394) (lf 12416491669) (lf 12416491669)) (lf 876645) (lf 3342661) (lf 9298086838244058185752))) (node (node (node (lf 10268778629) (lf 1135012667535654958) (lf 10268778629) (lf 10268778629)) (lf 12953575611) (lf 139104127590573) (lf 878307490654584856)) (node (node (lf 10330428896601853558792) (lf 9298239979323086733370) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 128107132035209) (lf 16443547861) (lf 1080966176089964602)) (node (node (lf 129205167038635) (lf 93467615510536) (lf 129205167038635) (lf 129205167038635)) (lf 581655) (lf 3350935) (lf 1080958478770372632)) (node (node (lf 135802505322675) (lf 130854232637496) (lf 135802505322675) (lf 135802505322675)) (lf 8929278100447367282850) (lf 3539279) (lf 138550008840238))) (node (node (node (lf 11610988677) (lf 1117024657037197358) (lf 11610988677) (lf 11610988677)) (lf 869299194305118384) (lf 131957436268774) (lf 11543273518)) (node (node (lf 1540236) (lf 9298086860234290741312) (lf 1540236) (lf 1540236)) (lf 12249124504285601153036) (lf 13872496542763149099064) (lf 1116998271643877440)) (node (node (lf 26941189316623) (lf 9002893888271801679880) (lf 26941189316623) (lf 26941189316623)) (lf 8120901705) (lf 3424537) (lf 7600878297068635340824)) (node (node (lf 1515673) (lf 16376266868) (lf 1515673) (lf 1515673)) (lf 7047274567) (lf 3309923) (lf 900825490133680192)))) (node (node (node (node (lf 1204363) (lf 1135020367338766414) (lf 1204363) (lf 1204363)) (lf 1548349) (lf 16175145161) (lf 3408249)) (node (node (lf 945853788350218387) (lf 9150503894947532996662) (lf 945853788350218387) (lf 945853788350218387)) (lf 8412634141899923931268) (lf 132507057856689) (lf 131954482479150)) (node (node (lf 1876133) (lf 9150512914241415659596) (lf 1876133) (lf 1876133)) (lf 1071971074416656582) (lf 68727329366077) (lf 1117004870861127756)) (node (node (lf 11289920815357025861650) (lf 17181212708) (lf 11289920815357025861650) (lf 11289920815357025861650)) (lf 1728715) (lf 3227955) (lf 7822320290746845429784))) (node (node (node (lf 1105927) (lf 918836583665713198) (lf 1105927) (lf 1105927)) (lf 2072765) (lf 1941613) (lf 3441023)) (node (node (lf 1237015) (lf 9298023806540972556346) (lf 1237015) (lf 1237015)) (lf 40136939708425) (lf 68727329300565) (lf 954870335600754742)) (node (node (lf 15637880969) (lf 14161084424) (lf 15637880969) (lf 15637880969)) (lf 64327135043605) (lf 1720442135784570942) (lf 1135039058432458864)) (node (node (lf 1098981675520901284) (lf 107763951239216) (lf 1098981675520901284) (lf 1098981675520901284)) (lf 1925349) (lf 3424585) (lf 9150666008041444212760))) (node (node (node (lf 2885804043) (lf 1080973869248479278) (lf 2885804043) (lf 2885804043)) (lf 1581121) (lf 9298240007368015970476) (lf 918841536568459288)) (node (node (lf 10330573028832560988168) (lf 7822320312737077985344) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 8560262138234951729288) (lf 8121147447) (lf 900825483422728227)) (node (node (lf 97318390292621) (lf 103363220307976) (lf 97318390292621) (lf 97318390292621)) (lf 1777863) (lf 3244301) (lf 837753097467314200)) (node (node (lf 35737953558553) (lf 107764756545596) (lf 35737953558553) (lf 35737953558553)) (lf 7852630117) (lf 3490133) (lf 927841590339813430))) (node (node (node (lf 1171471) (lf 7379535399074901999670) (lf 1171471) (lf 1171471)) (lf 565315) (lf 131407344877774) (lf 113261241720910)) (node (node (lf 1556622) (lf 9150666030031676768320) (lf 1556622) (lf 1556622)) (lf 130306155323533) (lf 9445854497302812360888) (lf 927851485340483656)) (node (node (lf 61026049810471) (lf 1153051256106614792) (lf 61026049810471) (lf 61026049810471)) (lf 14564368585) (lf 3178789) (lf 9297978751853001097240)) (node (node (lf 1531963) (lf 17181802604) (lf 1531963) (lf 1531963)) (lf 16040927463) (lf 3342697) (lf 1080969475228827712))))) (node (node (node (node (node (lf 155653) (lf 1080973873275338824) (lf 155653) (lf 155653)) (node (lf 32439015923739) (lf 1153049059767681072) (lf 32439015923739) (lf 32439015923739)) (lf 9076870068535266164902) (lf 3375473)) (node (node (lf 113259295359110) (lf 9297996782744185028662) (lf 113259295359110) (lf 113259295359110)) (lf 1663171) (lf 62129722695729) (lf 136352529481848)) (node (node (lf 417827) (lf 9298077857433082495048) (lf 417827) (lf 417827)) (lf 1695823) (lf 2056315) (lf 1117002666804314147)) (node (node (lf 4362477615) (lf 96766553096206) (lf 4362477615) (lf 4362477615)) (lf 1777817) (lf 3326245) (lf 8855274908481676066840))) (node (node (node (lf 2483101701) (lf 1135043457082949752) (lf 2483101701) (lf 2483101701)) (lf 16980091067) (lf 7449960491) (lf 3187075)) (node (node (lf 1220755) (lf 8855392018564662329398) (lf 1220755) (lf 1220755)) (lf 6912811079) (lf 9445818464107210014896) (lf 138546787147822)) (node (node (lf 10847144912192639614982) (lf 9150666036628746534988) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 16174948559) (lf 141304224768237) (lf 1117005968225271886)) (node (node (lf 8929061901273685835922) (lf 130853024677926) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 8389369933) (lf 3350935) (lf 7822338305145354944536))) (node (node (node (lf 11208351879) (lf 1135009369000722478) (lf 11208351879) (lf 11208351879)) (lf 4362592315) (lf 13429788193594314408036) (lf 94568201084952)) (node (node (lf 1237139) (lf 7822338323837052616762) (lf 1237139) (lf 1237139)) (lf 12101532535098123517960) (lf 139104933028053) (lf 1135014320695902262)) (node (node (lf 1044936280432230536) (lf 14161477688) (lf 1044936280432230536) (lf 1044936280432230536)) (lf 1098997070630109380) (lf 17249018097) (lf 819749700382408728)) (node (node (lf 1499191) (lf 103366038880306) (lf 1499191) (lf 1499191)) (lf 1990887) (lf 3391821) (lf 105564659515438))) (node (node (node (lf 13624270987) (lf 1135019264605519918) (lf 13624270987) (lf 13624270987)) (lf 1441187619047702584) (lf 7584211023) (lf 1080971123154092056)) (node (node (lf 972878684850667656) (lf 7822338327135587500096) (lf 972878684850667656) (lf 972878684850667656)) (lf 99740291179273090748661770) (lf 16577880247) (lf 918841539252813888)) (node (node (lf 130304007577741) (lf 130851011411976) (lf 130304007577741) (lf 130304007577741)) (lf 1630359) (lf 3457297) (lf 954846689523777560)) (node (node (lf 1515703) (lf 13960249412) (lf 1515703) (lf 1515703)) (lf 15638241445) (lf 3539287) (lf 864793394579767354)))) (node (node (node (node (lf 1106053) (lf 954875282731991116) (lf 1106053) (lf 1106053)) (node (lf 94905178124557991190806554) (lf 1153029269094957112) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 66528037642341) (lf 3482023)) (node (node (lf 149534520999944) (lf 7600959378354602573878) (lf 149534520999944) (lf 149534520999944)) (lf 46734143692805) (lf 1657386792527921200) (lf 105564055535662)) (node (node (lf 1466531) (lf 9298086864632337252424) (lf 1466531) (lf 1466531)) (lf 1504262753983447054) (lf 16980599027) (lf 1135017068199903304)) (node (node (lf 12953460909) (lf 129751902421006) (lf 12953460909) (lf 12953460909)) (lf 761931) (lf 3162411) (lf 7600923333064909127704))) (node (node (node (lf 9463472261) (lf 927841584031383598) (lf 9463472261) (lf 9463472261)) (lf 12953559213) (lf 15906726091) (lf 3416479)) (node (node (lf 14295441557) (lf 9298276005921082507318) (lf 14295441557) (lf 14295441557)) (lf 98531217785703672605851654) (lf 16846315699) (lf 864791194952532022)) (node (node (lf 1035927981061849222) (lf 9150539936938691559502) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 1080978823360118984) (lf 1153060609606910140) (lf 1080980469741125716)) (node (node (lf 16443138197) (lf 101166478721066) (lf 16443138197) (lf 16443138197)) (lf 2097368) (lf 3473729) (lf 7822347312344609701912))) (node (node (node (lf 4899020805) (lf 954868679756480558) (lf 4899020805) (lf 4899020805)) (lf 4228341815) (lf 139104396091597) (lf 878301993096364056)) (node (node (lf 12282159239) (lf 9298086856935755857978) (lf 12282159239) (lf 12282159239)) (lf 114912455598217) (lf 139104664461525) (lf 900827140340645946)) (node (node (lf 10994736881380117200906) (lf 16376291444) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 974937) (lf 3227907) (lf 918828892184739864)) (node (node (lf 105015777091735) (lf 104465953177656) (lf 105015777091735) (lf 105015777091735)) (lf 1925283) (lf 3440975) (lf 116559775957038))) (node (node (node (lf 5167489029) (lf 1080980466318344238) (lf 5167489029) (lf 5167489029)) (lf 141300197744829) (lf 7449927759) (lf 1135014318682636312)) (node (node (lf 12617678988) (lf 7822347334334842257472) (lf 12617678988) (lf 12617678988)) (lf 12249124504285601153092) (lf 13872496543863466164312) (lf 954870336271843392)) (node (node (lf 8707709974640019669132) (lf 1153024867827154952) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 5973385289) (lf 3277077) (lf 7084369463003828371480)) (node (node (lf 16711622839) (lf 15570960488) (lf 16711622839) (lf 16711622839)) (lf 16443547813) (lf 3514795) (lf 1080966176693944378)))) (node (node (node (node (lf 1204359) (lf 954876382243618894) (lf 1204359) (lf 1204359)) (node (lf 1126004373065261234) (lf 1153051262549065832) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 16712016103) (lf 3342709)) (node (node (lf 149536802701320) (lf 9298059833138968330294) (lf 149536802701320) (lf 149536802701320)) (lf 97926681115941660810297348) (lf 141303419363505) (lf 116559171977262)) (node (node (lf 1315106069256880132) (lf 9298239987019668127816) (lf 1315106069256880132) (lf 1315106069256880132)) (lf 131405666967695) (lf 16846250171) (lf 954875284275494988)) (node (node (lf 131954281685164) (lf 103365099356196) (lf 131954281685164) (lf 131954281685164)) (lf 1007691) (lf 3457327) (lf 9298023787849274884120))) (node (node (node (lf 13221601413) (lf 1135007169977434158) (lf 13221601413) (lf 13221601413)) (lf 16980123837) (lf 16040943787) (lf 3359103)) (node (node (lf 14295408773) (lf 7822284280641524072506) (lf 14295408773) (lf 14295408773)) (lf 8486430125394151096454) (lf 68727329415253) (lf 918834390481076278)) (node (node (lf 12416491657) (lf 9150666041026793046100) (lf 12416491657) (lf 12416491657)) (lf 1990867) (lf 210014909153342) (lf 1135023667417153620)) (node (node (lf 16443187349) (lf 129753781469226) (lf 16443187349) (lf 16443187349)) (lf 876647) (lf 3293511) (lf 8855392002071987912728))) (node (node (node (lf 13490135177) (lf 918844280247222318) (lf 13490135177) (lf 13490135177)) (lf 12953575607) (lf 139104127393965) (lf 900809545872900120)) (node (node (lf 10330573011789929414664) (lf 9298276008120105762874) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 8560262142083443769540) (lf 9298276040563618513108) (lf 1080971125435793466)) (node (node (lf 1053944578930204834) (lf 96766150443016) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 974871) (lf 3482023) (lf 1116987275789402136)) (node (node (lf 9076653869361651925142) (lf 134152767569976) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 7315726437) (lf 3375445) (lf 864791195556511798))) (node (node (node (lf 13758472325) (lf 1135039055815114798) (lf 13758472325) (lf 13758472325)) (lf 1153027620231151800) (lf 1080995317913796814) (lf 13087637550)) (node (node (lf 12819030159) (lf 8855392024062220468288) (lf 12819030159) (lf 12819030159)) (lf 12249124504285601103884) (lf 141303956300021) (lf 1116999922857476160)) (node (node (lf 61026184060967) (lf 1153029265873731592) (lf 61026184060967) (lf 61026184060967)) (lf 5973286937) (lf 3473689) (lf 7822239225953552613400)) (node (node (lf 2039993) (lf 2097360) (lf 2039993) (lf 2039993)) (lf 7047274535) (lf 3178857) (lf 918839888643194944)))) (node (node (node (node (lf 1335435) (lf 1080980470345105492) (lf 1335435) (lf 1335435)) (lf 68723839311931) (lf 16712016073) (lf 3424633)) (node (node (lf 1220629) (lf 9298077847537477845046) (lf 1220629) (lf 1220629)) (lf 8412670170696942895236) (lf 141303419347153) (lf 136350381572142)) (node (node (lf 15369347237) (lf 9298086866831360507980) (lf 15369347237) (lf 15369347237)) (lf 936862535504150670) (lf 14020088513050675347548) (lf 1135019267223158860)) (node (node (lf 12550856883) (lf 96768163708966) (lf 12550856883) (lf 12550856883)) (lf 2056403) (lf 3359031) (lf 8855337958876459368472))) (node (node (node (lf 2617319431) (lf 927843783054671918) (lf 2617319431) (lf 2617319431)) (lf 16980091053) (lf 68727060930667) (lf 3473791)) (node (node (lf 3691192343) (lf 7600959380553625829434) (lf 3691192343) (lf 3691192343)) (lf 57729259970569) (lf 13724936101522781798484) (lf 1080963977066709046)) (node (node (lf 828759099600830600) (lf 14161313828) (lf 828759099600830600) (lf 828759099600830600)) (lf 102762974726248130400632900) (lf 141304224751857) (lf 1135039060579942512)) (node (node (lf 1098981675520901268) (lf 13960085552) (lf 1098981675520901268) (lf 1098981675520901268)) (lf 1990885) (lf 3457353) (lf 9298239960631389061144))) (node (node (node (lf 5033517067) (lf 1117002666804314158) (lf 5033517067) (lf 5033517067)) (lf 35738356260921) (lf 9298240007367613317292) (lf 927848735823216664)) (node (node (lf 10330573028832560971784) (lf 8855337980866691924032) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 8560262142083443769480) (lf 974903) (lf 900825489529700416)) (node (node (lf 130304007577771) (lf 107761266884616) (lf 130304007577771) (lf 130304007577771)) (lf 2023641) (lf 3293453) (lf 864774695634190360)) (node (node (lf 66524816023607) (lf 13960183868) (lf 66524816023607) (lf 66524816023607)) (lf 7852564517) (lf 3539285) (lf 954863188104085558))) (node (node (node (lf 5301723143) (lf 7527109351664846848054) (lf 5301723143) (lf 5301723143)) (lf 581699) (lf 1974385) (lf 113262785298510)) (node (node (lf 12751913102) (lf 9298239982621621616704) (lf 12751913102) (lf 12751913102)) (lf 130305886822541) (lf 9445854497302812229816) (lf 927851487487967304)) (node (node (lf 61026049810447) (lf 1153052355618258952) (lf 61026049810447) (lf 61026049810447)) (lf 16711885013) (lf 3195173) (lf 7379535382582227583000)) (node (node (lf 34638710399027) (lf 17181818990) (lf 34638710399027) (lf 34638710399027)) (lf 16577798375) (lf 3457387) (lf 1116998272247857216))))) (node (node (node (node (node (lf 90119) (lf 1117002670294368328) (lf 90119) (lf 90119)) (node (lf 94902964506261946789871642) (lf 9003074054247129382960) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 1908841) (lf 3408241)) (node (node (lf 3288457229) (lf 7379562420672666271798) (lf 3288457229) (lf 3288457229)) (lf 1613893) (lf 1657386792662171752) (lf 138550009159804)) (node (node (lf 1351843) (lf 7822347338732888768584) (lf 1351843) (lf 1351843)) (lf 1504262753983479878) (lf 1024123) (lf 1117002669690388552)) (node (node (lf 62126769446959) (lf 103363622961166) (lf 62126769446959) (lf 62126769446959)) (lf 16711885001) (lf 3162407) (lf 9150422813661565763608))) (node (node (node (lf 2483134469) (lf 837769590141796398) (lf 2483134469) (lf 2483134469)) (lf 12685107373) (lf 109412288176133265261412394) (lf 3219847)) (node (node (lf 14295408787) (lf 9298113876334496874550) (lf 14295408787) (lf 14295408787)) (lf 4899528711) (lf 1990771) (lf 138551552344110)) (node (node (lf 12282290311) (lf 9298239989218691383372) (lf 12282290311) (lf 12282290311)) (lf 14027432137) (lf 141304224768189) (lf 1117005970372755534)) (node (node (lf 12416606357) (lf 17181229094) (lf 12416606357) (lf 12416606357)) (lf 17248755921) (lf 3375425) (lf 8855355973274968883224))) (node (node (node (lf 13355835527) (lf 900825483422728238) (lf 13355835527) (lf 13355835527)) (lf 35738356211759) (lf 132507057873069) (lf 107213927677976)) (node (node (lf 12282159251) (lf 9150503897146556252218) (lf 12282159251) (lf 12282159251)) (lf 114912455614661) (lf 16980582645) (lf 864793393975787578)) (node (node (lf 1044936280432214152) (lf 1728720) (lf 1044936280432214152) (lf 1044936280432214152)) (lf 972894631594852500) (lf 17249018049) (lf 837764098891923480)) (node (node (lf 93696104730989123407855638) (lf 104465550524466) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1892547) (lf 3457357) (lf 109962706092078))) (node (node (node (lf 13624500363) (lf 954876376337989678) (lf 13624500363) (lf 13624500363)) (lf 1441187619047702576) (lf 7584210991) (lf 1116982327987077144)) (node (node (lf 972878684850651272) (lf 8855355995265201438784) (lf 972878684850651272) (lf 972878684850651272)) (lf 13893214411) (lf 16577781943) (lf 927847087293972544)) (node (node (lf 130303739076749) (lf 134149546344456) (lf 130303739076749) (lf 130303739076749)) (lf 2023575) (lf 3490065) (lf 1080947480969199640)) (node (node (lf 12416639129) (lf 129755526299716) (lf 12416639129) (lf 12416639129)) (lf 16443613413) (lf 3359067) (lf 900822191598796858)))) (node (node (node (node (lf 1138821) (lf 1080976072298594380) (lf 1138821) (lf 1138821)) (node (lf 138001528627387) (lf 8781713129760258621496) (lf 138001528627387) (lf 138001528627387)) (lf 66528037642313) (lf 3506545)) (node (node (lf 1225005487863463944) (lf 7822320307239519846454) (lf 1225005487863463944) (lf 1225005487863463944)) (lf 55531042086981) (lf 141303419363565) (lf 107215269134382)) (node (node (lf 160531180961796) (lf 8855392028460266979400) (lf 160531180961796) (lf 160531180961796)) (lf 12322920480632667160590) (lf 16980599019) (lf 1135017070347386952)) (node (node (lf 16174686381) (lf 130851414065166) (lf 16174686381) (lf 16174686381)) (lf 1007709) (lf 3195179) (lf 7822284261949826400280))) (node (node (node (lf 10000343173) (lf 954863182198259758) (lf 10000343173) (lf 10000343173)) (lf 1581245) (lf 15906726059) (lf 3441021)) (node (node (lf 10268876933) (lf 7379562422871689527354) (lf 10268876933) (lf 10268876933)) (lf 13893181639) (lf 9224480056519836713138) (lf 878307492667850806)) (node (node (lf 11879637129) (lf 9150666037728258162766) (lf 11879637129) (lf 11879637129)) (lf 696403) (lf 1139548161054703804) (lf 1080980471888609364)) (node (node (lf 12685090965) (lf 103365502009386) (lf 12685090965) (lf 12685090965)) (lf 2097360) (lf 3522881) (lf 8855364980474223640600))) (node (node (node (lf 4899151881) (lf 1080969471201902638) (lf 4899151881) (lf 4899151881)) (lf 4228341807) (lf 139104396091565) (lf 837759151089598488)) (node (node (lf 1253401) (lf 8855392020763685584954) (lf 1253401) (lf 1253401)) (lf 119310502109321) (lf 16980549861) (lf 918836589504331834)) (node (node (lf 90068884532267569981440010) (lf 1071972722408276028) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 729111) (lf 3252619) (lf 927836091439497240)) (node (node (lf 135802505339063) (lf 13960151096) (lf 135802505339063) (lf 135802505339063)) (lf 1990851) (lf 3457359) (lf 131952938975278))) (node (node (node (lf 1207006482449645572) (lf 1117009263874179118) (lf 1207006482449645572) (lf 1207006482449645572)) (lf 141300197744825) (lf 7449731119) (lf 11543101475)) (node (node (lf 1212556) (lf 8855365002464456196160) (lf 1212556) (lf 1212556)) (lf 12249052438445024641036) (lf 13872496543863466033208) (lf 1080969474624847936)) (node (node (lf 8707709976289488437388) (lf 936856483759947784) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 8120901717) (lf 3375385) (lf 7379517368183718068248)) (node (node (lf 1581241) (lf 15839395948) (lf 1581241) (lf 1581241)) (lf 15369543845) (lf 3195235) (lf 1116994973712973882)))) (node (node (node (node (lf 1335431) (lf 1080977171810222158) (lf 1335431) (lf 1335431)) (node (lf 1126004373065261226) (lf 1153052362060709992) (lf 1126004373065261226) (lf 1126004373065261226)) (lf 16712016101) (lf 3252619)) (node (node (lf 3422724115) (lf 7822338321638029361206) (lf 3422724115) (lf 3422724115)) (lf 8412670172896167502018) (lf 132507191877809) (lf 116561319460910)) (node (node (lf 1417381) (lf 9298276015816687157320) (lf 1417381) (lf 1417381)) (lf 113813078204559) (lf 1135045111048913082) (lf 1080976073842098252)) (node (node (lf 1466419) (lf 13959987236) (lf 1466419) (lf 1466419)) (lf 1007643) (lf 3162419) (lf 7527172385566955733016))) (node (node (node (lf 13221666949) (lf 864793387331960878) (lf 13221666949) (lf 13221666949)) (lf 1548461) (lf 16846250155) (lf 3383707)) (node (node (lf 1745045) (lf 8855301948771138011194) (lf 1745045) (lf 1745045)) (lf 1646665) (lf 68727597867093) (lf 918841538581725238)) (node (node (lf 12416589961) (lf 9298239993616737894484) (lf 12416589961) (lf 12416589961)) (lf 1728659) (lf 210014909087806) (lf 1117024659922944112)) (node (node (lf 16443023509) (lf 17181261866) (lf 16443023509) (lf 16443023509)) (lf 106994141370981130044981282) (lf 3375433) (lf 9150539907251877609496))) (node (node (node (lf 900803497552822404) (lf 927851479636181038) (lf 900803497552822404) (lf 900803497552822404)) (lf 12819325111) (lf 9298240007368016167116) (lf 900827138058944536)) (node (node (lf 10330573028832560988180) (lf 7527172407557188288576) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 7969930299079227113608) (lf 2023543) (lf 1116994973108994106)) (node (node (lf 1053936882281627786) (lf 97865662087176) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 12618104419557378146326) (lf 3514795) (lf 1135001674298916888)) (node (node (lf 9076626847213796245654) (lf 17181376568) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 7852597349) (lf 3391829) (lf 900819992575541302))) (node (node (node (lf 13758734477) (lf 1135043453861691438) (lf 13758734477) (lf 13758734477)) (lf 1153027620096901296) (lf 131957436268750) (lf 109962706837576)) (node (node (lf 1228942) (lf 9150539929242110165056) (lf 1228942) (lf 1228942)) (lf 114912724082829) (lf 141303956300009) (lf 1135012670153392192)) (node (node (lf 61026184060943) (lf 140751448113160) (lf 61026184060943) (lf 61026184060943)) (lf 8120901657) (lf 3490073) (lf 8855256894083166552088)) (node (node (lf 16711622809) (lf 17181769832) (lf 16711622809) (lf 16711622809)) (lf 7449927719) (lf 3211625) (lf 927847087897952320)))) (node (node (node (node (lf 1597579) (lf 1117009267364134996) (lf 1597579) (lf 1597579)) (lf 173731159212093) (lf 9150666052579048063176) (lf 3449251)) (node (node (lf 1243006692703223812) (lf 7822347328837284118582) (lf 1243006692703223812) (lf 1243006692703223812)) (lf 8412670172895966150788) (lf 141303419314385) (lf 136352529055790)) (node (node (lf 1368103) (lf 8855392030659290234956) (lf 1368103) (lf 1368103)) (lf 1071970524325265550) (lf 14020088513050675216444) (lf 1135019269370642508)) (node (node (lf 12282388627) (lf 101166210285606) (lf 12282388627) (lf 12282388627)) (lf 16778936522) (lf 3424567) (lf 9150485864056349065240))) (node (node (node (lf 2617368583) (lf 954865381221548078) (lf 2617368583) (lf 2617368583)) (lf 1564735) (lf 62129722712141) (lf 3506559)) (node (node (lf 1253527) (lf 8855337977568157040698) (lf 1253527) (lf 1253527)) (lf 12101532535098123534404) (lf 13724936103172250566740) (lf 1080971125167358006)) (node (node (lf 1044936280432230564) (lf 14161330214) (lf 1044936280432230564) (lf 1044936280432230564)) (lf 102762089264516544363790356) (lf 17249050873) (lf 1135043456478969976)) (node (node (lf 1098979476094877844) (lf 129754184122416) (lf 1098979476094877844) (lf 1098979476094877844)) (lf 1876163) (lf 3539273) (lf 9298275989428408090648))) (node (node (node (lf 9597722763) (lf 1135017065582231598) (lf 9597722763) (lf 9597722763)) (lf 35738356260913) (lf 1957999) (lf 954852741401444376)) (node (node (lf 828746454143238280) (lf 9150485886046581620800) (lf 828746454143238280) (lf 828746454143238280)) (lf 8560262142083443753096) (lf 16712130803) (lf 900825483422752832)) (node (node (lf 130303739125901) (lf 13959757832) (lf 130303739125901) (lf 130303739125901)) (lf 1777815) (lf 3375377) (lf 900803493190025240)) (node (node (lf 66524279136281) (lf 129754989428796) (lf 66524279136281) (lf 66524279136281)) (lf 6778560549) (lf 3359063) (lf 1080963977670688822))) (node (node (node (lf 5301985295) (lf 7822257256844736544822) (lf 5301985295) (lf 5301985295)) (lf 614467) (lf 62129856946281) (lf 116559776604244)) (node (node (lf 303139) (lf 9298276011418640646208) (lf 303139) (lf 303139)) (lf 1062963875027697860) (lf 9187586568371679461560) (lf 954873083104755784)) (node (node (lf 61026049777679) (lf 13959790604) (lf 61026049777679) (lf 61026049777679)) (lf 14564368537) (lf 3227941) (lf 7527109335172172431384)) (node (node (lf 34638710399019) (lf 17181868148) (lf 34638710399019) (lf 34638710399019)) (lf 15638257831) (lf 3195245) (lf 1135012670757371968))))) (node (node (node (node (node (lf 155659) (lf 1135017068803883080) (lf 155659) (lf 155659)) (node (lf 94905178124558541550665770) (lf 1153051258790969392) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 66528037642343) (lf 3441009)) (node (node (lf 3288457225) (lf 7527136373262611120182) (lf 3288457225) (lf 3288457225)) (lf 46734412161093) (lf 1657386792662171696) (lf 138551552737404)) (node (node (lf 1368227) (lf 8855365006862502707272) (lf 1368227) (lf 1368227)) (lf 1504245711217672206) (lf 8389615675) (lf 1117002666804314179)) (node (node (lf 7583703087) (lf 13959806990) (lf 7583703087) (lf 7583703087)) (lf 14564270233) (lf 3211559) (lf 9297996766251510611992))) (node (node (node (lf 4630618117) (lf 900819985864507438) (lf 4630618117) (lf 4630618117)) (lf 139100906021037) (lf 16040960235) (lf 3375485)) (node (node (lf 10268876933) (lf 9150666024534118629430) (lf 10268876933) (lf 10268876933)) (lf 6912860231) (lf 7852679219) (lf 837769597188259894)) (node (node (lf 15503646887) (lf 9298276018015710412876) (lf 15503646887) (lf 15503646887)) (lf 16174948557) (lf 141304224719085) (lf 1135020366734786638)) (node (node (lf 12685041829) (lf 96768432144426) (lf 12685041829) (lf 12685041829)) (lf 17181638864) (lf 3408193) (lf 9150503878454858579992))) (node (node (node (lf 1122313) (lf 918839882200645678) (lf 1122313) (lf 1122313)) (lf 4362592311) (lf 139104127639725) (lf 89620398587928)) (node (node (lf 1237127) (lf 9298077849736501100602) (lf 1237127) (lf 1237127)) (lf 119311039013061) (lf 16712114405) (lf 878307492936286266)) (node (node (lf 10994520702000933650442) (lf 15839420524) (lf 10994520702000933650442) (lf 10994520702000933650442)) (lf 1098997070630109332) (lf 17248952513) (lf 864785696656195608)) (node (node (lf 93696104730989123407757334) (lf 13960101938) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 1892515) (lf 3490125) (lf 112161729380398))) (node (node (node (lf 1155085) (lf 1117005965339246638) (lf 1155085) (lf 1155085)) (lf 1441187619047669808) (lf 62129856700463) (lf 1116999920173121560)) (node (node (lf 3959644179) (lf 9150503900445091135552) (lf 3959644179) (lf 3959644179)) (lf 8634004080183119200394) (lf 1117028513516142774) (lf 927848738507571264)) (node (node (lf 6936768500368374268044) (lf 17180983304) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 1108004269683425430) (lf 3522833) (lf 1116976278525034520)) (node (node (lf 16711622839) (lf 130855037943876) (lf 16711622839) (lf 16711622839)) (lf 15906676933) (lf 3391835) (lf 927843789363068986)))) (node (node (node (node (lf 1597573) (lf 1117004869317623884) (lf 1597573) (lf 1597573)) (node (lf 138001528610987) (lf 140751448604740) (lf 138001528610987) (lf 138001528610987)) (lf 13282196226605860044900) (lf 3539313)) (node (node (lf 149536802717708) (lf 8855337975369133785142) (lf 149536802717708) (lf 149536802717708)) (lf 46734412128261) (lf 141303419363561) (lf 109964249595950)) (node (node (lf 160535408844834) (lf 9150539933640156676168) (lf 160535408844834) (lf 160535408844834)) (lf 114912858300559) (lf 16980598971) (lf 927853686511222860)) (node (node (lf 132504104607917) (lf 13959856148) (lf 132504104607917) (lf 132504104607917)) (lf 680011) (lf 3244331) (lf 8855301930079440338968))) (node (node (node (lf 13221568645) (lf 1080963973643681838) (lf 13221568645) (lf 13221568645)) (lf 16980123837) (lf 16846282987) (lf 3506557)) (node (node (lf 14295441557) (lf 7527136375461634375738) (lf 14295441557) (lf 14295441557)) (lf 15503794375) (lf 2007157) (lf 900819991971561526)) (node (node (lf 15637815463) (lf 9298239990318203011150) (lf 15637815463) (lf 15637815463)) (lf 1745107) (lf 1153060609204256956) (lf 1117009266760155220)) (node (node (lf 16443220153) (lf 104465013653546) (lf 16443220153) (lf 16443220153)) (lf 843877) (lf 3547567) (lf 9150512885654113337368))) (node (node (node (lf 110511187370119) (lf 1116998268757737518) (lf 110511187370119) (lf 110511187370119)) (lf 4228309039) (lf 132507057627309) (lf 878304192119652376)) (node (node (lf 31337759301653) (lf 9298113878533520130106) (lf 31337759301653) (lf 31337759301653)) (lf 128106595131529) (lf 16980549845) (lf 927848738104918074)) (node (node (lf 102815948431499) (lf 90169080578056) (lf 102815948431499) (lf 102815948431499)) (lf 974919) (lf 3293443) (lf 954857689203769368)) (node (node (lf 105015642841255) (lf 127555697705016) (lf 105015642841255) (lf 105015642841255)) (lf 1990819) (lf 3490127) (lf 136350985551918))) (node (node (node (lf 11610988683) (lf 1135023662652096558) (lf 11610988683) (lf 11610988683)) (lf 141300197744817) (lf 1080995317913796814) (lf 11544059950)) (node (node (lf 1540244) (lf 9150512907644345892928) (lf 1540244) (lf 1540244)) (lf 12249124496039062568972) (lf 13872496543862660726840) (lf 1080971125838446656)) (node (node (lf 61026184060971) (lf 8560172030501967134728) (lf 61026184060971) (lf 61026184060971)) (lf 5973385241) (lf 3408153) (lf 7527091320773662916632)) (node (node (lf 12953526425) (lf 15973613678) (lf 12953526425) (lf 12953526425)) (lf 7449944167) (lf 3228003) (lf 1135009372222488634)))) (node (node (node (node (lf 1597575) (lf 1117005968829251662) (lf 1597575) (lf 1597575)) (node (lf 1126003273486450858) (lf 1153052362329145452) (lf 1126003273486450858) (lf 1126003273486450858)) (lf 16712081641) (lf 3375481)) (node (node (lf 10134659219) (lf 8855355989767643299894) (lf 10134659219) (lf 10134659219)) (lf 7822338331541218279556) (lf 141303419347177) (lf 131952334995502)) (node (node (lf 1351813) (lf 7822347340931912024140) (lf 1351813) (lf 1351813)) (lf 131405532717199) (lf 2072701) (lf 1117004868713644108)) (node (node (lf 11289668611578869858322) (lf 129753378816036) (lf 11289668611578869858322) (lf 11289668611578869858322)) (lf 12765696388744587329562) (lf 3195187) (lf 7600959361861928157208))) (node (node (node (lf 13221798021) (lf 900822184887795758) (lf 13221798021) (lf 13221798021)) (lf 16980091053) (lf 15772246187) (lf 3408255)) (node (node (lf 14295408773) (lf 9150449853951027707962) (lf 14295408773) (lf 14295408773)) (lf 57729259987013) (lf 66528306045013) (lf 927848737836482614)) (node (node (lf 15637815433) (lf 9298276022413756923988) (lf 15637815433) (lf 15637815433)) (lf 1744981) (lf 210014640652350) (lf 1117024662070427760)) (node (node (lf 846777896962130068) (lf 103365904662576) (lf 846777896962130068) (lf 846777896962130068)) (lf 1892581) (lf 3408201) (lf 9298113859841822457880))) (node (node (node (lf 2885787659) (lf 954873077803057198) (lf 2885787659) (lf 2885787659)) (lf 105565935583414) (lf 8855504637150434525356) (lf 918823944382414872)) (node (node (lf 84628054252196339615170568) (lf 7600959383852160712768) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 8560226109437932765320) (lf 991351) (lf 1135009371618508858)) (node (node (lf 1053944578863022218) (lf 101164197019656) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 1777875) (lf 3547567) (lf 819738698689396760)) (node (node (lf 1515577) (lf 104466221613116) (lf 1515577) (lf 1515577)) (lf 7047258149) (lf 3473749) (lf 918834391085056054))) (node (node (node (lf 918828891447050372) (lf 7084387493895012302902) (lf 918828891447050372) (lf 918828891447050372)) (lf 1597507) (lf 131957436235982) (lf 109964250415176)) (node (node (lf 1556630) (lf 9298113881832055013440) (lf 1556630) (lf 1556630)) (lf 114912724033677) (lf 141303956299961) (lf 1135014321366990912)) (node (node (lf 25841409253391) (lf 1153049057083326472) (lf 25841409253391) (lf 25841409253391)) (lf 1777877) (lf 3522841) (lf 9150404799263056248856)) (node (node (lf 16711622809) (lf 130857722298476) (lf 16711622809) (lf 16711622809)) (lf 6912794663) (lf 3309929) (lf 954868685662224448)))) (node (node (node (node (lf 1597587) (lf 1117024660526923888) (lf 1597587) (lf 1597587)) (lf 12953559227) (lf 7449976939) (lf 3473785)) (node (node (lf 1243039678253408260) (lf 8855364996966898057270) (lf 1243039678253408260) (lf 1243039678253408260)) (lf 1630279) (lf 141303419314353) (lf 138546786975779)) (node (node (lf 10847144912193109418018) (lf 9150539935839179931724) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 14027448525) (lf 14020088513050138345532) (lf 954876383787122766)) (node (node (lf 16308953267) (lf 13960003622) (lf 16308953267) (lf 16308953267)) (lf 6241820749) (lf 3391803) (lf 9298059816646293913624))) (node (node (node (lf 4765048839) (lf 1080966172666970158) (lf 4765048839) (lf 4765048839)) (lf 35738356244535) (lf 62129722662989) (lf 107215269134371)) (node (node (lf 10268893319) (lf 9150485882748046737466) (lf 10268893319) (lf 10268893319)) (lf 12101460469257547055112) (lf 16712114419) (lf 1116992774085738550)) (node (node (lf 1044931881714614408) (lf 14161362986) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 102762974726248130400632852) (lf 17249050865) (lf 1135043458626453624)) (node (node (lf 1098981675118133396) (lf 130853695766576) (lf 1098981675118133396) (lf 1098981675118133396)) (lf 1876131) (lf 3293515) (lf 100067101294638))) (node (node (node (lf 11476770955) (lf 954875276826345518) (lf 11476770955) (lf 11476770955)) (lf 35738222010417) (lf 7584211051) (lf 954870333587488792)) (node (node (lf 972861642219094152) (lf 9298059838636526469184) (lf 972861642219094152) (lf 972861642219094152)) (lf 5302231115) (lf 16712130791) (lf 900827140743299136)) (node (node (lf 97318390243469) (lf 127552476479496) (lf 97318390243469) (lf 97318390243469)) (lf 1728711) (lf 3408145) (lf 918817891967942680)) (node (node (lf 66524816023577) (lf 17181409340) (lf 66524816023577) (lf 66524816023577)) (lf 15906709733) (lf 3424599) (lf 1116992774689718326))) (node (node (node (lf 13892706443) (lf 8855274924974350483510) (lf 13892706443) (lf 13892706443)) (lf 1614019) (lf 62129856946225) (lf 116561320181844)) (node (node (lf 319523) (lf 7822338331533634011208) (lf 319523) (lf 319523)) (lf 936861435992506508) (lf 9445854497302006923448) (lf 954873085252239432)) (node (node (lf 91277957943850287122137102) (lf 17181016076) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 1777865) (lf 3260709) (lf 7600896311467144855576)) (node (node (lf 33539064487979) (lf 8781478938181588418608) (lf 33539064487979) (lf 33539064487979)) (lf 16577781927) (lf 3309933) (lf 918844286689706056))))))
set_option maxRecDepth 524288 in
private def p17822 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x52e080814a829b04040a6429184f20a42149c2790525043e07e810e867f0cb419f433b865a0cea2a5c5eb0a9515962f585648013185400445698c2a15a22efc6250bbd15ee312857a8bc718942fe44258c1610922e2c60b0b89158e30585628b6718742d945e18c3a186a2dfc62b0b7d170e31585c2872f18d41cb45a38b4617e22d8c5a30b610b8e2f482e2855717a4155456b8c0215aa212c5fb08490ed62f883b48bbf17b41da43978bca0e5a2dfc5e7072d0d562f183548b67177c1aa454b8bc20d52171c5bf05c50aae2d982aa8013152c004412381fe048a256c4d914350ec608383b0852b09fc14a429b84fe0a6a199c3330959026619a80988257041c0954345865e0d12173c28305cd0a5e13f8296853309fc14c42b385020aca0abc10902ad054e08481528347042c0d14af786fe2bda07dc25501f513261bf832907510d1e1bd832f016a13241a34afd954213b257dc23d0a652bc610c822115e2147257cc4af016a0d1a55bc32f016a2ada57bc32507512bd623187f515e70c841d44af18a0e1f8a2e3c5eb0b8d2bbe2d7862e948f0a8451082bf148e170a314c6290a392af618f82fc83cb079455e4aed81360342575c58d04cd2ba604d8a7a8a17143428583d08b7318742dc4ab38a122aca573c53f07552b962778ae38c2e18ce31a86330a65166630a859894ef13842628a7695c3142412584db0a652b7e26c84ee899f0df42674add8b9216d256cc50915b10cf6196833c95b70e0c1d54ad98a6609343e14ad78c06122256ac5c90ab92b4e245861b0c3a181a561c37b1585153e00485e90a9d133e2678a788bb30cb404d833e8b5f17ac2ec45678b5e159a567c0d10ae215822e4c6350b91088e2878223098a14a20aac4d7159d036e084815481a3036c1a680d095a314fc54f4acf88ca122429b8acd94c6180a565c0d5159315c42d44ac3865e2b0a563c2a10581182630586089587130c1a34abf8b4a099a53cc32f14f1164e30585928c532afc31445a7949e169a555c375158529f655584ec816f02dc53e40fb819203ea172c2e507392b1621c852c83c3078413945d587421752561c0d5158315dc2764abf8c5618622eac50509ae0cb41b684b50ba92af605580c115770df40704ab9865a12d419f4ab7899e0d1a55ac21b04c52a1e1c180c103ca2a1a559c4d70486295a558c58d04c92abe26b85090a652ab626b84ec8bab0cfc2ea85d90c5617ac30c86370c5e13ac298847d0a352aae51186189553135c522459f8c56167a553c32d050e0cea552c02b00ed166e31a859a954718642764a67817a0e0c07b80f5075609ac13680f114ce03ba550ca630c2d177631a85dd06a9084e1148212953f0ca41bf83a694ff091c2828a7f153916b62d785ac953b16942b6826301aa086452e4a9b81522a6611c80ee952f18ec2e6c60b0b992a5602680d895270b9418c4a918a820eaa547c371081a13ba546c04d12b92a2e026895295130e041d54a8781520382542c327074d2a0e02680d29503094407b4a7f8c6a18cc52f459d8c3a16722b8c61d0ae129f6052802094ab091c52a8a5e8b1b16343194a7b865e0d1a1a1c32f068529e6055834694ef079c27d4a7583b2099a539c04d057d29c625f84c707a129be0c2826694db066c1084a6b87120382534c4650a69299e071805d0082029a532c25314a5188e1b7832d0c45290e52185d4949b0e045264a638c6a18ca530c4e10192074e0cd81e703a5297e26d82470a65297604d80ee94b702a40774a5984aa294a52bc53314ab18cc31a85a504c5029e05380a10041294e06480f694a30ab416d4a4f8c5618a2526c5450755292e1618a498baa291e31585b6948b14142c285330c52290e31586368c470cfc06a85a18baa18ac2b74595870214f41d5458d8c6a16922c2c5050a3915f605e80f6822300a4088440183be0dd406c43ff88020ffc1b34433886611c22bbc6210aeb17ac2ba41138aee15e2001c0fd032e000c08943fd806200821d8c3fd0b410ebe2ca857c82ef109c0b5403d807a05dc07e83b102420ebc1d9810f147e29021d8c0fd0b0a161c31186250af2163408783b1148301640bb8148947f162c2bc4a3d946e15e220fc47d083d184e07e83db021d107e20f8442821b03f4086455181fa0f5c0894431806a10c2280c5510c2513e627c835b0a011686021812a8b2b18542d0440f87de1204207429d84fe0bec14e45778c4616522abc5570aed28ee13f829c8c2318043084a39876a161c31285ec946f188c2c24a3588f611c2519c455085210ac1ce43ed8b0e18942c64155885a055201bc27f006e0fb414c458b8c46162a2cbc5870c4a165a2adc5e90ab528c602b806c8bdf18542be454d8a9a17bc1da445b86ee0ea222cc4590772116a517c101007a05dc0904a2d80760fcc09045bb89ae13bc2aac2670c3618742d445538c3e18842a985550b7615d4160835101ad28ae30585ba945306240c18764944f061c3fc4a25865e0ddc1b345138702150c1d5431b863e0b9418d42dd842e144c28883d085af0b741ac82d6886309fc1a083e9053910be218842f07390e1e1c380e2944718ac2ea4a2185be0bb250fc105020e05022e7c5550b9d11de1a9853288eb143c29640e588ee0f0423a40dd81ca0d7406e4a1d888e11441e84a1b86ea0774276406180c20e7250cc0fd0221) (ReplayFast.packedGroup 6 0x352175c50508820ddc16f8b350c6e170c52782eb0c36146a31ec2df08c60bc431e8530934713b4550853087ff0ffc095442b88560b9a0b8c17113452dfe018803306892c2e23682a105be2c2c29c4b5f80ba020a2d1c4110b46160a134c23d04d22d7a5bec25101f12dee06180f696f308cc0774b7785be0c22295c44d0a552c0e0638b0296eb013406845f985be0a842fc4b7386da0dc43cc4b7188da26325b7c4410a0e147a58bc375009a2c5a5b6c28713d12dae10f80ee8c470e8431145598bde15625b4c40d02a92d9e226816896cb00d451d4b6389b61dda584c39f067d0ebe1cf82f116120cfa10ec3af04392d8605d80d496bf275c13689de96bb135c5ac4b5b850e0cf2577caef0b092bf62828afd0a65057619183ac81b7057406d4b5986da12d41d08a7c96af0c9c1d64b5586fe0eaa5a9caa115c12d4602981e901820e1a5a3cb4705a5128e29c844b88ba128a17ec44b05f92d3e25a84ec969b003402a4b4b88ca14da5a4c18708ca12225a3c02f14752d16141839c96770fac2694b33809a10342bb4b27849a29a22d8ca190b62160a590c41709f12c3603f80f48f870e7c5108b09067518f62e3863c80e71f0c0394af58082020a039c07307062bd257cc4db0b6618e257ac0bd15e307c40704ad983e20372562c39305e10e5e16f8396956f00cc14b4389854217f20fbc389082e07dc27f4a4b8a1e2c323fcc30b010e12223fbc4db15fd1fd603c830a8fe710541e847f1817a038a3a3c0a90e8d1f0e05480728e8f07d406e461b850a12bc1a140738e8e01cc3fc87c315a214fc3f883ab075a01341bb832706461fdc3f987f5073e0a1c15082df15ea0afc25785b70b8608e430d4a4180ee1fee02e80f48ff31d1c1ba85950ff51f0e3e18377156e01ca3e9c5cd0c7614da3e1c7f70ff22b143f88747009a01cc2ca87fb081a29043f187f30fa60d7407b823d0f8617940aa47e3850e0e7c525833c8fa71d1c03985950ff62b143f8840d009a15dc3e984d707520c7c3fa8a5905421f8c1608b3315b12b1603985950ff62bdc1bf83a906422b143fa4a7d94fa0cfa562ca410fe60b7c26b839f00e61d1c11c8a9901e200c4033807700ba289c57887d303ba188c06a84af0ada15bc53185c316762b141784af180e608e4078805d0339290603987fd81362a622f5caef0a35152e05d84db0a9618f429844d1964e18ea039c7fd0e8e01cc1a4834b06de0dcc3fb87f115ee116c26487f306421fe43fa82df08c61414261c305152e14c2039c74700e61fdc1978af1148213241bb845b0a260eac19384a10ff6127457c84c30fa602d40f18a7b068a134414c80370bd60512520ca4115e12bee04080f495e301cc3fb834706ee0ce62a483aa80e71ff40398a4115e2144c19c87fa95eb0c9c19187f30fea0a1c150861d06750ce61d0874709861f4c52c80c90fc603dc283823d09ae0ce4299809b0c6e288c19f4af1895e12d43fd841703e6150c27c4a418e8e013426487f08c2b08f407b407380e615243e181930bca27022edc615067d01ce3fe8505168e0e843a381f300e60ce404d833f0ba6176c531855701a602e41a98afb01ed0ce607780ed15e2088403386270c5e1f8c531856515c2022c3e98079033b032407a4073968e2bd43f887fd070214141d483a10e8e12bc039819d01720d441a980bb01ee1f4c11e84e10a6613f431c84050b720b020cec381065a034c2b6856f0ae6288c515833d050e1fcc18f87f5054217740ce82c080e7026c19c80ed14820bdc039895b00aa031c02080f495eb1ff41c083a90ff22bdc1908af50fe611642208b4494832c845204b478ffa1d1c02687f115ee11645a341af836606bc0774b4786fe0ea419087f50ff22bdc3f9844108c62d1607289f69687026c1a24b41805e015259fc04705b12cf60208054966b141426b8b349677140c59a45d9895e176259cc5050a612cde1a984ec966b118c2984b3394c616d22d0c5a101a12cc6271819f06652cbe1c98530965b018403b4b2b86ee2ada594c377074d178e2f185f4964f17341844b258a0a2b0e26b85308aef2c5c2bb8ade818b00b402a4099818a0262261cb170aee12b21bdc37b1586130c04d834301a60a14591c351057d2c8601580770022015258fc4d70a652ba62578ae8862f10bc18b82e695bf077456f4b1d86f22ada58dc2390a592c66282851a962f02ec0ee80d8962b0a841834b13805e0a5a2f4c0cb0bd12c461c08543074d2c3e51d83e707d214b2586c2290a592c2e54b8304961317142eb4b0786162a5c29a45cf8b9e1832582c0b509a52c0e06180209603135c57fc5050a652a8e220848694930d7407a4a418fe61ff43fc845908822582513c0b901e9067626a840509f902660ce809894370fa414c463586de12d41d0833f0c46288c1a98aa28c570e041d442b989b20dbc19684b5074212b430b86190bba288c15c833a8c4b0b7c183461d94920afa30dc2eb087214ba1dac54f076918562d080d28c031804275460b881a0b0a300c34f0579084e28782128bfb0b7c18245fb88ca093c29b45f988c60c122f8c119022e28ea2f6c4e109f917ae016802f068917a606280208aa70dcc2a9411187ba044220fc3d3083d179e07f8a408bcb060c5134199820606620cbc103032d048607f8120823f03fc08f4149820205220a3c101028d)) (q (ReplayFast.packedGroup 6 0xafc14283451762026c2578ac101a10afe150804d148e0afc03385bd0aae2bb4076461d8fa20dd425a8c3100e6151c54f815d0f8a1f24143833b009a0a8430e4c318fa212d41b68a450f82296461887be9877096428b87c70f9a11640c98441031226f261cc7cd04b20ea461bc193063e30d60c48c338f92039459dc463137d06ee59d81ba986306645508b728cdf19cc3378a66985f1f1c17587c8985b118c45a4b5b86d62d6a574c1dd15d10ae605d82b88bb70dbc2ed4301889e0c0227fc41709fd30ae141827f060130a6282851e860b14dc1a78304961f00cc587460b850e182a613c45302d52d161988b4496772cec0db4c2588320b4a556c1d715590266051809883e312d4275405183e201423e9c4630fa617f2611c09b06790ed6143846513cd097e12f89d48287011c0a14207806a081a12fc9c104be277a145c28b07692b9626b8ae4984320dc0c288bc983f042c0848210983b08ec5ef4b4f85420afa1f2c3e707ca0d0a2e7c4670b9d18065808a43157105ee1b68b4e829b12d430040dd82f60532056c1830fa1014602880ad01b9306e19383a8983311043ee4c17829e085a173c22101dd018603082e6982b026c5ac4ab987422ae2609c225181d169e10d85070b4e1472608c31f0751303e03a80f08b9f12242e7830a966f0d3459b42bd881a0dc42f082bd069e2a3a19dc287067530362b1808e8c030e7c143840d0c01302e11280ee86770db41cf833a85db174c2eb8a630b8a0bb4299460186e21802260c4cd09820f42604c53f06462ca21d3c37f06420e9a300c33b0bae288c51586190c0115562aa84ec886f10dc1734be783062f9a603c4b5163130162068ade96ff0d3c2fe42d586fe0ab419082d4968f15c411e84a68a5714fc2954ac5830e2b12528c28505dd0e2e1bb8b7f0715186e0c989bc89e30c84156837f168e294215ec5e10b7213c430d82bc975706244894597812a129e2d48266880310140a0419989b2076c276409583be17842b8859d15be12b41a08401038a071c25380950332165c07f44cb8996114429643b1878a0f342738a78828b0f341e48283175504ee09d83b102890c761e2828107920a0c18e4a7d877e0f1c0838105083a04f21c9c36d14f90bb61c982ec980707b40c5827498030a5c14a8037005e0f840a24bff809a259a5fec2330a8209d2105c1010206082a5fcca4316110eee1dc83bb0a2929ee2068bf887170ddc53d8a1b17750bce05a80ea85df0bbc1c582f297f7298c58f4bf9830e05525fbcaa1151d2ae61b68ab8861f0c3c1ce429380520f742d8829282af10b40ab418f8a8e063c13a416582ca116258ccbe90c4e2c625fac16308b102262b1808897e72a8458045f7855617da5f8c04d1125111622283d097df08b4077409781ee03e402e809697db1aec35e802097d70f9c5b24a0f850e283a5f4ca6316012f8655b8be1052d2f9e1248aeb16012b162338ac50b9e121a5f2c18509ae1194124850095a7119c56285cf15452b162338b768b4f169c1324a5186fe0c8452844ef95a613ba302c6030c0a298c2e18533071b0e34562443f887e10f42ef4bb384862bac5db49cb86ee2eca4e4c9cb139207f44d544c385be0a842614be380e208d45f0c0b101d52f7e03780f097bb078c5edc115027529e6140833106cd0df65c5837d143629e25ecc10b020e0752292c52501dd2f5e196839f0b7d2f5620687e297a7135c5e8c463179f14dc5e6ca9716ed0a6e1b6829a9797088452d4af181522bc2522c243043629121fec2391532028c1fe80f0979308845e3c0b501dd130e26b850908c6130a522c4d7073e12d45224af386fe2bca5e2c377016a29ea5e1c463090d2f062538a3902412efe53185dd07222c7a5adc39f16b5025e063809700412dbe1d18b6e8aef0dd42bb47e386d61f8a2f5c1ed0bd517ee26d85fa977b0f5c0874adf86ea2b7a171c27d05c50aae13d82aa840f0fa41034b738a0a297a088c37516e503f607e811097770ddc1a24bb987062a425dbc50904862c7a182c463060a14d218bc063062d2ed613f8bb3816a0d1258ac2df16292af613f828315792ec61bb8342975f08ac13a4bad84fe2e2a5d5c51507390a6e25a829a863b11c418e4ba988c611b434c415382a605a25d3c28306622e96287839c85fb09fc14182fc97170df45c54ba3889a08dc29745eb822a062c0a243958dc60a1c375434183be2e0214dc3a10bd60cfa103c34105350816103839504091fce20987f296a70dd45a98ade853b00cc1f3829c9743124c0724a2d8d421a941e8458388da205a06dc10b0212085a02fc05f01b503fe07f8a2c8a03099c2c68536832f14042c14113832e044c50c4b9f88c621a25cec12903a900ee01d8b98824700ec091411f8af228dc08f4b9b884605222d1c3d709020fbc2d1810e97330fd40904b97892203925cac02314312e4e0128a18972311b429a4b8f845203c25c6c38301c1109e2138454964f142459345f988c617e426d87d282a7054c0ab805f02d9105620a84fc859f00bc1f082cf0531268e26b89a2971702ac1a24119823213340dc4b8986ee0eaa5b1c4d716c52e1e28f821901e12e16040807f0041289e03c8a268bef17dc2084b83820e041409f4ae98bc215c45744b8186ea0352599c37516652ba61ba8ae909590bae1d182ea860b0e4c1824ae995d2) (ReplayFast.packedGroup 6 0x16a42dc85710f8f0d3454a47c586fe132419c47758542185a35ec1df176503160628055005603b235dc04d011519be58183668cdb0a84185461788da2c1a186c5090a6907d623682a105be0c3205fc0f5014f005c00e808280ff02f407a80bf00fe029c0fa45e7935a0e0c57380bd01ea0cac05f807f014e179a30ac36d0bdf12d426b8afc841b0cc45a2820d02890226044863a8bd7135c2db45e7817a03d403f838301de037c076823b1549173e0ef8b3706810bfe56480d0844b0c7c17f41e5856a0a1c4be8ab713c5025e11288a91536025c3ba4093809a024a04bc82f044a22a411c829b11121aec35e8595114e135c0ef80f101de0794018809704ae14042f3889f009a2bcc44742258b9e21fc28b829b11121aec35e87dd044a304c6058bdf01e2019c0188097160608f407a81e5105e01e42f5826703ae04540518bed01020104021889f028211b42f780e50a9227ea2f7c3810752106c19545eb981a16aa2f3c2e7013629dc5a380d0894f15c425345cf85362224121821b03f21f7411a825713ad16c62a48ada85370a6c44b8b2f0fb90a6e35e86bb0b3221fc2848a4d114e135c417829b15e6227c16f84d08b33087c1288b6085372fbc44785990eea2934453809b0b620d740638a91018a22a4282829b08be228a14dc04d0fc60a6c20285eb183116c604d8a4d114e135c35d86bd150203d407b887f047a14244178b0b113e01fc04080b711462d6c5fd85d28b331aec35e8a66899f093423685090a710fde18980e4800b0fd4211817900090ece51b858b145e0ecc2f3438789ae14da15fc3a1096a2aa2029c053070d02fe05f8afa857b13140f98b2085232f9402841f784361fb200dc0150036020a0f4c07d0b9d07960c1866c80c7018c041406180c20e72089c3db1729038e250819281c311942368814819f0954530405180a21d0407087cd019e0eac1c087cf0c2e01cc0c981891381033e07087cd019e038c3e783810a8a0ea461b807281c703843e6811309d201443a086170a91038606780510e82306c5ab8b7f0a260d741bb853f00e61f3c3e587d103be135c0bd861517e5033e07080cf0a261f3a067c0e100a2033c3a040e18f8e01443a087cd01c21f3c07187d102262e245aa87cb0f8a103402687fd0fc5044e02887410a820fda071c0510e8203843e78c3b0c2e01ca070c7cd0f8e16543e884590882044c039854513f1014602887cf01c61efc2ca87d10706038457b8c1b0f8a1f341d483ab063e15143e4807308c60a845b9863b0b9a1fd461f40e180a21f3c070854315b5038602887cf022619bc039405180a203843df87cd0cde01cc12381db03ca133c3e241e583120af43e5836d029710342dd405187062b9c60d87c707520eac194854700e630c43e5805106f9038607187cf0cde038403940e38706038c33780731872044e2ca8c3b0fa1038e270854303ed03865a887c504b203041c181e901c2026c071804702261f340c98189057a1f2c5ea82bf0f8d044e1c18ae718361f1c61881e50f95001e01485b10521000e001858f029600040038112800717bc2cc80028247008c0918a3d143130fe05e80f489a311b403e84d10a6130f62318671166930d623185051546180c537c5c914c629ba619c441103530be0ee8a8e96ff151c5ab4b6181de29de0788a6b8162025a534c50514d1088e29e8222935f06145b441d389c2074a4d6c3830751260605e80a903eb07d453544fb84aa15f227cc3810a7a29da1fdc52909f213ec1fd850a809f02fc027838687bf02ec0ee80d48403076452a41fb898e0f7c27c417d82ea275c0fd8201135905d60fd81ff135d05c60ba89bf02e226320bac98102ea05f44cd4981930605cc4c04005824200140a4434583b20d125a5c1d916c12a561b98a94965f08c46074aed8a8e057255ac04116bd28e61748337050e2f844ad4a178a7e05722d0c5a116b51f0617b80ea8033004c00c8082890312042418a168613118c1844671952e0c2a006c04100aa0034041466d831220ba1a6c34d06a20b0230bcaed0f9a151c55a45dd845a296a22fc0b517dd0fde1fb82bd0f950fde03981df09ae19c433684cf0f8a2a3c22f86170f7e298c5b983f70fa1133e039847b15e6133a22fc1df09ae2a3c30b8a6314b22edc3e043f78176091c19681df06ea135c54c8a9d0136166c53185dd1556187429b803f07ee12dc2588b9908be28e2576c2bd0f960db456085d50fa215041d58b5506ba1f142068a810f82142453280f70f7e08f40ee8ae49583026c5f742bd88f613a45c482bd0fa215243378ac10e810af622d8b8908f6150403982bd0f8a0c84267c19318690af65c4854100e60af42678740857b0ddc0ef82bd0c722edc3e08a5916661efa560cb8908f613a428b854915da2b043e24aed88b62bdc1908c2e95832ccc53287be956b2d5c06743098b92298c18444ed86ea077c27641e184a60782520ca4101e129be5bf85308c3b136c0e345b784922d2a2dac24514dd0c261858309069e2cba186c537152e0c32280c46d0492060c2804345847e2ad215fc38318360ea418f8c330f99033e26b83750f8e0d145738ad10a7e0ddc3e2815d0f960a1c02687c9065a0e7c5a782a10b6a16dc2ee8a2316b6033c15f434589ae0dd43e883a30c3a1f2c22d8b8906ee0ca419185470f8a1f24039804d03be))) (q (q (ReplayFast.packedGroup 6 0x9b42a085451086210457f86390bc20bac41b840d06e22b7c2758759096a02f4057883c85d72bdc41c844107462c6425a883d08b60bac190883a880709441298825071220fc1d5838307020dfc3ac8841166620da1c4c1ed07110fce430885f0c02218a1c4c54716ae0eac1ae818f045a1ff20c7c231031d03b655b882f01d90d66150828705be2d3c56e8306815f02bc55d42a7949a21c213ac45f10ad07d64158c0510a907a603c80f48273061440a41358c7617341c4413395220d74540407b881a2b92006c07f001a01ec54d80850a8201cc29f85950266091c15380d8826702143a9875106aa014203dc07f001a165403d807315220d740998b57026904ce548835d026604d611987fc8267136c1d6831f15220da41ae835b06b20d5c042823316f203d407b80f1047a00c417c8b5f00a2039400d80c10a5e005c02185030a1a12bc0d784c117fa100c0c0840515c613ac40f8817054207a203dcadb0b2a02140288245030603643a981f500f5036605d80d880f701440c1825900f504c60ec81db0ea5047e12380bb152a2efc2b6400d801a01fc13a80730b2a1f7c042811f0a7e1f741aa87be823f1f7c0428adb0e86077c02689d512ce04d40998131027227044cc89a513ea060c5de83f3023d09d6006807f0a822ee43a180850b2a1f7c117804d03da259c13a8137032227d42068096894f099c5648a9481b301341b981d9094e036221ec189048e025455f439183ba02ec26c8247015a2ecc2cb4303809a1034547861f0c4228ac2ba87c685eb077c0c48bb281830e7417a8b2c801b01fc006830300a210f45dc80c1135a165403980850d061a0412482b509f603d42f387ed00f20c7c2848390887b16543a943038606014421e853f150e1d441aa8084887b2b6c028824904b2060c0fa87510326119450480e506aa0e9c3a441f595b6135c5688749142e2d5c3a6874b00fa07d2006c07f001a0c0e532807283c308bc0f042b789c207ac181400d856e032452c80f50b2a014412c800d0fd6207c0ef85e51765003604282b5019a14fc50b800d17fd0ade15b819c870f135c0ef8bf7070d0e463ba881686ab09244d742b780a2119423d82b700e6061403c81930fe90ade2a083ad07ee27ea056c1df17c901fe03f835500e501fe15b87e100fe29643f7407f80fe208c1f8875503be02b45d94355856e29943f042b7887a01cc1f8875500fe208c0ee837509b202ec0428a95166601342b68557104215dc531839106aa0a8440c8323056d0e461c88a5e856f116c15a829f056e25744f18b13005e2cf418d443d87e21d5403f882303ba021459988210a8e07b44ea43f1870602f45784305850e29ca181c3810a8613fa03fca4d00e6144c410818907020ea404282b50756096434386850fa2038c23287f5137e01e45cb80f500fe031c3aa80c51515025653185c908c60c12042c077010a02542648adb15360a464c08548812b2b6c57b80bd0afa09ac3fe404f809e2d7a042c6750cee01dc0428a6700e50216042880500ee135c4d68383012a200c60d8ae706461ffc40387e71001025612c8077010a11ec54d85b0810b260403b407b8326270203bc08500e601dc3a4807b052220141818094869302ec53f4303810a01cc153c18300a10a4603b807b0a26200a04ac1df06ea135c5d987e514b21f5405d824704ce16ec2aa85a50b520f542cd8a63177e02540e3838707e200fc23685f680f70214039807703121d2403d87ff08f60a44402838107560ea418f8303100101ee03b807b100e110423d82e908b2021403981998312186a070c21b14a901ee03b8749010a01cc2ca8291100901de04280e100ee2bdc3a5807315e61d340c4807b186a1d5203dc1890c82190c3a585950ea6135c23186790c7218ec2f0859d0b9a18245bb85fd09122f0c03c807d00f60d441a482a7081610f407a80f9019208f43a181db033218745e081c480ef03841bf808516aa2bcc1d480770b2a01cc4088291102d2046039818910210c0e0288b9703260c0c4df46798b6e014203bc47b15ee11641bf8af316aa01cc0c480770cf201cc0c483a91032204623d8b9703262cea404c24900a101de404881100e6062423d85490a0a118c444821901e203bc1a380310136202c03b836f0742017444b85350c6e18ec5118609067e14642434897847a03e2444c815047a091c07b80c90fad205655885348cf3110430d429183be0a42070c08509922bcc40a807300a2064c070807d03061fd2042c8970cf20dfc5488af7149a29940428af3101e1f5c3a58811101a20241ba81dd0a0a118c4d184af096a2f1440546798a8e2a7a042c37f152229342648af3010a1a1434388231032135c2cc82df0fde142433c4085949a021440a881f09ae1f9e28282df0cf3134402840858746299452684410cf21a0434187df102e141461a859909b61fb431e824b010a2f4233cca65113e19e433d874d11121f642cc83750fce092c2f7845f1025227e26b850508820e8c59a863d0c6e019c5278b86912f1d2452688050cea19dc53285990faa1f9457081dd017618e42b88ac117010c0e18180e0911f0dcc54148898fb207743a6487f850e291a417c035052d1ff60788a41006203ba2d0c04d0b4103fe1f784110be628dc0bc80fe8feb260c4df83f713751f3615a80548f9301340ef840d04ce) (ReplayFast.packedGroup 6 0x1c2415080df08c618e431d85710b9a0c2c03c80f500b6027405c86c10cce076454a40af80ee007c02d809d04862edc23186390c7616e42e68609015e080c32a40af88c6077c1c3843d0d6101de0ca87010e6e135c1b8801f0542016c04b81db023e0274331404b807e01dc0fc83c9079a012c29f8120809707e4198804b015e0512025c195003e012c56d82a10cb2199c16f8bb70c7617341d5830706ba07a2025c373032a007c02d83ab17120d7407a8079038a1c640258730838b0dcc1508209060e0e3c16f81c48413173431d8bb680ef00fc0ca870900b61ac40ed81f90662051429f8adb13aa01dc0d78ba2840b298c5db41f5896a1baa01fc1f50dde007c0ca86f308c6142456186390b7218ec2e6860904061b7c5a287c500b62bdc356803f0dc5080e1b8840d054213ea01fc24b09ae142431f827f04ee0b7c2618bd309a21b7c03c8b5501ea148405e8bb10ca200fc37541f5832a1bcc0fc801f066207c436f837100e605140fa844d04762b9c29f86e30a5e03c41bb84af00ce1bac1ca87c283eb09fc1418075060107c613f828106fe0ca461241ef94ca0a6a0bac9d702ea27120e2c1010d69037e12180de83770d1c396419583f20f241e68595024314545a2410181762be457040df8a12118c29a404b809a0d6200fc0df0e52007c2ca8724803f027432d801f0dce037c3948ba70d9e090c02d86b703b202ec02583751539016e00e80170192016a025c0df0e52007c3738a63174e1b3c2848243176e2b8429987250d6e135402540df813a196c00f86e702061c7c08086270c5a298c2f08b7301be1adc39284e100970e04025410182061c7c28283a1032a048428d84b50e4a007c373809d0cb6086c367836f0202033c1a486b68243007c373809d0cb6040c38f836f0202048439285ef047a091c52986b6832b040c38f83a10b0a30a425a872502430e0404e865b04fe003c00b81210e42150c54f8a850df60154387804d050e25ca090c439088219ec387811980ea30aa081c27f1395040604e865b003e1b9c0ef87250702076402986b681bf077c26b817a815f0c9c17e409d817a02fa00fc01f013a2e9c394409d8a2e007c526872504fe0f341de821f16d6026c58284d717621c7c5ac86010baa075c11e87210a8e09ca00fc09d0e5229343928a650d6e136400f83cd034602bc32d81dd08be1c7c60a809d149a0f34532801f034608b40f681ba815f08b413f83cd03de2e2c05481ba813b15041178017075601b61ae80f116be03d202dc08301e9014e270804b819229e2024c39b06cd009e224844480130e24129823d05d60024013804b00b60dfc548804909ae218c351869f10e620cc036886f03da00fc3b480bd00a500fe55786390bc20db4196859d0c7618dc28480bb03ba12b456f861d038a16cc25b84b1080e00fc09085870b12177c21f82ab05c21184212820317ad01b611e82eb004e0e2402d837f152201244398aaf0c72094c419804b10c6135c22d8b89064209b4434806d0fa61da41a88ae88093117c024406d817a02ba024c0270712094c11e806d012e1a5c34c886b06da17bc0ee804880db009c175850700b6012c11e8b010c6e288c527806d15720e8425a809b0a3a0864077406d90be227c579886480b7012c0138009071208f442c885300b6217422083a3163212d413a405b847a0bac004802707122abc31c859d0bc2094c41384db00962ee42a0875d0176077425681c5095e0654117852f0a5207b460181190852115a025cb2f00a1009e004802715ee293442d4027804e293422f886c804f00240138a4d10b621d41bf8a90804f0e241d082a7004e2934430402785d6142400482530882293442d883116aa2bcc26d826b10ce03c4033863c80131304175838904a608f40048097009620cc0138a4d1061009e58084d71542009a025c36b056a16545dc854110621d5c1d68aaf081a013431c85e10b72182c5638829063e07d2004c2eb07122b8431c85710012012c43985951772100c438404b8712002434c869705d62b8431c85e10982293443884b5095a0126533876480130bac57086390bc2136c0048c2f149a18dc2608051144608ac0778b2f01362d6c430400985d62b8431c85b90bc218dc51184db09820dac22f823d00120124274840d151e075c02580bd17720e0c5c687f10136011c5ad83f3158e3044434404b8ed215041178c0300a1012602487670b2a1da2024cbb9149a21d2004c2eb15c218e42f084db0982009c0048a4d0ecd00262608637144602f40048b5b013607bc5c640098012086452d402786d610340f84009870602f411e82eb098218dc52783a10c7216e42cf850906d60cb428f851d07b210ec259805b01ce03a407a807900120814081802700920b04161827b054a0a8c1454049808e09a43f840278c76158c31b8a2306d6120c04880470576308c06f40098c76158c31b8a2306d604040a4858f0b22156c00480910906009a004c56906d60124025809d001209e419e40278c76158c31c85b901160b0c013806c80b718ec30485cd0c7216e431b859f0a12082c2df820904fa016c0a4858f0b22153417182a308d6102427dc7f9158d130622f82eb0712094c435882d0d2a1a4c2608a670ec5130626d8ae10c7217846178a4d10d9100e58b876485d70e241288253047a209441f84db0806)) (q (ReplayFast.packedGroup 6 0x2254461837503ba02ec570824b16a618e420285710b3a08b40e381ed01e203bc08e809b14d6035c1378142826704cc17141e1826624840f082a711c507860f6880b0297062c5d741338572052c3d181e105fa247456888ff0266238c1558895048e0b8406c413383c20bf448e8ad111fe135c0998aed1186245c150885f099e11b403e867083c3052c3d181df03ba238c44a854103c10bf626b814b0f460c0c47f837f1522238c1558189072222520a5cbb911c60aac44a8adb048e14f429f891f123a076c0c482fd15e623fc1b8814a85fb24740ed843d122d0bae236814885c70a9c49042e18306217a155c2ab0573165448f42ab950e1e8c155891d015a217a155c4d7150e1e8c0ef885f142e140448b42a790be060c1248505055609ec153881485570aac3d1821b1796230a155c1830492141415288950556077c48f82b904ca086c06788c285731694531803f056e2472155c183049214140a48be7054f1194236891f123a089c48b42a594be0764575421d80ca08720bbc465173d018e022835f073a05dc03142178a1e085a151c28105060c6400e41cb873e072a0cbc197097909d60c5827082fb1194151417582ea05f413a81fd13510a8e5668aa283430684199429b80fa185a145c3a9075a0e042a4427d96722b34242417b874214140ef84d7096a18a40bd427b83060924134cab1160104c613481310fbd09e65818afb07f909de189832a84eb05f44e14273831a01ca136c04307fd09ae0f9841484d3077c098874284a70c4c5cb416f82de2e6a0b2c47b02c9091624d8454847f124c2a4411b823606e2119c465154508ae1db83b908e1072e1b58aa682f3072c0e6804882ef0d7c18a839c8293099c2c68534824711c4219817680af0fd4091403b884605e402b803b07da052210ec20f073907160e2821d003a089e1918b10843b00740e2832304fe087417e8c090a7e2b443488695141e1a3a10ec01d038a1a7426b828105060c8c18c845d077a1a942828b250c6e18e45118a4f0bc2087434a84b50742146c21c80bf06da13ac3488405041a13c4347421d803a071434e828105060c8c18c845d0d4a2c9431c85710bc209fc5948bb117762eb42a384af013619242e7868c841b12d419d4203809a25ba0e2c1c50d1a293400e828105060f241e2847106320c8434782030c92013400b800f00aa1a641de869d083a10344af4203838a1a34004857c838b0074140828307920f14238831906421a3c18f8691002e09fc00783cd077a07142ae8a630406192402a804d168a256c4b38503050e0e9452f86950d122ec45dd80530a422c12101c1c50aba298c05e838314f213542be8b45047a140c29941c58d32062400e828105060f241e2847106320c84347811100f2023c0488067009a19cc32480f10afa08ec10641bd837a1bbc0c3868c837b06240c1869882e3087450c414587a60fbc20f85e30821029e0c380a6822f0dd41ef4111863a007207dc399062d01960328436817f2af400e40b986e60dea053c07d15a5027603e8ac480b72a5c336404b822e06f201fc24914d1007e28782270a5500760e2809d007e0074327805b0d8e077c5a2850306ea007c13f83310502051405f835d017203241d58ae70d521494369824714be026c2318ae50c720e1c202857100961b2a02dc05b003b007400b80fb174e02740e284e9003e02fc1ae80a707562d145da85030a922df45b580790136044433586c30e761ccc1ba846304060cb431d854b0b9a0a845bb870d15ee1c72088c111045605c42ea865e8457175435c417186ea13640ee8b5908c630f444f89a305421c4c57b806c8223135c04b80af0e5a198c0ee83a10725029e05381c5013a02fc1ae8ba7183613a413f83cd077a005c1d581f1176a151c36f84d30dd6194437b86ad072a031425a82b912e1029e0e2809d017e0d745d383c9079a0f141de8017045608cc1d581f1176a0ea408884a10922029c09580f902e208f451685ef0d2908ce0e28ba704b2007c27483c9078a11bc2a48ba913f508ae0ef81db0c95081623682490a6d01b603686fe838b08ac0e285950702014c00f83c9078a0274102847b08de08cc361822f0cd508ce0c4800f002e30d41198af700aa118c0c4827f13ce258c11f864b0caa091c15d809515ad08fe026822f0d6108ce32c86b5045f076421e42058b2a0814289873a840b09642828513012e198c102824703b202ec5318a9d068e0dbc396422b838a2934289803f003e0f241e283bd0d8e1bbc2ca86f708de118c0398c130dc6115422089f6843f0e1416c420b848a29d2102c09714be1bba101c46309b614c20f4c46313dd071600f83c9003a0f1400b869d010611e403e8b7081f7020c07d41958662051203bca6500ed0486026895a823f197c25a866a815f1cb425a873a80db12d4386403f807e07e402dc331002e0514119806d1521012e59f80d6807f016c02580af007e047c04b809d05ea192a08fc04b015e00fc0ed823f023e027433183750176081454e411f807e02bc0ed843d003d037e0c48266809707c402540af832a02bc04e8666815f00fc0ca804b015e2b4400f87370312090c04a85a504ce016c0ec86c0815f00fc0ca804b0e7e02bc31885ad00b60d1436040af8e7e086c2648af70e6e2dbc38c4077817a0ec2025c04b007e01dc0578195003e) (ReplayFast.packedGroup 6 0x2d6459781ed031e2d541bf8af307522e5c20481e108be0aae43582351251078611880f103da063c44f844108be07844328a0d030e058c4ff41ad84de27fa053c23101e2019c59781ed031e29340d680a700ee1ee43b387a704eb1104127818708ca136c15540a795e6013c3d787b90ece029c3d341ad846203bc04d80f100ce2cbc0f6818f082201dc1288275035a180422f87b284eb0e0c1d185d508820f0c1258ae1163218dc25785c304ea1e6453d876287071e943af8795049e29ea03bca4d07062b6c03b8406882308c4077809b01e2019c59781ed031e2bcc1a1804f0786092c30084090822227c11a87648823117c3d5440988be04ca203ca4d0afa299c1378a7c809f013c61f434395e600745aa8b2f03da063c11883430b311006127837a86870efc08281090796307c22a826f02d109d61bb8a51068505f60c3817c84a308c412882748787136c3c187590efa093c0c3844104671814119427583da09d20a5c1ed02950e3e140827f05a50e265668b3886bf25644b2851912c10cfe1e283c908e20a8a182c23d01361802180c23d0c010a460858105037109ee08583bf020a0f3c26981b884e700444ee4261802229b212ac0110a5506fe00881be838300440e041b9802206e20c8c19100e505460848150836f00440db41e585d20792110c22106bd08e60088b0e846b01f418041a183421fcc27e422d830e1da20d6c24f0ec9069e25f8b30802b061c4254011847208b40088adb002a069a0bdc3890ac2024a00ac17b04c208d40bd8011002a06b210cc373060906b60058967009a20120bdc17b043206b411a827b0e8105ee0088b89044208d410c81df156600340bd87e884730044544405b89ae016a0ccc3a104a9012e29a85370a0a142426d8882802308e4025822d0522150c008404b8096002c00ac2b5046a0212005c00b002e0312008c22d009608e41108549032a13241f8800b818a0044005801500820faa090c78f0a861e42076c8af071e29bc458404b845a012c0d34063881a01342a98a8e809706b428b8259009615240d680ed02420e04110823504322bdc60880630e8e088411a85050e8a090c042874d05420a6c3a040638a2e018c0c48505027208044128243102a118c3ec412181da06b402582210a0a0e0411a82190e8e2bdc60881210f061e6c3d6824305420a6c3b241218a2e14140318201012d018e1c080c909c203d403183671272013404240ed835a012c076823504321d1c090851708b209cc2208259033109ce09c875e824308d40428259031201341a940ed835a012c11a87470ea208d41a380ed056a0212076c517046a1164076880d010a09cc28b833f02410ace0648bd9062603d2031c04500c60acc1e0c3c1078614521ccc46d0f590d4e0c9895284e701344b04269891a0a8a03fc32310a208f41cc404b846a012c2a38072809701fc02541cf826a21b2025c1cf0a8609840e7804b0a8608d4042804d023a254a130c2350ea509561d1813282ff0db425a83a102fd073e11a81ad043209ec02841ad846a00320d3c23500e5012e025854704e501fe1c18ad9035a1fc2025c4010926128424f85470a8614fc03f84c9046a08642018407081214141d4835b01e608f422d82a3030209540eb8a1f04ca20542d285a914c615c429983530442095c0d3809900a2201440e87ed0b06073c44783a10b4e0c4c04d84af0095095610c84090a0a08f40c082610b4a16a4531857116e614cc1a98a9504d209544484409951a2452203c235135a1d4a0d3c1d5034e050203fc4a10a7e01fa134c25703c6273203fc403047a060410c8269031a01fa201c0f706ba0ea2200c4a107ff29241d443f5818603d2008c01116990fce0268958810f021c4db43ef80862d7a1f6c3f908650fae58180f4810f021c4c243b18952083c1d843e58bd207521f1c36f073e013443f40058b160012043c08712b10f7e15a832a82e705cc5cc43d9856a0a621e9c49507ed0ee61db855917250ede0128a3087670ecc2bc80fc80071084001433f867e0a1c04243b1886a14521ccc37b11e10e2602683730b7215c41c44395849e1fda1c9c46508c621221c7cc2d11610e26591888e870f18ec3048b4886f711b403e8bce813b02743bf413f822a063409f426b9802282a048c4670121051623e8144846f131c135411b846e046a0d0c5110341079619b81e486bf307c53b4359856a28e21a5c1890f910d260568842868b2c5456a86ba85c311b417040cb819604940ea433f986601fa19dc189030621aa199c189054b091c15242bd8a760af2198c5fb0b1a16d2131ca5704c60d4c1a58aca826b11b409a8b90863b0cbc1f28a32836f06dc0dc415182a2053c1e8802109ca2e7208dc4cd02350c660c0844a836f17640db4317863e2a4a18aca4316b5092660b85e882ff2bbc19f4127824e04f209cc4650492141409c411d83061f3a048c07d02fe0244244811d008e1002189cb0d0102008200fc517003e0032185c5ab04cd0b961ab82e4860311b418040d9848e0362180cbcd16490bf6567808a85c7119c170c07d0cd90ae64fc816312fd0aae3028aa284fb119413e42a7890627aa0f0c1e11252119443241e188da118c43541c7878e0f2c239405b899e11b403e805a82870f8c1f584fc8267078438987110266238c2a2891f09ae299c53285990f46)))) (q (q (q (ReplayFast.packedGroup 6 0x2f605580bd00a607d437940bd817a03c408880bf0233113c00140f1817a03c4088c0ab0dc503c600e83c905020f142388316817b0ef400482e9079202f422a83cd00a6134c00e827f01561bbc078844105aa13c40de8137140903c602986f30dd61b7c0a686ee817b014c00e8323054611740f880bd0a8e1bcc37586df164a290c10640bd803a0c8c1e68053077a00242698a10815f0024206806c814f002402980af0e6d002600180f1000600245a28503174e014c00e83c9078a04040338111142e04640c080bd1536071423881310e6e1b4c33187010482135c05380928263014c13f81310e621c641da870882630d540568654817b0ef41e28053083a1b8c3778a9b017904660018009003a285c0de89c1000608ec5a28ba70792148c08a8152822300745688321067d02f6007801700aa014c13f86f30dd61b7c328840d050e080a029c01d044e165405e89810cc6000c33580110702303c02981010cb2192c0338275038903c62298118817b04c41c08011015600742ca8053182203c403381c5017a044403c814b011e15742b18a630b56082c01f86c282971bdc35682750dc504c613f801d02620b54380804d00220cfc18f871506b206ea098c38113020074007801700aa0c8420d838e823b14141524101802203c206bc23b0005030600e827f0506089205ec1bd0157002400140a78c661572043c16b000501ee1428a5d067901ce0088bc680a30044179400d8022277a001c011001a000c039807b0156021404d86010baa2d7411e81d704e20644028824f03dd021600880ee80f702f403d832d000601cc52686830d02021c042801114ce03c4532859901de1d4c3ef87ed013600c40808ae1053e0a8431b80a3102e288c5c28b5b0636203a043c00300e60214526836b06e20dcc03d80a70ea5000e006850501ae004404282b507e2021c10d80f100ce002c08e81310296144c00187450ea229643a1805114be09d431d874b0b9a3044171874c8007144c006821b010a096402680030fd606241a9400394b2004407780f10062021402689390182026c00685050a2e2f2403d83a106b205dc60882f905ee00741af896112b6088425781b503560ec414485db129e25544a880bb000505de40683330fad052e06b81310756003404282590a2e00443a981f70a922f24026832700f60d644074131810a0e941c08bff0ea50476042800d08060ea411e83810ea607dc52c81310fbe047405d84a6810f0fc40288011010a0ad406b800b07e6096400887530702144c51483ab0752064c3a8808708ca094c50040d781ae077c00680ab1012185206bc0d717961914055800d002203bc182822081af0fc400687450486086c06b40eb802203aa071c1f30341035e00682bf015702f403d40a7802202ac04280eb014e0ad41c540bd810a0ad405040a788b600443e08bba8143116c00880b5139603ac17b838a80f7003428280110cfe19f404280ef01e200c4535823d00f630fc05e80a100f20c4c3e58775102501ee03d80a7103a144c40d8259001a145c145818907020eac04282b50e9e002c02680e312a5029e03d801101de19fc33e80f114d608f404d8085001a141458f86390ae202a43a781df16e901ee0068505002219fc33e8073149a021440e82b506e216645338a650fd21d3c07787db15c2092c04d80bb03ba2d4c31c807b0ae2206c06b854716fe06440f682bb04d5022603a8c2680c70e643b24009801207b40c58bfc80132994004404f82fa2c9a025c6010f65002611881ed149a063c0048097165e03c4077804f11561b0435f8831113229ac2cc818708ca110411e8487159a012a027c1ed031e08c40048b2f01e203bc02780630136025c22f808911262fc444d8bd51149022626b85d5111a04cc416840d088209f2031c1ed031e08c40048b2f01de026c04b8af30686018c419889b09ae22844418077849a0dea031c5d508be04cc44f889c809f293402786c10d7e299c3bb404f812e013c03b876d08be1de43b7814d0ee5013e579804f0ee21de444f876e80132cbc11880f100e202240778bdf149a002439e873f10ea249c1f5824f09b60dec1c18930801307b40c78b2f046203c40388089014e0334077809b17be13640ee814b0012002c22f8be102ee01340318969124a0a1c49a417789b21c34481870b10ba0fac20083831215002626c823101de03c459781ed031e0dfc57983a9003a2e5c0d68009080224bc0bb81e0801300243508a6a83c307b40c3818b13fd06b638d892510c629ac0c384650359029e0538a4d0e7a1cfc53387bc814f136405380770f761da43cf822d049e2da2053caf3009e1da43d884010f51022611880ef013603c40388067165e2f7c0f6818f149a029c0f0823308be022412881950556093c13a87f712220c5449942ab80121a6c535408992021c5c491871910c201341f581870bf601e4044423383c208c4078806703da063c5268b5515e60d0c28284db055608cc4388401125908ce1d184db088218f446488670496061c11942ab949a07b4597823101e2007403880ef17be1c5c53583eb04de2ad45af804317b5078611880ef013603c40388b2f17be07b40c784d903ba2d640f0845f0266101c39682ab0e560f0a203c09b16b2227c03186ff120a1bf41e1c3eb0707028c5c241e1846203bc04d84d903ba) (ReplayFast.packedGroup 6 0x21404d84c909ae04d4102c90b06f6217209ac011014e06ec2978503095e2fe458f412181ba071404281010062132456d800b17120a5c5b683ab06ba03dc11e8085013618041d5835d01ee08f407a807915b605740e28bff0f421ea415081bb0a06185c3af40dd838a021408083ab06ba03d403c84c915b6002c0ae8b8900ce026c289801100fe04840e284c90a2602ac02d815d026a04040338b8915b60eac1ae80f500f201fc196808506d2026c23d801112021c0c3838909122a0e7c16f80a7003e06ec29780dd117d04d6080806717122b6c1d5835d01ea01e403f800b06d2021404d801103320484480890905be04d42af808f0306216a09ac5c314460bc4584851913bd04860748bff0f4d03a65ad85d30b922c543d780c5809a0d6203fc7b5121e04cc1a2892a80b7040403385130992016c46e80c500fe23f2062c1c511ce14fc56d8a1717121e4447783e311e901fe08080850a26016c378813f047a132446e81c511ce141403f88f508b60c8c4778135109d01fe28981c500b6239c1d184c911ba1bc404281010062019c04d847b066e2d6c14382970bae1714510806f11de05a4191815d010226b409080c5009a25b202dc0850136144c080805b0a2e01fc19b860116ba08f40eb827b027d01fe0428101006213240e2807302661ba409f823d160218ec2e6807f11d60c8c1ff80e780ba023604080b080ff08d4037816900f22c54422405b820202140e2805b09ae023447486f511ee04fc03f845a811b040403384c9038a14fc5738adb142e2e241ae83690f1a04cc47588d901ea03dc02682a105be01e411e8307014e06ec2e585d10b9a140c2dc85670c760b040468539080a0c6202dc36d065a02140808067013613240e2847b0022016c46a88df0dba1b641cf853f15ce285c1ae88d701ea0b7c03c80a7003e06ec29788ad01bb140c2578b090f860ebc2e9828f051a17241cb862516ee039c07482a908d2153c2ff844280b7135c06e8adb00b503760808067010a026c0e2853f11d21bd41cf8b5b050e04fc11e82ec80b7135c042809b099207141d5815d06ba03dc11e805b11c203744788b5b0fc6029c0dd85d3080a140c531818d0945016e1d5835d01ee08f4080808500ce026c0e2820311d2007c457805b108d080e26b839f16b60a1c17641fb91be237430088d881bb235c026878a816302c4051802080b3108c02c80dc83ef01740218020824f07ac09341f187de0502059c0b3065e02dc0a7c169008a05aa057c365015e03da0a1c50f04520852095c143098e06e2031c261029e04aa025c0ab0f1e018c3c18a59012e136c3b2804b0f76143c0f88af70f3607dc3d682e1152e08120fbc2e5182107c6055878f00c61e0c52c809700961eec330808502021d9412384db006200443d2837b003a07da025c0ab0f1e018c3c180850eca296404b824709b6026c28b8395051618dc5118bc90f66012c3d2837b16b61eb4190879a8097021404d80ab0f1e018c3c18a59012e091c3b283951792012c3dc83810c7617346088af70f5a0b843cd4063838a1e94055878f048607e43308085020204fc018876504ae07c406480f500ba018c3dc84d7148a0dec3dd81f782961eb2031c1010cc2021409f81f90156095c06480f500ba00c4008878f0b2a13841c087bb05160eac10d8253003200840a6804500c625341b34019866a0064188816a838b00440e241f58022131423a41f183e202ac54387b306ee0ce454383470f6502960428101019203d405280b300ba2894022802083e32a6c59587b283df137426f811f01e214b2001cc1d000507b6265800282a30544001415382a6000a08dc11b0005078615c8002838b303c00141238246000a013c027000506f660980028377095400141ad97ba000a0d0cbe3000503c60788002832b111c001416182c2000a0afc15f0005058e0b1800280e301c4001415b82b6000a0acc159000501be0378002822b0454001418d831a000a0b6c16d0005064e228800282cf059c001414f829e000a0c8c46d13dd02260448002809313cc024418f9302177454d854883170dec1a7829a800b28dc002400980122e12071c00901c505f600482b282ef00241f2416b801219ba0b4c00907d50546004815082a70024124414d80120c4a0a5c00904f1009e0048026828f0024581413f801229aa098c00907f904ae00485e8823f00242854111801229c205bc009016d040e00482dc81e3002450e40c180120f42010c009004102fe1d08c06817b28fc0a340af89c2095a053c44d000501d65b3800280a708a4029406d87960efc1d483ab05f2091202ac1690005014e28780da803b2f7c0014017801214bc0fd838107f5003e03a80028013040c00e80bd15b6003c00b83a700aa0ef41e280bf00a6107400480c1014e0444036804d01e225dc057873e80db02f400e83a70012014c036870881e30304088804d01e1044605e8adb0012014c08f866681e3030400e80bd15b6003c00b83a700aa02fc008800907920ef44ba896b063e146422a8978818302f41de8053079a002426989fc817f007419183ad017b007405e80bf064609a205fc0bd00060ef400483c908aa01d406040bd817a096400480530a92000c00e83230546123c00e8323077a02fc2788009078a005c4d6800b032a2964095813e817b002405e80ab0ded)) (q (ReplayFast.packedGroup 6 0x284062879c814f02ac00585491712021404d801901422444053890c809f013c09c80ab001615245c4808501360064050885b014e215a09cc0190a0a02840568185054a2242027ca590019006600580a112262eac05580a107e21e7c0068a591126082c0bf400d8156028400583f1051600642a483ab17120d5c1ae80f501ee08f40e2832b04ee0c3c1dd83c1083a28cc0278181001a245446086bd0f3d0036055800b003215245c483ab06ba03dc11e80f505160d5c08081c504ee0cac18783c107761074519804f030201e4033808f001a15745f481d2809f02ac2a480a1040a067c0eb89111226185448640198202003c055822500160a2c050804f010a0404018850507020cac09c86c902a60a9443c84e1019202cc07a8019001104e605580a10516021404d81010a0a090c10d820104c6075c10781890272073c0b18272841f02140808031012e02641074139814204e42208852809f04041f882210ef6003c3ca804f0eb90896460800b044e089444942278a120fc43cf80a117560a92112c0ab03ce026414581a1041f13840be820883a7028448a821b117d069e055825682a73084050415183062162031c0630336079c10781a702a60542031c06303a5082e2fd858d0415088600581ba842b04040b189c083f702841f885950f3a07ec45f8a59112206fc42d41fb81420fc43ce810100ce062428482a51122032407a885b00f2046605b8b2681bb003c08c811502d902860e280ab0016236c050859511be040403388d5042a2112050c0ab0016236c36d810101ba08f4042809b0062237405080a303f6071446a8217000605a210bc07900122f4c0b74017898a07cc00b42158156013c13a88ad14b22212108c77b015a20da07cc07101f10836055828a8413071419540c587e203143cc4207801615220b7c20702de2422103c00b020218ac007832a82df02ac1f8879711ae077c37c800b0202021406e8907013608f40c480df0b5215c408b888b14b22ecc45d400187ae103c2f985f50b1615ec0b780010aa103be11e812080230044077401d80220072102c01104bd0416008810480cb004403241ef802207ba03ac01100e901ee008807a802f004400b41ed802207b20a9c01102a5080e0088216824700440914175802205d20b6c01102d9036e00880da83ef00444e441678022059a081c0110205079600889d8810f004404341e38022264a02ac01100a9073e00889b68383004410841bf83b20cc20ddc3f1009506e615a8206835b01740584135837e07042558134820f22940ec88f6805700ac02e8106833f067c50a8a1308fe280a0cfc481140e11f42418a088223079c088819f037103be1df83cb08aa041205bcc0d0c75007600e80b701dd068e00889da82ff1da442e883301b221420aec989131a11f44c5414d801205a209ac1e303450416082810900a9049e1b180f48243037408041078082008200ac33b002a23ca07cc06f004103a65bd800901f1037609f808480cb0194215805481af0bfc13340a98136021200bc53d002d0246137823e8113104c093407f81ae022202dc10703ed006e0c380908017021408084c90a2600c4055805b0036037438280a3015201fc005879d03b202cc4488169031a07dc0d6407f8202021400d851309920374382813f047a01fc28280ab00b600c405180b302d2002442d890903060baa06ec07f003601cc055805b010a132406280a90f32077c5f38856818b021404d80a78c0205fc12d8b5c80ff006c053853f010a040401885130992071448a870b120604fc26b823d014602a400580dd0012081200dc0850152006c03980a70a7e02ac02d851309920714008800b00fe1ef449380c5126d01fe042853f0202019c04d81c501ba01e403f81450f6d0376042810100620ffc24e84a100de037203fc067013601e403f81450cd101fe03c8067013604fc11e8203028a1ea200dc073014e14fc04281010136144c03f836b003612d455c8a230c3203a4556827a81d3026c180813e803701fc05384c902020214054800b024203a411e80f9003604fa090c0850146040401880670a26071419183ff0012079438b40e98166021405481010062026c28981c5002204841ff807901d22a343d34121893a128406e807901d2246415085050c2e218206ecb8302d102ce037810080ff04040378085020200c428984c9038a037403f80b3135a0df42be8323026608f44958505039d02ce04281010a2607143d387b50cca0ddc22d813f01661414191823d09aa1ebc585876680ff037404281010062019c28984c9038a0334039872f028e05a40518079029a01fa06ec0ab00b6040403380850136132400883f1001603741f981df009a03442b985630ada298c049825d160103760428101038a01cc01881330cba04fc0a3816909ae08f403c8aff0c76028c2e6814d162a1eaa053c0ab00b602140808067013607145c483ab02ba2b6c1ae80f501ee01e411e80dd014e04cc09081450f5604d458a85cd0c762c020a2c04d03be0bf209ac1c502661edc3d5801f162a08243c041219712029c0e28085020200c4264829713d204541498998814f0374055805b02420eac1ae80f7047a0da456d8085013613240e28011060204d44818795014e06ec29781df0a0612bc57289f9028a268a09ac3ab06ba03dc11e836902ba) (ReplayFast.packedGroup 6 0x684051806f01f205a43ac8081013900e601c81c50ef900e601c85950f0900e601c864d020201c4037816900f22f4c0a5877e80731934077403780ce03aa013c00f07b1008608a8089013207cc20b813d024a03e40b3816d085a0444013401f8376007c010808502020eac5448b890136019c1ae810701ea013403c808b028a157c4998a2316b60714491402180ae021404d8073003e008408581090e6a1cac34b81df0c6a060c39c820300c5008604280a300c200dc0808031008606c403b802100de05a2010c3a9010a0404018805d00b600ac129802100ca24e401c893b129224f44a581130af228dc0028173127e05644a04077810a028c03b8100808702140518101008601de1ae83a5020e03d4026802b12b9010e02b8085014600dc0808031019a010c52c82570256250c0018064808704840308037034e0ea404280a3020200c40e180c90086067202bc0850146018401b81010062026c0398595070218ac05080970242069c03b80c9033a079c021c0430ff600ac12981d500ca24e40d4893b129224f44a583db00ad025e080806101420e0404280a3006e00c400f8a59012e07640f9894300de0192050c1f3052101de00f81d900ee0dbc5a5856d14c6007c5b98ae111a101de00f88cd0a12038449a4061895e00dc04281010062026c03980a3036606ac0308595070201dc04b80c90496010c0ea4077803e02ec0ec894300de019439586230e7101960a7802080c302140d581b50366028c01b81010062033409580030a4e0194030823d0426048452981090da2095c0fb4061810a0404018806080cb0604082802102ee05a4020813a80c3000c00f8061028e1cd402980638d7a1b42030c067003e033407a807900b6023c0ea856304ae0c2a01bc10100ce021400f835b06ca0d8426a83a901ee03d411e807900ba071401b84af036a13cc0958521073a0c3c0328181011e15842f084ed124624b41bd8870806f00c41b280f50146016c1298361003e03340e2803709c213d427b809705220764004802b139e274c4ce89d1034e0f7c4ab83d501fe08744d54037814604ac03081d1006d01861b280f504ae01841e383cf09cd01860e280310012069c0308a4a806f073427184e50522046c01b404b820e0eaa00fc1c500c6089c025801f047e16540a580a1041e135c03b80c480c70714113823f03a60484042823d034202cc0b480a300120314107804b003e141c0c5404b94b2025c11f84db04fe063c02580bb00c60284095825702420214080823d0136019c0de81171556089c2b6856f095e298c2e18a4b163e10e41c6406384fe025c1a380630702063c025836f065a02ec26d823f01c6074c1d08121010a08f404d87f70c6e18e451185710b660cf444780d3053e0a140f6804704a1038e11f81f5098a06540c981ef01c509fe54481c5044e0fc41d580851712012c12b8107013616840314111879e0442098c003026109f6005820c849b00cc126424b89c2092a13dc2b5052909e615a8296801b0b6c006427785a60032139c2c9001909c6165800c84df0b14006426b88320032134c2d10019098e163800c84c30de4006425f8562003212ec2af0019096e1c2800c84b3183c24441ed8836003209ac3290019047e11e8bd281e30c940064037823e03c458d401387e200dc01782590532286c58981ed0a1e02d45a080130269096616582cd0751095e04b804b03b20774050424d85ee28ea0d7c2d7049906b6190800c82ef02140808031028e010c0d78176808703d40428043035900064dd89ef13d626c4000899484ab27b44f7847f1375087e10f800c84a30b640064037806e2c742f841a59466015403281a4849f081c0b7801f17a605420d2c52307390186287819500be018410181a51285093615d800c82970684059814a8497079c5ec4249855a0032083c37f001902ae0558106815f02ac057424581560e4a076c0ab01d9090605586f4847f02ac376423b81561b9211ac0ab0d1508ce05586f0846302ac355422d8156239a114c0ab110d089e05588e4844b02ac3704217815623ba108c0ab11d5083e05588ec841702ac424420981561e2a103c0ab1161081605588b2840302ac3c641fb815623d20f4c0ab0dd1074e05588fa833f02ac474419b81561e220c8c0ab0f210616055879282ff02ac3b5416f815622da0a9c0ab10ed054605588ae827302ac362412b81561522094c0ab1069040e055884681cb02ac42540c581562132053c0ab0eb5028605588f880c702ac479404f815622e200fc0ab116900660558206802b1104139400d803e006400f801501420fc4108808501460284121801f009e0fc43298085001a04040188003038a05a410b8794809f007c17a80a0803f028400f804f001608840a886bc809f005400588bc803f00342ca800b122100660fd800c802b003454c8b8f0062014c001801f002a052c0b780e503d2064442c4015801a007c00181bd15322e3c018805302960caa006c015003208841f8800d0202013c1c081bd0f2a194c03380630eda09d43ae406389c2066c0f3812b010a028c01880b303ce066c27080f900c605dc0948102802b02ac006808501462f2404d81010062002c14580190a0a028452c80a716e60a9431c80150ae20dbc5a540a78d5e02cc0a68208809f02ac00580190a922e24053804f07e2))) (q (q (ReplayFast.packedGroup 6 0xd04513808e810f0714430407f946a018203bc09b0602008203ac1a1001101be0e2886280d707b4034c25f04a1018e23d83de802311ec008405b88f6071a029c1f9015d002e029800a80af11ec11540559496002a028c47b1465010e23d83f6807b033c005403b85ce002a01bc0db001500d623d8bf4805b143c005402783f2069a007c00f04c60eac05981ad026a03c408a8035085600dc0138163005900de080829d065e2e9418e402787ce055c013832f034900d60078263075604d4078803506c20cbc1cd8101049a08e411b812a802b086c00a4035801e04d413180b3035a03c4139826f04e204541d58085020200d40108431006e04ac5258b1b034e05e40f8819c806f04041d580a102d205ac1f784f7028100ce52c800a805f016c061826c805b00b4075402780aa0a740b3400f801e06e41f480eb0066009a007cbc5020200cc0078278805b02d45f54021820200b409f810b004100b60848120804b088c0054023835a000200fc02d0f99004e0c48187041500064f9800100ae26c40d18013047a07f400581430419004e00f89bb0026278c02b8115132a26c44a281a313c200944f78ba1005e01fc0018023133e0ecc4c380fb174a002c0d380f3010200dc0e481d1010a2f6405840238026008a017c62b0121009608a89950026278c02b80fd0af226c4002899f004704bc0968062803f18ac00f8001025604544ca801313c60f7401481a30a2e05c200fc0010312007a000c11500ae063402a8075004627cc246800109d20062011c11500ae063402a849713e5004e08a8057002600940178069004500be02a82fb02cd008e00f8057022a00941748013080a26544d88181026e04bc4ae899f004600f408685790b0200142ad83b7011e159c12c4025822a015c012801307c200bc043402580260f8408a8057004a12640b3803307b209aa012c013059e257402b8115136200940b1897d025e267c01d89ef07f2048a012c057022a059c22d829c8027015c08a899513d60f5c01289bb00aa059c14e83e705f600cc1ec85a3021e27cc4f7857f091a109c30880131706010a012c11500ae01bc04383e7004a01445b280ea808727cc1308337022a26544f583d70a2e0654293806b13e2097425d84a5018100964f5818d003e0094021406f93d6063400f8025008606340b189ed003e27ac23e89ef045600be019845b1475009608a899507ae068c20680250066058c4f6800f07b209e41f4833713e214640cb8612804b015c08a89951362021c4be83e7172615fc2b5802505d20ee2012c115132a00941ec827b006a00bc19b898f12ba013404f4069893e27ca031c9eb12ba06bc4f14057820201840ac89bb00be27b423d825507da0a9a027c187020500fe03c81688073041c1d44037936207fc4e3402182ea0704005c08900ae13e41c081eb09c2008400f800b006e13f420281c502a2231c41c8387007d00de0e2811500ae0d1c04484f903d6008400f800b007205444638133033220e41b7803f0c6e288c0db81ab010900860c6800b01ba0634034805710f61b34010400b80d2018c005805703da07ac12d85ed09f213840ce827d0202021402e81ad0356032c041400b807200dc03785730ac6002c00f8189009d01be01b80770016007c037840500ae0e0404481eb0bda12bc02b84410746141428d86270c5e298c2d7803f03960d1c41e408980d2018e353806280ef01a402b8077003e063415e88830dae008203bc039006e062403b85bd0ace013a03bc039009a0dcc03b821906a202a4069407780720134034805700ee13e405c887c80ef01a402b88830dae233c27080a480df018403b806900ae01bc3538017110501be01b81890072015c27c884300de2d2203bc03700c2110401c8189091601be3068565009f024c0338100806f015c01c8037080a105c0f6801f009a01bc027844100ee14141d1803906e615bc2b98a4f1456146c16184af050a0a1c5d8820480ef00dc202805703da105c00f83810072013403b85b90c0e2d24094407780720dcc161834d050a0a1c0698b43040901be034815309f2015a01bc05700d2054c01b84f9009d00de1d1803700ae01a40a981eb09c204e415b8381003e141427e8441095e146c31785af03960294102403780ae01a40a981eb09c20ba412d84fd095e01bc02783a3056e007c28284410a36189c31780ed0b8e06b41248277050a10c401b82ee80df131402b4069801601bc02b8069003e00e42ca81890c5608bc06c81ad119501be034801f0072062408e4069838604e4031c1a70241015e02b8063009e04e40058101024207140018071047a05a403c814b049d018e02b800b003e062403180690daa0404090800300ce01c411e816900f2023c2ae809502962322035c27700260032034c03903be002c00f84d70606041c0c48391015a071441c83a9035a20940ce8a5300f2047c41d40638016007c01c834911a5015e02b80618016007a02bc05702de07140a8889f0882081c09c81a100e603a4102823d017d015e28b847b0256015c01c81df06ea062405684d700c2071441c4061938211044fc81e109de05840ad806900d6102c4cc89b5017a286202bc03903121b5428282a5038a068444088c50132032461a80f500122322021c10701e20ea201cc3f1044219340e2877d00721e1c22080850202) (ReplayFast.packedGroup 6 0xfc407080410ec10036002819d0046020409883f10c8e011c3324005800a00340178085020202cc000801d011a018a002c073003200340008063010a008411e81010062026c1f88097002a00a4026804903ae001405184e102f900660068085020200c4033809b07e2025c01e804302f6175c059803b0ac6006a006c04b001a041c0118101003200e455a806d00b600d4134807d0231012e0068023005e0066042810101662ad400e400d8046041c08080190072003c0f6806b001a2d7c09340098d7a0022003c18b000d001600280aa8093035c004404782060022021cb5b000d010607b8006807f03c4003403d850e001a01dc0050cd100de0ef8008806b0014393402f800a1a82014c0050f6d007e1338008803b00c40b44015800a00243db8105126d004606f8008800b001c0048011002a033c00e8517020200cc06f8001128e26f4038800f074a057c4f2899701fa15e400289f7007e10bc1e3807e800b0024003858b019e037c4de81591366251c00a800500b22684017898a8023002400e85170202037c059800100e203ec01a805f039e250400783a5132200444d3821b00a226e4014810d02d2051c01980570af209b44df8005133500760038009019e037c10a89f8803309f400c80630095005e083800c80130fc400480a7000e0214010823d01360fc400480730402005c28480e3031618dc1048a2316b6008a00bc007002e00241f880a70b2a2a640c8802109ae08f41bd81090046082200bc00907e2061405380dd012e005c26d803302fd005e003838901d90036006800f04a1004e00380eb020d0026004827d010a04040188067002e00cc00983ab0032007c00e80230166003c0b48ab500d6020a00ec0090202019c00b8033003e004c00e80f507ea031c07c401f800e090411a81150461007613e8063075600640428021020203cc188801d0142012401b401d81ce018a009c00904fa0d741d2801301e9005e080808500620084004827d004e03240ce804300ba004c00c83a500a6092c04c814d00ca043c4a44013800e002413e800f0086021406683ab1712041c031804d0102007c4bd897301ba0a1c07240098202001c2ca8b2b010a026c010823d0012008c0268013021203bc07240138466052a004c007010a008411e809b00e2019c2ca8b2b0006002411981fb042e05a41cf836f05be036c04a807916ee17042e985cd05e22c2431d8439095e0c3402a4009800e0214010823d00e22cac00184d7001207a4108816900f203c2004c375010a008411e8009000e002c11d8509031608d2004c007010a028c1cf84d7004208f4038800302d202c403c802b021e03dc29b820b002618dc08480e11446041c202807b00d1001e0038009014a02bc08085950242000c03880b9047a05a403a804f0212041c01c800f035a03840418ab5080a01a2004c017000f000400e800f00e6032c004803b0436044c08080850042019c06f823d0b4e07940e782650972057c2d581e30ac6024c003403b808e0e04000810100e200ec059803d0146007400780df0012141415280c1016205a40a6804100c601aa023c01d001201cc0658047006602f408d808680130fc4030862b001e0e0405980c302020214038816900f2028c0588009005601140568063012204441288603080a03a2030c3f10a2e031402380cb00322e22023c07701090076042809b015e048411e83f1013e018405a80bb09b61fdc00e86370c720774511857100e602e444780cb022607b4196836f067a16cc0698285053e011c10f40618202019c019819d00ea01e404b80b701c50076042809b015e048411e851704fa0fc404f80bb0fee18e42b88b81152a034406a80b9020e011c1b780cb03da00740078068807f0404059827d00e20f4c0b440258202000c04280670062006e01f808e802f006c06f8017048e136c1f8806104ce16942d48a630ae203fc1f880850136021c08b8090802f006c06f80250a120a941f8809d0186005a012c3f1004a027408d806e80c307640ed80c48037006c030808901be0fc40ce81010b2a022c03c809100ce02dc085408987e202fa030c01b07e2027200dc0890036165406c401b806613e400d4015802a0182009c01300c1018e03081c500c5013e03081c5009d046e0df806082330574030401180c20714008405b80b6018208ac27500c1044e0e2819882230c24030410f848a0182085c5eb00c1042653d806080af015c030405180c207140284095812a0182082c34b00c1040e1aa80608087010c03040ff8b6e018207dc061038a059201ac1c5006a018207bcbd300c103c65e8806081df2f5403040ed95460182075c5f900c103a65a4806081c72c9c03040e182aa018206fc18900c10376232806081b7118c03040d9838a226a067c44100c1032e0e28132818b07143d340c3838a195a060c1c50d6502fe0e2876e817b071444c40b9838a08b205ac1c5045102be0e28224815b07143d040a9881a0182052c1c5033d027e0e2819a813b07143d44097830e0182048c1c50ebd01d60e28102803701840e281890e36090c2848863164e119431d81490ac6164c30481d70132045400d819d00ea246a044c061038a0624044889901170714030810100660674033807902322182044c06103be0624042810101360084033823d01be16a42d585710ac6)) (q (ReplayFast.packedGroup 3 0x140068023010a008411e85950022000c00580090a121c8c003869a8007001400680850046028c0838021047a00040078101000600442ca801d004a04c403c802b0aba158c2b38069022216ac3078405003e03a401b8866801b00140428021047a000c0808595001a0fc4013800b003a01e400c8af50106011400a8405002e018c05483a90eee004c3d7401587e200545b1803f0f5d00660028003010a0404005801d005a01c4000814d066a0c3a006c0050b2a00140808033033a294c0018079047a003455a8083008a0064202801b0152005a00dc3f10ece1ebc284800680330fc428480150ece001c3d740158022) (ReplayFast.packedGroup 1 0x1a021408080110002026c0108067047a000c0318093003215742b08a630ae2223c28484768007)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17822 : (runProg 6 (evenMask 217) (s17822,get4 s17822 0) p17822).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1551 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1562 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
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
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h40 h63 h64 h78 h79 h84 h87 h90 h112 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u80 := (R u112 (R u79 (R u78 Z807 78) 79) 112)
  have u20 := (R u84 Z989 84)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u112 (R u109 (R u78 Z2359 78) 109) 112)
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u79 (R u78 Z648 78) 79) 109)
  have good : Claims4 f s17822 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5474 u22 22),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1477,Z7657,Z1477,Z1477⟩,(R u113 Z2617 113),Z3823⟩,⟨⟨(R u79 Z344 79),Z5660,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u113 (R u65 Z1720 65) 113),Z2847,(R Z4358 u22 22)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5793,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R Z1994 u110 110),Z3104,Z4608⟩,⟨⟨Z1201,(R (R Z7054 u16 16) u80 80),Z1201,Z1201⟩,(R u112 (R u107 Z2274 107) 112),Z3495,Z5006⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5504 u22 22),(R u65 Z34 65),(R u65 Z34 65)⟩,(R u90 (R u78 Z1551 78) 90),(R u49 Z2688 49),Z3863⟩,⟨⟨(R u78 Z486 78),Z5691,(R u78 Z486 78),(R u78 Z486 78)⟩,(R u43 Z1789 43),Z2886,(R Z4414 u87 87)⟩,⟨⟨(R Z959 u20 20),Z5826,(R Z959 u20 20),(R Z959 u20 20)⟩,(R u112 Z2080 112),Z3185,Z4660⟩,⟨⟨(R u90 Z1287 90),(R (R Z7316 u16 16) u80 80),(R u90 Z1287 90),(R u90 Z1287 90)⟩,(R u45 Z2335 45),Z3601,Z5029⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5539 u87 87),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1574,Z2748,(R Z4061 u22 22)⟩,⟨⟨(R u107 Z548 107),Z5723,(R u107 Z548 107),(R u107 Z548 107)⟩,(R Z1862 u40 40),(R u90 Z2979 90),Z4504⟩,⟨⟨(R u84 Z1039 84),(R (R Z6246 u16 16) u80 80),(R u84 Z1039 84),(R u84 Z1039 84)⟩,Z2201,(R u112 Z3306 112),(R (R Z4952 u22 22) u87 87)⟩,⟨⟨(R u90 Z1359 90),(R (R (R Z7342 u16 16) u64 64) u80 80),(R u90 Z1359 90),(R u90 Z1359 90)⟩,(R u113 Z2511 113),Z3671,(R (R Z5420 u22 22) u87 87)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z5563 u87 87),(R u65 Z227 65),(R u65 Z227 65)⟩,(R Z1647 u64 64),Z2790,Z4106⟩,⟨⟨(R Z614 u80 80),Z5761,(R Z614 u80 80),(R Z614 u80 80)⟩,(R u45 Z1904 45),(R u107 Z3035 107),Z4558⟩,⟨⟨Z1134,(R (R Z6775 u16 16) u80 80),Z1134,Z1134⟩,(R u107 Z2233 107),Z3394,(R Z4972 u87 87)⟩,⟨⟨(R u90 Z1440 90),(R (R (R Z7371 u16 16) u40 40) u80 80),(R u90 Z1440 90),(R u90 Z1440 90)⟩,(R u113 Z2551 113),Z3722,(R Z5452 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5481 u22 22),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1490,(R Z7686 u64 64),Z1490,Z1490⟩,Z2634,Z3829⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z5668,(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,Z1745,(R (R Z2865 u40 40) u64 64),(R Z4376 u87 87)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5799,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R (R Z2020 u40 40) u47 47),(R u63 (R u45 Z3121 45) 63),Z4612⟩,⟨⟨(R u8 Z1221 8),(R (R Z7063 u16 16) u80 80),(R u8 Z1221 8),(R u8 Z1221 8)⟩,(R u107 Z2278 107),Z3505,Z5013⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5524 u87 87),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u78 Z1555 78),(R u113 Z2712 113),Z3874⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z5703,(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,(R u43 Z1802 43),(R u113 Z2924 113),Z4472⟩,⟨⟨Z982,Z5839,Z982,Z982⟩,(R u112 Z2092 112),(R Z3207 u110 110),Z4668⟩,⟨⟨(R u90 Z1341 90),(R (R Z7321 u16 16) u80 80),(R u90 Z1341 90),(R u90 Z1341 90)⟩,(R u112 (R (R (R Z2483 u80 80) u110 110) u111 111) 112),Z3616,Z5034⟩⟩,⟨⟨⟨(R u8 Z148 8),(R Z5544 u87 87),(R u8 Z148 8),(R u8 Z148 8)⟩,(R u63 Z1581 63),Z2773,(R Z4068 u87 87)⟩,⟨⟨(R u107 (R u79 Z557 79) 107),Z5735,(R u107 (R u79 Z557 79) 107),(R u107 (R u79 Z557 79) 107)⟩,Z1875,(R u90 Z2988 90),Z4518⟩,⟨⟨(R Z1065 u22 22),(R (R Z6282 u16 16) u80 80),(R Z1065 u22 22),(R Z1065 u22 22)⟩,(R u43 Z2212 43),(R Z3312 u127 127),(R Z4957 u22 22)⟩,⟨⟨Z1387,(R (R Z7353 u16 16) u80 80),Z1387,Z1387⟩,(R u113 Z2516 113),Z3680,(R (R Z5424 u22 22) u87 87)⟩⟩,⟨⟨⟨(R u8 Z251 8),(R Z5570 u87 87),(R u8 Z251 8),(R u8 Z251 8)⟩,Z1652,(R u63 Z2801 63),Z4114⟩,⟨⟨(R u45 Z638 45),Z5766,(R u45 Z638 45),(R u45 Z638 45)⟩,Z1943,Z3052,Z4566⟩,⟨⟨Z1143,Z6841,Z1143,Z1143⟩,Z2242,Z3415,(R Z4977 u87 87)⟩,⟨⟨(R u84 Z1447 84),(R (R (R Z7382 u16 16) u64 64) u80 80),(R u84 Z1447 84),(R u84 Z1447 84)⟩,(R u113 Z2556 113),Z3756,(R Z5458 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5486 u22 22),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1513 u77 77),(R (R Z7842 u40 40) u64 64),(R Z1513 u77 77),(R Z1513 u77 77)⟩,(R Z2651 u20 20),Z3847⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u40 40),Z5677,(R (R (R u8 Z378 8) u16 16) u40 40),(R (R (R u8 Z378 8) u16 16) u40 40)⟩,Z1754,Z2874,(R Z4392 u87 87)⟩,⟨⟨(R (R Z906 u20 20) u22 22),Z5811,(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,Z2029,(R u109 Z3150 109),Z4626⟩,⟨⟨(R u84 Z1245 84),(R (R Z7295 u16 16) u80 80),(R u84 Z1245 84),(R u84 Z1245 84)⟩,(R u45 Z2307 45),Z3524,Z5018⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5529 u87 87),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u78 Z1559 78),(R u113 Z2719 113),Z3879⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z5710,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,(R u107 Z1819 107),Z2949,Z4480⟩,⟨⟨(R u84 Z1023 84),Z5850,(R u84 Z1023 84),(R u84 Z1023 84)⟩,(R u109 (R u107 Z2139 107) 109),(R (R u63 (R Z3232 u47 47) 63) u64 64),Z4684⟩,⟨⟨(R u90 Z1347 90),(R (R (R Z7326 u16 16) u40 40) u80 80),(R u90 Z1347 90),(R u90 Z1347 90)⟩,(R u49 Z2491 49),Z3641,Z5040⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z5549 u87 87),(R u84 Z181 84),(R u84 Z181 84)⟩,(R u79 Z1601 79),Z2778,Z4084⟩,⟨⟨(R Z586 u16 16),Z5748,(R Z586 u16 16),(R Z586 u16 16)⟩,Z1882,(R u90 Z2992 90),Z4538⟩,⟨⟨Z1077,(R (R Z6766 u16 16) u80 80),Z1077,Z1077⟩,(R u43 Z2223 43),Z3328,(R Z4962 u22 22)⟩,⟨⟨Z1399,(R (R Z7359 u16 16) u80 80),Z1399,Z1399⟩,(R u113 Z2521 113),Z3688,(R (R Z5429 u22 22) u87 87)⟩⟩,⟨⟨⟨(R u78 Z290 78),(R Z5581 u87 87),(R u78 Z290 78),(R u78 Z290 78)⟩,(R Z1672 u80 80),(R (R Z2835 u87 87) u127 127),(R (R Z4315 u22 22) u87 87)⟩,⟨⟨(R (R (R u78 (R Z721 u77 77) 78) u80 80) u110 110),Z5772,(R (R (R u78 (R Z721 u77 77) 78) u80 80) u110 110),(R (R (R u78 (R Z721 u77 77) 78) u80 80) u110 110)⟩,(R Z1967 u40 40),(R Z3078 u64 64),Z4578⟩,⟨⟨Z1154,Z6867,Z1154,Z1154⟩,(R u43 Z2250 43),Z3434,Z4995⟩,⟨⟨(R u90 (R u84 Z1453 84) 90),(R (R (R Z7386 u16 16) u40 40) u80 80),(R u90 (R u84 Z1453 84) 90),(R u90 (R u84 Z1453 84) 90)⟩,(R u49 Z2578 49),Z3773,(R Z5464 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5492 u22 22),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1519,(R u84 Z2673 84),Z3859⟩,⟨⟨(R Z455 u77 77),Z5684,(R Z455 u77 77),(R Z455 u77 77)⟩,Z1780,Z2879,(R Z4408 u87 87)⟩,⟨⟨(R u90 (R u84 Z924 84) 90),Z5820,(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,(R Z2043 u111 111),Z3176,Z4640⟩,⟨⟨(R Z1279 u26 26),(R (R (R Z7306 u16 16) u64 64) u80 80),(R Z1279 u26 26),(R Z1279 u26 26)⟩,(R u109 Z2322 109),Z3557,Z5023⟩⟩,⟨⟨⟨Z88,(R Z5534 u87 87),Z88,Z88⟩,(R u90 (R u78 Z1564 78) 90),Z2734,Z3883⟩,⟨⟨Z512,Z5715,Z512,Z512⟩,Z1841,Z2963,Z4492⟩,⟨⟨(R u84 Z1035 84),(R (R Z5966 u16 16) u80 80),(R u84 Z1035 84),(R u84 Z1035 84)⟩,Z2175,(R u63 (R Z3237 u47 47) 63),Z4714⟩,⟨⟨(R u90 Z1355 90),(R (R Z7336 u16 16) u80 80),(R u90 Z1355 90),(R u90 Z1355 90)⟩,(R u113 Z2507 113),Z3654,Z5051⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z5555 u87 87),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1625,Z2784,Z4092⟩,⟨⟨(R Z590 u16 16),Z5755,(R Z590 u16 16),(R Z590 u16 16)⟩,Z1887,(R u43 Z3009 43),Z4553⟩,⟨⟨Z1124,(R (R Z6770 u16 16) u80 80),Z1124,Z1124⟩,(R u107 Z2228 107),Z3375,(R Z4968 u87 87)⟩,⟨⟨Z1419,(R (R Z7363 u16 16) u80 80),Z1419,Z1419⟩,(R u49 Z2527 49),Z3713,(R Z5447 u22 22)⟩⟩,⟨⟨⟨Z300,Z5654,Z300,Z300⟩,(R u49 (R u1 Z1688 1) 49),(R (R Z2839 u87 87) u127 127),(R Z4342 u22 22)⟩,⟨⟨(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111),Z5783,(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111)⟩,Z1985,Z3100,Z4594⟩,⟨⟨Z1161,(R Z6880 u64 64),Z1161,Z1161⟩,(R u107 Z2270 107),Z3488,Z5000⟩,⟨⟨Z1466,(R (R (R Z7394 u16 16) u64 64) u80 80),Z1466,Z1466⟩,(R u113 Z2602 113),Z3800,(R Z5469 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5477 u22 22),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1483,(R Z7681 u64 64),Z1483,Z1483⟩,Z2626,Z3826⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z5661,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,(R u113 (R u65 Z1723 65) 113),Z2853,(R Z4360 u22 22)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5794,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z1996,Z3105,Z4609⟩,⟨⟨(R u8 Z1209 8),(R (R Z7056 u16 16) u80 80),(R u8 Z1209 8),(R u8 Z1209 8)⟩,(R u112 (R u107 Z2275 107) 112),Z3496,Z5008⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5506 u22 22),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u90 Z1552 90),(R u49 Z2694 49),Z3866⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z5694,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,(R u43 Z1792 43),Z2888,(R Z4415 u87 87)⟩,⟨⟨(R Z960 u20 20),Z5832,(R Z960 u20 20),(R Z960 u20 20)⟩,(R u112 Z2083 112),Z3186,Z4662⟩,⟨⟨Z1306,(R (R Z7317 u16 16) u80 80),Z1306,Z1306⟩,(R u45 Z2337 45),Z3613,Z5030⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5540 u87 87),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u63 Z1576 63),(R Z2756 u22 22),(R Z4063 u22 22)⟩,⟨⟨(R u107 (R u79 Z551 79) 107),Z5726,(R u107 (R u79 Z551 79) 107),(R u107 (R u79 Z551 79) 107)⟩,(R Z1863 u40 40),Z2984,Z4508⟩,⟨⟨(R u84 Z1040 84),(R (R Z6254 u16 16) u80 80),(R u84 Z1040 84),(R u84 Z1040 84)⟩,(R Z2202 u110 110),(R u112 Z3307 112),(R Z4954 u22 22)⟩,⟨⟨Z1360,(R (R Z7344 u16 16) u80 80),Z1360,Z1360⟩,(R u113 Z2512 113),Z3672,(R (R Z5421 u22 22) u87 87)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z5564 u87 87),(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R Z1648 u16 16) u64 64),(R u63 Z2795 63),Z4108⟩,⟨⟨(R Z616 u80 80),Z5762,(R Z616 u80 80),(R Z616 u80 80)⟩,Z1913,(R u107 Z3041 107),Z4560⟩,⟨⟨Z1137,(R (R Z6776 u16 16) u80 80),Z1137,Z1137⟩,(R u107 Z2239 107),Z3395,(R Z4973 u87 87)⟩,⟨⟨(R u90 (R u84 Z1441 84) 90),(R (R (R Z7377 u16 16) u40 40) u80 80),(R u90 (R u84 Z1441 84) 90),(R u90 (R u84 Z1441 84) 90)⟩,(R u113 Z2552 113),Z3724,(R Z5454 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5482 u22 22),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1492,(R Z7753 u64 64),Z1492,Z1492⟩,Z2639,Z3830⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),Z5673,(R (R (R u8 Z375 8) u16 16) u40 40),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,Z1746,(R (R Z2866 u40 40) u64 64),(R Z4382 u87 87)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5800,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R (R Z2021 u40 40) u47 47),(R u109 Z3137 109),Z4614⟩,⟨⟨(R u84 Z1238 84),(R (R Z7064 u16 16) u80 80),(R u84 Z1238 84),(R u84 Z1238 84)⟩,(R u45 Z2299 45),Z3517,Z5014⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5525 u87 87),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u90 Z1556 90),(R u113 Z2713 113),Z3875⟩,⟨⟨(R u78 Z498 78),Z5705,(R u78 Z498 78),(R u78 Z498 78)⟩,Z1807,(R u113 Z2937 113),Z4474⟩,⟨⟨(R Z988 u87 87),Z5840,(R Z988 u87 87),(R Z988 u87 87)⟩,(R Z2098 u72 72),(R Z3208 u110 110),Z4678⟩,⟨⟨(R u90 Z1343 90),(R (R Z7322 u16 16) u80 80),(R u90 Z1343 90),(R u90 Z1343 90)⟩,(R u112 (R (R (R Z2484 u80 80) u110 110) u111 111) 112),Z3617,Z5036⟩⟩,⟨⟨⟨(R u8 Z154 8),(R Z5545 u87 87),(R u8 Z154 8),(R u8 Z154 8)⟩,(R u63 Z1585 63),Z2774,Z4076⟩,⟨⟨(R u107 Z558 107),Z5736,(R u107 Z558 107),(R u107 Z558 107)⟩,Z1876,Z2989,Z4520⟩,⟨⟨(R Z1067 u22 22),(R (R Z6286 u16 16) u80 80),(R Z1067 u22 22),(R Z1067 u22 22)⟩,(R u43 Z2213 43),Z3321,(R Z4958 u22 22)⟩,⟨⟨Z1392,(R (R Z7354 u16 16) u80 80),Z1392,Z1392⟩,(R u113 Z2517 113),Z3683,(R (R Z5425 u22 22) u87 87)⟩⟩,⟨⟨⟨(R u8 Z260 8),(R Z5573 u87 87),(R u8 Z260 8),(R u8 Z260 8)⟩,Z1655,(R u63 Z2804 63),Z4116⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),Z5768,(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,(R Z1964 u40 40),(R Z3073 u64 64),Z4568⟩,⟨⟨Z1146,(R Z6855 u64 64),Z1146,Z1146⟩,(R u43 Z2244 43),Z3417,Z4992⟩,⟨⟨(R u84 Z1448 84),(R (R (R Z7383 u16 16) u40 40) u80 80),(R u84 Z1448 84),(R u84 Z1448 84)⟩,(R u113 Z2557 113),Z3763,(R Z5460 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5488 u22 22),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1515 u77 77),(R Z7845 u64 64),(R Z1515 u77 77),(R Z1515 u77 77)⟩,(R u84 Z2663 84),Z3849⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u40 40),Z5678,(R (R (R u8 Z379 8) u16 16) u40 40),(R (R (R u8 Z379 8) u16 16) u40 40)⟩,Z1755,Z2875,(R Z4398 u87 87)⟩,⟨⟨(R (R Z908 u22 22) u26 26),Z5812,(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,Z2032,(R u109 Z3151 109),Z4628⟩,⟨⟨(R (R Z1251 u72 72) u87 87),(R (R Z7298 u16 16) u80 80),(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,(R u45 Z2309 45),Z3540,Z5019⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5530 u87 87),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u78 Z1561 78),(R u113 Z2720 113),Z3880⟩,⟨⟨(R u78 Z503 78),Z5711,(R u78 Z503 78),(R u78 Z503 78)⟩,Z1833,Z2952,Z4482⟩,⟨⟨(R u84 Z1029 84),Z5857,(R u84 Z1029 84),(R u84 Z1029 84)⟩,(R u109 (R u107 Z2140 107) 109),(R (R u63 (R Z3234 u47 47) 63) u64 64),Z4688⟩,⟨⟨(R u90 Z1349 90),(R (R Z7328 u16 16) u80 80),(R u90 Z1349 90),(R u90 Z1349 90)⟩,(R u49 Z2495 49),Z3649,Z5043⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z5551 u87 87),(R u84 Z187 84),(R u84 Z187 84)⟩,(R u79 Z1604 79),Z2780,Z4086⟩,⟨⟨(R Z587 u16 16),Z5750,(R Z587 u16 16),(R Z587 u16 16)⟩,Z1884,Z2993,Z4540⟩,⟨⟨(R Z1090 u87 87),(R (R Z6767 u16 16) u80 80),(R Z1090 u87 87),(R Z1090 u87 87)⟩,(R u43 Z2224 43),Z3335,(R Z4963 u22 22)⟩,⟨⟨Z1409,(R (R Z7360 u16 16) u80 80),Z1409,Z1409⟩,(R u49 Z2523 49),Z3707,(R Z5444 u22 22)⟩⟩,⟨⟨⟨(R u78 Z291 78),(R Z5582 u87 87),(R u78 Z291 78),(R u78 Z291 78)⟩,(R Z1674 u80 80),(R Z2836 u87 87),(R (R Z4316 u22 22) u87 87)⟩,⟨⟨(R u79 Z767 79),Z5775,(R u79 Z767 79),(R u79 Z767 79)⟩,(R Z1969 u40 40),Z3079,Z4580⟩,⟨⟨Z1155,(R Z6868 u64 64),Z1155,Z1155⟩,(R u43 Z2251 43),Z3436,Z4996⟩,⟨⟨(R u90 (R u84 Z1454 84) 90),(R (R (R (R Z7387 u16 16) u40 40) u64 64) u80 80),(R u90 (R u84 Z1454 84) 90),(R u90 (R u84 Z1454 84) 90)⟩,(R u49 Z2579 49),Z3793,(R Z5465 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5495 u22 22),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1523,(R u84 Z2674 84),Z3860⟩,⟨⟨Z459,Z5685,Z459,Z459⟩,Z1781,Z2880,(R Z4410 u87 87)⟩,⟨⟨(R u90 Z927 90),Z5821,(R u90 Z927 90),(R u90 Z927 90)⟩,(R Z2044 u111 111),(R Z3179 u64 64),Z4642⟩,⟨⟨(R u90 Z1281 90),(R (R Z7308 u16 16) u80 80),(R u90 Z1281 90),(R u90 Z1281 90)⟩,(R u109 Z2323 109),Z3572,Z5025⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5535 u87 87),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u78 Z1565 78),Z2736,Z3884⟩,⟨⟨(R u43 Z522 43),Z5718,(R u43 Z522 43),(R u43 Z522 43)⟩,Z1853,(R Z2971 u26 26),Z4498⟩,⟨⟨(R u84 Z1036 84),(R (R Z6234 u16 16) u80 80),(R u84 Z1036 84),(R u84 Z1036 84)⟩,Z2176,Z3301,Z4716⟩,⟨⟨(R u90 Z1356 90),(R (R (R Z7337 u16 16) u40 40) u80 80),(R u90 Z1356 90),(R u90 Z1356 90)⟩,(R u113 Z2508 113),Z3656,Z5052⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z5556 u87 87),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1626,Z2786,Z4096⟩,⟨⟨(R Z591 u16 16),Z5757,(R Z591 u16 16),(R Z591 u16 16)⟩,Z1888,(R u63 (R u43 Z3018 43) 63),Z4554⟩,⟨⟨Z1125,(R (R Z6772 u16 16) u80 80),Z1125,Z1125⟩,(R u107 Z2229 107),Z3378,(R Z4969 u87 87)⟩,⟨⟨Z1420,(R (R (R Z7364 u16 16) u40 40) u80 80),Z1420,Z1420⟩,(R u49 Z2531 49),Z3715,(R Z5448 u22 22)⟩⟩,⟨⟨⟨(R u8 Z307 8),Z5655,(R u8 Z307 8),(R u8 Z307 8)⟩,(R u49 (R u1 Z1694 1) 49),Z2840,(R Z4344 u22 22)⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),Z5784,(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,Z1988,Z3101,Z4596⟩,⟨⟨Z1164,(R Z6882 u64 64),Z1164,Z1164⟩,(R u107 Z2271 107),Z3489,Z5003⟩,⟨⟨Z1467,(R (R (R Z7396 u16 16) u64 64) u80 80),Z1467,Z1467⟩,(R u113 Z2603 113),Z3806,(R Z5470 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5478 u22 22),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1487,Z7683,Z1487,Z1487⟩,Z2628,Z3827⟩,⟨⟨(R u8 Z356 8),Z5663,(R u8 Z356 8),(R u8 Z356 8)⟩,Z1731,(R (R Z2861 u40 40) u64 64),(R Z4362 u22 22)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5796,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R (R Z2017 u40 40) u47 47),(R u63 (R u45 Z3108 45) 63),Z4610⟩,⟨⟨Z1210,(R (R Z7059 u16 16) u80 80),Z1210,Z1210⟩,(R u107 Z2276 107),Z3498,Z5009⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5521 u87 87),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u78 Z1553 78),Z2705,Z3868⟩,⟨⟨(R u78 Z492 78),Z5696,(R u78 Z492 78),(R u78 Z492 78)⟩,(R u43 Z1793 43),Z2893,(R Z4416 u87 87)⟩,⟨⟨(R u84 Z970 84),Z5833,(R u84 Z970 84),(R u84 Z970 84)⟩,(R u112 Z2086 112),Z3188,Z4664⟩,⟨⟨(R u90 Z1336 90),(R (R (R Z7319 u16 16) u64 64) u80 80),(R u90 Z1336 90),(R u90 Z1336 90)⟩,(R u112 Z2478 112),Z3614,Z5032⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5542 u87 87),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1577,Z2764,(R Z4064 u22 22)⟩,⟨⟨(R u107 Z554 107),Z5729,(R u107 Z554 107),(R u107 Z554 107)⟩,Z1864,(R u90 Z2985 90),Z4514⟩,⟨⟨(R u84 Z1041 84),(R (R (R Z6270 u16 16) u40 40) u80 80),(R u84 Z1041 84),(R u84 Z1041 84)⟩,(R Z2203 u110 110),(R u112 Z3309 112),(R Z4955 u22 22)⟩,⟨⟨Z1383,(R (R Z7345 u16 16) u80 80),Z1383,Z1383⟩,(R u113 Z2513 113),Z3675,(R (R Z5422 u22 22) u87 87)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z5566 u87 87),(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R Z1649 u16 16) u64 64),(R u63 Z2796 63),Z4110⟩,⟨⟨(R Z617 u80 80),Z5764,(R Z617 u80 80),(R Z617 u80 80)⟩,(R u109 Z1918 109),(R u107 Z3045 107),Z4562⟩,⟨⟨Z1140,(R (R Z6777 u16 16) u80 80),Z1140,Z1140⟩,(R u107 Z2240 107),Z3397,(R Z4975 u87 87)⟩,⟨⟨(R u90 Z1442 90),(R (R Z7379 u16 16) u80 80),(R u90 Z1442 90),(R u90 Z1442 90)⟩,(R u113 Z2553 113),Z3733,(R Z5455 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5484 u22 22),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1496,Z7763,Z1496,Z1496⟩,Z2645,Z3831⟩,⟨⟨(R (R u8 Z376 8) u40 40),Z5674,(R (R u8 Z376 8) u40 40),(R (R u8 Z376 8) u40 40)⟩,Z1748,Z2868,(R Z4384 u87 87)⟩,⟨⟨(R (R (R Z904 u20 20) u22 22) u26 26),Z5803,(R (R (R Z904 u20 20) u22 22) u26 26),(R (R (R Z904 u20 20) u22 22) u26 26)⟩,(R Z2022 u47 47),(R u109 Z3139 109),Z4616⟩,⟨⟨(R u84 Z1240 84),(R (R Z7065 u16 16) u80 80),(R u84 Z1240 84),(R u84 Z1240 84)⟩,(R u45 Z2300 45),Z3519,Z5015⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5526 u87 87),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u90 (R u78 Z1557 78) 90),(R u113 Z2714 113),Z3876⟩,⟨⟨(R u90 Z499 90),Z5708,(R u90 Z499 90),(R u90 Z499 90)⟩,(R u107 Z1815 107),Z2942,Z4476⟩,⟨⟨(R u84 Z1021 84),Z5847,(R u84 Z1021 84),(R u84 Z1021 84)⟩,(R u45 (R u43 Z2103 43) 45),(R Z3209 u110 110),Z4680⟩,⟨⟨(R u90 Z1345 90),(R (R Z7323 u16 16) u80 80),(R u90 Z1345 90),(R u90 Z1345 90)⟩,(R u112 (R (R (R Z2485 u80 80) u110 110) u111 111) 112),Z3619,Z5038⟩⟩,⟨⟨⟨(R u8 Z159 8),(R Z5547 u87 87),(R u8 Z159 8),(R u8 Z159 8)⟩,(R u63 Z1587 63),Z2775,Z4078⟩,⟨⟨Z565,Z5739,Z565,Z565⟩,Z1878,(R u90 Z2990 90),Z4522⟩,⟨⟨Z1068,Z6590,Z1068,Z1068⟩,(R u43 Z2214 43),Z3322,(R Z4959 u22 22)⟩,⟨⟨Z1393,(R (R (R Z7356 u16 16) u40 40) u80 80),Z1393,Z1393⟩,(R u113 Z2518 113),Z3684,(R (R Z5427 u22 22) u87 87)⟩⟩,⟨⟨⟨(R (R Z272 u14 14) u22 22),(R Z5574 u87 87),(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,Z1658,(R u63 Z2807 63),(R (R Z4313 u22 22) u87 87)⟩,⟨⟨(R (R (R u78 (R Z719 u77 77) 78) u80 80) u110 110),Z5770,(R (R (R u78 (R Z719 u77 77) 78) u80 80) u110 110),(R (R (R u78 (R Z719 u77 77) 78) u80 80) u110 110)⟩,(R Z1965 u40 40),(R Z3075 u64 64),Z4574⟩,⟨⟨Z1147,(R Z6863 u40 40),Z1147,Z1147⟩,(R u43 Z2245 43),Z3432,Z4993⟩,⟨⟨(R u90 (R u84 Z1450 84) 90),(R (R (R Z7384 u16 16) u40 40) u80 80),(R u90 (R u84 Z1450 84) 90),(R u90 (R u84 Z1450 84) 90)⟩,(R u113 Z2558 113),Z3767,(R Z5461 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5490 u22 22),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1516 u77 77),(R Z7847 u64 64),(R Z1516 u77 77),(R Z1516 u77 77)⟩,(R u84 Z2669 84),Z3854⟩,⟨⟨(R u1 Z414 1),Z5681,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1778,Z2876,(R Z4400 u87 87)⟩,⟨⟨(R u90 (R u84 Z920 84) 90),Z5814,(R u90 (R u84 Z920 84) 90),(R u90 (R u84 Z920 84) 90)⟩,Z2035,(R Z3153 u127 127),Z4636⟩,⟨⟨Z1254,(R (R (R Z7301 u16 16) u40 40) u80 80),Z1254,Z1254⟩,(R u45 Z2311 45),Z3553,Z5021⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5532 u87 87),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u90 (R u78 Z1562 78) 90),(R u113 Z2725 113),Z3881⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z5713,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,Z1837,Z2958,Z4484⟩,⟨⟨(R u84 Z1032 84),Z5858,(R u84 Z1032 84),(R u84 Z1032 84)⟩,(R u109 (R u107 Z2141 107) 109),(R (R u63 (R Z3235 u47 47) 63) u64 64),Z4710⟩,⟨⟨(R u90 Z1353 90),(R (R (R Z7331 u16 16) u64 64) u80 80),(R u90 Z1353 90),(R u90 Z1353 90)⟩,(R u49 Z2505 49),Z3652,Z5044⟩⟩,⟨⟨⟨(R Z189 u72 72),(R Z5552 u87 87),(R Z189 u72 72),(R Z189 u72 72)⟩,(R u79 Z1610 79),Z2781,Z4088⟩,⟨⟨(R Z588 u16 16),Z5753,(R Z588 u16 16),(R Z588 u16 16)⟩,Z1885,Z2999,Z4542⟩,⟨⟨(R Z1091 u87 87),(R (R Z6768 u16 16) u80 80),(R Z1091 u87 87),(R Z1091 u87 87)⟩,(R (R u43 Z2225 43) u47 47),Z3337,(R Z4964 u22 22)⟩,⟨⟨Z1410,(R (R (R Z7361 u16 16) u64 64) u80 80),Z1410,Z1410⟩,(R u49 Z2524 49),Z3708,(R Z5445 u22 22)⟩⟩,⟨⟨⟨(R u78 Z293 78),(R Z5584 u87 87),(R u78 Z293 78),(R u78 Z293 78)⟩,(R Z1677 u80 80),(R (R Z2837 u87 87) u127 127),(R Z4334 u22 22)⟩,⟨⟨(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111),Z5776,(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111)⟩,Z1973,Z3083,Z4582⟩,⟨⟨Z1158,(R (R Z6873 u40 40) u64 64),Z1158,Z1158⟩,(R u43 Z2252 43),Z3437,Z4998⟩,⟨⟨(R u90 Z1455 90),(R (R (R Z7391 u16 16) u64 64) u80 80),(R u90 Z1455 90),(R u90 Z1455 90)⟩,(R u49 Z2588 49),Z3794,(R Z5466 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5496 u22 22),(R u65 Z30 65),(R u65 Z30 65)⟩,(R (R (R Z1545 u14 14) u22 22) u26 26),Z2675,Z3861⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z5687,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,Z1782,Z2883,(R Z4412 u87 87)⟩,⟨⟨Z936,Z5824,Z936,Z936⟩,(R Z2048 u111 111),(R Z3181 u64 64),Z4644⟩,⟨⟨(R u90 Z1283 90),(R (R Z7310 u16 16) u80 80),(R u90 Z1283 90),(R u90 Z1283 90)⟩,(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u111 111),Z3575,Z5026⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5536 u87 87),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1572,Z2737,Z3885⟩,⟨⟨(R u107 (R u79 Z545 79) 107),Z5721,(R u107 (R u79 Z545 79) 107),(R u107 (R u79 Z545 79) 107)⟩,(R Z1858 u40 40),(R Z2972 u26 26),Z4500⟩,⟨⟨(R u84 Z1037 84),(R (R Z6238 u16 16) u80 80),(R u84 Z1037 84),(R u84 Z1037 84)⟩,Z2177,(R u112 Z3302 112),Z4722⟩,⟨⟨(R u90 Z1357 90),(R (R Z7339 u16 16) u80 80),(R u90 Z1357 90),(R u90 Z1357 90)⟩,(R u113 Z2509 113),Z3660,Z5054⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5557 u87 87),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1627,Z2787,Z4098⟩,⟨⟨(R Z612 u80 80),Z5758,(R Z612 u80 80),(R Z612 u80 80)⟩,Z1889,(R u107 Z3028 107),Z4555⟩,⟨⟨Z1131,(R (R (R Z6773 u16 16) u40 40) u80 80),Z1131,Z1131⟩,(R u107 Z2230 107),Z3392,(R Z4970 u87 87)⟩,⟨⟨Z1423,(R (R Z7366 u16 16) u80 80),Z1423,Z1423⟩,(R u49 Z2532 49),Z3716,(R Z5450 u22 22)⟩⟩,⟨⟨⟨(R u8 Z310 8),Z5657,(R u8 Z310 8),(R u8 Z310 8)⟩,(R u49 (R u1 Z1697 1) 49),Z2841,(R Z4346 u22 22)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5786,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R Z1990 u110 110),Z3102,Z4598⟩,⟨⟨Z1167,(R (R (R Z6926 u16 16) u40 40) u80 80),Z1167,Z1167⟩,(R u107 Z2272 107),Z3491,Z5004⟩,⟨⟨Z1468,(R (R (R Z7397 u16 16) u64 64) u80 80),Z1468,Z1468⟩,(R u113 Z2605 113),Z3811,(R Z5471 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5479 u22 22),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1488,(R Z7684 u64 64),Z1488,Z1488⟩,Z2633,Z3828⟩,⟨⟨(R u8 Z359 8),Z5664,(R u8 Z359 8),(R u8 Z359 8)⟩,Z1742,(R (R Z2864 u40 40) u64 64),(R Z4364 u22 22)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5798,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R (R Z2018 u40 40) u47 47),(R u45 Z3115 45),Z4611⟩,⟨⟨(R u8 Z1211 8),(R (R (R Z7062 u16 16) u40 40) u80 80),(R u8 Z1211 8),(R u8 Z1211 8)⟩,(R u107 Z2277 107),Z3500,Z5010⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5523 u87 87),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1554,(R u113 Z2708 113),Z3873⟩,⟨⟨(R u78 Z496 78),Z5702,(R u78 Z496 78),(R u78 Z496 78)⟩,(R u43 Z1801 43),(R u49 Z2902 49),Z4470⟩,⟨⟨(R u84 Z971 84),Z5835,(R u84 Z971 84),(R u84 Z971 84)⟩,(R u112 Z2089 112),Z3195,Z4666⟩,⟨⟨(R u90 Z1338 90),(R (R Z7320 u16 16) u80 80),(R u90 Z1338 90),(R u90 Z1338 90)⟩,(R u112 (R (R Z2482 u110 110) u111 111) 112),Z3615,Z5033⟩⟩,⟨⟨⟨Z141,(R Z5543 u87 87),Z141,Z141⟩,(R u63 Z1579 63),Z2769,(R Z4066 u87 87)⟩,⟨⟨(R u107 (R u79 Z556 79) 107),Z5730,(R u107 (R u79 Z556 79) 107),(R u107 (R u79 Z556 79) 107)⟩,Z1874,(R u90 Z2987 90),Z4516⟩,⟨⟨(R Z1063 u22 22),(R (R Z6278 u16 16) u80 80),(R Z1063 u22 22),(R Z1063 u22 22)⟩,(R Z2204 u110 110),(R u112 Z3310 112),(R Z4956 u22 22)⟩,⟨⟨Z1385,(R (R (R Z7347 u16 16) u40 40) u80 80),Z1385,Z1385⟩,(R u113 Z2514 113),Z3677,(R (R Z5423 u22 22) u87 87)⟩⟩,⟨⟨⟨Z247,(R Z5569 u87 87),Z247,Z247⟩,(R (R Z1650 u16 16) u64 64),Z2797,Z4112⟩,⟨⟨(R u45 Z637 45),Z5765,(R u45 Z637 45),(R u45 Z637 45)⟩,Z1939,(R Z3047 u127 127),Z4564⟩,⟨⟨Z1142,(R (R (R Z6778 u16 16) u64 64) u80 80),Z1142,Z1142⟩,(R (R u107 Z2241 107) u111 111),Z3399,(R Z4976 u87 87)⟩,⟨⟨(R u90 Z1443 90),(R (R Z7380 u16 16) u80 80),(R u90 Z1443 90),(R u90 Z1443 90)⟩,(R u113 Z2554 113),Z3735,(R Z5457 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5485 u22 22),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1507,(R (R Z7822 u40 40) u64 64),Z1507,Z1507⟩,(R Z2650 u20 20),Z3832⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u40 40),Z5676,(R (R (R u8 Z377 8) u16 16) u40 40),(R (R (R u8 Z377 8) u16 16) u40 40)⟩,Z1749,Z2871,(R Z4388 u87 87)⟩,⟨⟨(R (R (R Z905 u20 20) u22 22) u26 26),Z5804,(R (R (R Z905 u20 20) u22 22) u26 26),(R (R (R Z905 u20 20) u22 22) u26 26)⟩,Z2026,(R u109 Z3141 109),Z4624⟩,⟨⟨Z1242,(R (R (R Z7182 u16 16) u40 40) u80 80),Z1242,Z1242⟩,(R u45 Z2306 45),Z3521,Z5017⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5528 u87 87),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u90 Z1558 90),(R u113 Z2718 113),Z3878⟩,⟨⟨(R u90 Z501 90),Z5709,(R u90 Z501 90),(R u90 Z501 90)⟩,(R u107 Z1818 107),Z2946,Z4478⟩,⟨⟨(R u84 Z1022 84),Z5848,(R u84 Z1022 84),(R u84 Z1022 84)⟩,(R u109 (R u107 Z2129 107) 109),(R Z3210 u110 110),Z4682⟩,⟨⟨(R u90 Z1346 90),(R (R Z7324 u16 16) u80 80),(R u90 Z1346 90),(R u90 Z1346 90)⟩,(R u49 Z2490 49),Z3620,Z5039⟩⟩,⟨⟨⟨Z176,(R Z5548 u87 87),Z176,Z176⟩,(R u63 Z1590 63),Z2776,Z4080⟩,⟨⟨Z568,Z5741,Z568,Z568⟩,Z1879,(R u90 Z2991 90),Z4528⟩,⟨⟨Z1076,(R (R Z6764 u16 16) u80 80),Z1076,Z1076⟩,(R u43 Z2222 43),Z3325,(R Z4960 u22 22)⟩,⟨⟨Z1397,(R (R Z7357 u16 16) u80 80),Z1397,Z1397⟩,(R u113 Z2519 113),Z3686,(R (R Z5428 u22 22) u87 87)⟩⟩,⟨⟨⟨(R u78 Z281 78),(R Z5575 u87 87),(R u78 Z281 78),(R u78 Z281 78)⟩,Z1660,(R Z2834 u127 127),(R (R Z4314 u22 22) u87 87)⟩,⟨⟨(R (R (R u78 (R Z720 u77 77) 78) u80 80) u110 110),Z5771,(R (R (R u78 (R Z720 u77 77) 78) u80 80) u110 110),(R (R (R u78 (R Z720 u77 77) 78) u80 80) u110 110)⟩,(R Z1966 u40 40),(R Z3077 u64 64),Z4576⟩,⟨⟨Z1152,Z6864,Z1152,Z1152⟩,(R u43 Z2246 43),Z3433,Z4994⟩,⟨⟨(R u90 Z1451 90),(R (R (R Z7385 u16 16) u40 40) u80 80),(R u90 Z1451 90),(R u90 Z1451 90)⟩,(R u49 Z2576 49),Z3769,(R Z5462 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5491 u22 22),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1517 u77 77),(R Z7850 u64 64),(R Z1517 u77 77),(R Z1517 u77 77)⟩,(R u84 Z2672 84),Z3858⟩,⟨⟨(R u65 Z434 65),Z5683,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1779,Z2877,(R Z4406 u87 87)⟩,⟨⟨(R u90 (R u84 Z923 84) 90),Z5817,(R u90 (R u84 Z923 84) 90),(R u90 (R u84 Z923 84) 90)⟩,Z2038,Z3158,Z4638⟩,⟨⟨(R Z1275 u26 26),(R (R Z7303 u16 16) u80 80),(R Z1275 u26 26),(R Z1275 u26 26)⟩,(R (R u45 Z2312 45) u47 47),Z3555,Z5022⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5533 u87 87),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u90 Z1563 90),(R u113 Z2726 113),Z3882⟩,⟨⟨(R u90 Z505 90),Z5714,(R u90 Z505 90),(R u90 Z505 90)⟩,Z1840,Z2960,Z4488⟩,⟨⟨(R u84 Z1034 84),Z5860,(R u84 Z1034 84),(R u84 Z1034 84)⟩,Z2155,(R (R u63 (R Z3236 u47 47) 63) u64 64),Z4712⟩,⟨⟨(R u90 Z1354 90),(R (R Z7334 u16 16) u80 80),(R u90 Z1354 90),(R u90 Z1354 90)⟩,(R u113 Z2506 113),Z3653,Z5045⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5553 u87 87),(R u1 Z200 1),(R u1 Z200 1)⟩,(R (R Z1620 u87 87) u127 127),Z2783,Z4090⟩,⟨⟨Z589,Z5754,Z589,Z589⟩,Z1886,(R u63 (R u43 Z3005 43) 63),Z4546⟩,⟨⟨(R Z1094 u87 87),(R (R Z6769 u16 16) u80 80),(R Z1094 u87 87),(R Z1094 u87 87)⟩,(R u107 Z2226 107),Z3339,(R Z4967 u87 87)⟩,⟨⟨Z1413,(R (R Z7362 u16 16) u80 80),Z1413,Z1413⟩,(R u49 Z2526 49),Z3712,(R Z5446 u22 22)⟩⟩,⟨⟨⟨(R Z296 u72 72),Z5653,(R Z296 u72 72),(R Z296 u72 72)⟩,Z1678,(R (R Z2838 u87 87) u127 127),(R Z4336 u22 22)⟩,⟨⟨(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111),Z5777,(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111)⟩,Z1982,Z3085,Z4584⟩,⟨⟨Z1160,(R Z6877 u64 64),Z1160,Z1160⟩,(R u112 (R u107 Z2269 107) 112),Z3439,Z4999⟩,⟨⟨(R u84 Z1459 84),(R (R Z7392 u16 16) u80 80),(R u84 Z1459 84),(R u84 Z1459 84)⟩,(R u49 Z2591 49),Z3799,(R Z5467 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5503 u22 22),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u78 Z1548 78),(R u49 Z2682 49),Z3862⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z5689,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,Z1784,Z2884,(R Z4413 u87 87)⟩,⟨⟨(R Z958 u20 20),Z5825,(R Z958 u20 20),(R Z958 u20 20)⟩,(R u112 Z2077 112),(R Z3182 u64 64),Z4652⟩,⟨⟨(R u90 Z1284 90),(R (R (R Z7314 u16 16) u40 40) u80 80),(R u90 Z1284 90),(R u90 Z1284 90)⟩,(R u45 Z2334 45),Z3591,Z5027⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5538 u87 87),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1573,Z2746,Z3934⟩,⟨⟨(R u107 Z547 107),Z5722,(R u107 Z547 107),(R u107 Z547 107)⟩,(R Z1859 u40 40),(R u90 Z2976 90),Z4502⟩,⟨⟨(R u84 Z1038 84),(R (R Z6242 u16 16) u80 80),(R u84 Z1038 84),(R u84 Z1038 84)⟩,Z2178,(R u112 Z3304 112),Z4724⟩,⟨⟨(R u90 Z1358 90),(R (R Z7340 u16 16) u80 80),(R u90 Z1358 90),(R u90 Z1358 90)⟩,(R u113 Z2510 113),Z3668,(R (R Z5419 u22 22) u87 87)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z5560 u87 87),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1636,(R u63 Z2789 63),Z4100⟩,⟨⟨(R Z613 u80 80),Z5759,(R Z613 u80 80),(R Z613 u80 80)⟩,(R u45 Z1892 45),(R u107 Z3033 107),Z4556⟩,⟨⟨Z1133,(R (R Z6774 u16 16) u80 80),Z1133,Z1133⟩,(R u107 Z2232 107),Z3393,(R Z4971 u87 87)⟩,⟨⟨Z1432,(R (R (R Z7369 u16 16) u64 64) u80 80),Z1432,Z1432⟩,(R u113 Z2549 113),Z3719,(R Z5451 u22 22)⟩⟩,⟨⟨⟨(R u79 Z341 79),Z5659,(R u79 Z341 79),(R u79 Z341 79)⟩,(R u113 (R u65 Z1714 65) 113),Z2844,(R Z4348 u22 22)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5790,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R Z1991 u110 110),Z3103,Z4600⟩,⟨⟨Z1173,(R (R (R Z6931 u16 16) u64 64) u80 80),Z1173,Z1173⟩,(R u112 (R u107 Z2273 107) 112),Z3493,Z5005⟩,⟨⟨Z1471,Z7649,Z1471,Z1471⟩,(R u113 Z2616 113),Z3816,(R Z5473 u22 22)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17822 ok17822)
