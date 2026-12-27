import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s33567 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162439) (lf 936852087592583204) (lf 90117)) (node (lf 1035920284480454790) (lf 864770297587531792) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 114912455614601) (lf 7600896314765679738910) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040927463) (lf 1062972118612672548) (lf 16040927463) (lf 16040927463))) (node (node (lf 110511187370117) (lf 3416479) (lf 1044949469739221040) (lf 110511187370117)) (node (lf 103915460010125) (lf 1008889885857382424) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912858300559) (lf 113261241024556) (lf 114912858300559) (lf 114912858300559)) (node (lf 139654017663182) (lf 6125057697579801018376) (lf 139654017663182) (lf 139654017663182))) (node (node (lf 927828394321764490) (lf 10940039198) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 4362543145) (lf 9298077831044803428376) (lf 4362543145) (lf 4362543145)) (node (lf 729159) (lf 7527109350565335220276) (lf 729159) (lf 729159)) (node (lf 8523833451) (lf 882808890453426188) (lf 8523833451) (lf 8523833451))) (node (node (lf 1269787) (lf 1008913530995081268) (lf 1269787) (lf 1269787)) (node (lf 1144019871287689374) (lf 1144016568389681180) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 9224371956932425629850) (lf 9371873843126332932172) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3375377) (lf 134152364916786) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1597587) (lf 3457359) (lf 1071947978161651750) (lf 1597587)) (node (lf 31338833158153) (lf 9297870661063897497616) (lf 31338833158153) (lf 31338833158153)) (node (lf 5302231115) (lf 9298077834343338311710) (lf 5302231115) (lf 5302231115)) (node (lf 15638241481) (lf 1099000916034355242) (lf 15638241481) (lf 15638241481))) (node (node (lf 9597722763) (lf 878288798419763216) (lf 9003074055346641010738) (lf 9597722763)) (node (lf 3288670225) (lf 7379454317788934766616) (lf 3288670225) (lf 3288670225)) (node (lf 5436465229) (lf 8265069181109560524844) (lf 5436465229) (lf 5436465229)) (node (lf 1657385142991847472) (lf 1098953083654176776) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 10035389090457605734408) (lf 11275624488) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 103916399648923) (lf 918821190502694940) (lf 103916399648923) (lf 103916399648923)) (node (lf 2023635) (lf 9371900851529957670964) (lf 2023635) (lf 2023635)) (node (lf 1711436586065756268) (lf 103363622862862) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 156132597514252) (lf 918839888039215168) (lf 156132597514252) (lf 156132597514252)) (node (lf 581699) (lf 1135019264605519900) (lf 581699) (lf 581699)) (node (lf 1843297) (lf 1004417075240370184) (lf 1843297) (lf 1843297)) (node (lf 3408159) (lf 114361960628286) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13221798021) (lf 3318163) (lf 801734195918815274) (lf 13221798021)) (node (lf 127554691563656) (lf 9297969740255699828752) (lf 127554691563656) (lf 127554691563656)) (node (lf 12248998395249496195084) (lf 123156577386536) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16846250155) (lf 129756532932664) (lf 16846250155) (lf 16846250155))) (node (node (lf 80999653353768227677749252) (lf 13087473688) (lf 1099008059235991608) (lf 80999653353768227677749252)) (node (lf 1089973376418857106) (lf 105563317338136) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 5436416017) (lf 113262180548666) (lf 5436416017) (lf 5436416017)) (node (lf 16980549875) (lf 12617613324) (lf 16980549875) (lf 16980549875))) (node (node (lf 12147957907) (lf 900827139401121836) (lf 12147957907) (lf 12147957907)) (node (lf 9224227823600260169882) (lf 11543085084) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101272277) (lf 9298086856935755857978) (lf 15101272277) (lf 15101272277)) (node (lf 14093884496544365527102) (lf 104464611000356) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 303139) (lf 1144024269602144328) (lf 303139) (lf 303139)) (node (lf 117111747289221) (lf 7527028273677414498334) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892547) (lf 14966636582) (lf 1892547) (lf 1892547)) (node (lf 3195179) (lf 7674593222366639472676) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13745036271623) (lf 3285391) (lf 104457765847088) (lf 13745036271623)) (node (lf 26941055131661) (lf 9371864802941729341456) (lf 26941055131661) (lf 26941055131661)) (node (lf 121509793800333) (lf 8265006128515753967656) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104127393965) (lf 1099005867393450088) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 918828891648401540) (lf 1597468) (lf 8707908152260916215888) (lf 918828891648401540)) (node (lf 1098981675319574692) (lf 7379535382582227583000) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1008921229187940496) (lf 139651399532616) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2023667) (lf 7010528436916257636364) (lf 2023667) (lf 2023667))) (node (node (lf 188423) (lf 13691805772) (lf 188423) (lf 188423)) (node (lf 4362592315) (lf 16912449564) (lf 4362592315) (lf 4362592315)) (node (lf 1007643) (lf 8265069192104676802624) (lf 1007643) (lf 1007643)) (node (lf 2072801) (lf 127554758180906) (lf 2072801) (lf 2072801))) (node (node (lf 125905692598437) (lf 1144052856904466556) (lf 125905692598437) (lf 125905692598437)) (node (lf 13893165191) (lf 112160789856286) (lf 13893165191) (lf 13893165191)) (node (lf 15906709733) (lf 15839518828) (lf 15906709733) (lf 15906709733)) (node (lf 3391803) (lf 1098968476816900132) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1138821) (lf 3424585) (lf 7674701308757696561188) (lf 1138821)) (node (lf 31338833174565) (lf 1008885487810871312) (lf 31338833174565) (lf 31338833174565)) (node (lf 128107668906181) (lf 7379562407478526738462) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040911047) (lf 116009617195046) (lf 16040911047) (lf 16040911047))) (node (node (lf 110512261243017) (lf 3539325) (lf 1062977062656868400) (lf 110512261243017)) (node (lf 846771849111306380) (lf 6346391613663047041048) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 131405532717255) (lf 139649520484396) (lf 131405532717255) (lf 131405532717255)) (node (lf 7449976913) (lf 846766899026231304) (lf 7449976913) (lf 7449976913))) (node (node (lf 9346855575561) (lf 837759151492251678) (lf 9346855575561) (lf 9346855575561)) (node (lf 35737953542169) (lf 8265096191712208519192) (lf 35737953542169) (lf 35737953542169)) (node (lf 974931) (lf 7600923348458071916596) (lf 974931) (lf 974931)) (node (lf 16980599019) (lf 1071960074803331084) (lf 16980599019) (lf 16980599019))) (node (node (lf 3959660571) (lf 878307492936286266) (lf 3959660571) (lf 3959660571)) (node (lf 1581121) (lf 954868679756480540) (lf 1581121) (lf 1581121)) (node (lf 14832804045) (lf 9372081009808703979598) (lf 14832804045) (lf 14832804045)) (node (lf 3522833) (lf 15570108472) (lf 3522833) (lf 3522833)))) (node (node (node (lf 2483134469) (lf 3424597) (lf 1044926379994841126) (lf 2483134469)) (node (lf 57728186064937) (lf 98965710602256) (lf 57728186064937) (lf 57728186064937)) (node (lf 13893214411) (lf 8265096195010743402526) (lf 13893214411) (lf 13893214411)) (node (lf 1925227) (lf 14161510448) (lf 1925227) (lf 1925227))) (node (node (lf 10403045515) (lf 837759150552727568) (lf 129754989428792) (lf 10403045515)) (node (lf 3959857203) (lf 9297915701458217795608) (lf 3959857203) (lf 3959857203)) (node (lf 44535523123217) (lf 102266661453876) (lf 44535523123217) (lf 44535523123217)) (node (lf 16846332147) (lf 1071960074534895624) (lf 16846332147) (lf 16846332147))) (node (node (lf 114908697043081) (lf 918841537642201128) (lf 114908697043081) (lf 114908697043081)) (node (lf 105015911276715) (lf 1134993975837704220) (lf 105015911276715) (lf 105015911276715)) (node (lf 1826967) (lf 7379562422871689527354) (lf 1826967) (lf 1826967)) (node (lf 16980598973) (lf 882808890587643918) (lf 16980598973) (lf 16980598973))) (node (node (lf 10551960982613777399830) (lf 927847081589628992) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1663171) (lf 1135020364117164060) (lf 1663171) (lf 1663171)) (node (lf 193520556818512) (lf 1004392886252634124) (lf 193520556818512) (lf 193520556818512)) (node (lf 3522847) (lf 127557308317776) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4764803079) (lf 3473761) (lf 936852087995236394) (lf 4764803079)) (node (lf 10994736881380117200906) (lf 9371783738148436525072) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 130306155323595) (lf 7527082322370501181480) (lf 130306155323595) (lf 130306155323595)) (node (lf 8389501035) (lf 122608298721342) (lf 8389501035) (lf 8389501035))) (node (node (lf 81000834017453136398098436) (lf 954870333587488792) (lf 1071961177536184382) (lf 81000834017453136398098436)) (node (lf 64324987412517) (lf 116558433779736) (lf 64324987412517) (lf 64324987412517)) (node (lf 114912858316945) (lf 139650460008506) (lf 114912858316945) (lf 114912858316945)) (node (lf 16980549845) (lf 134149814779916) (lf 16980549845) (lf 16980549845))) (node (node (lf 14295441541) (lf 1144021519279570988) (lf 14295441541) (lf 14295441541)) (node (lf 103916399665325) (lf 927836086473162780) (lf 103916399665325) (lf 103916399665325)) (node (lf 15101272265) (lf 9372080998813587701818) (lf 15101272265) (lf 15101272265)) (node (lf 17114816703) (lf 129753378816036) (lf 17114816703) (lf 17114816703))) (node (node (lf 1351843) (lf 1144027565989544014) (lf 1351843) (lf 1351843)) (node (lf 8412670172895966150788) (lf 9371702681051725103134) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925283) (lf 1826864) (lf 1925283) (lf 1925283)) (node (lf 3457325) (lf 765702100364902436) (lf 3457325) (lf 3457325)))) (node (node (node (lf 40134926016521) (lf 3482023) (lf 130849266139184) (lf 40134926016521)) (node (lf 59926403964941) (lf 9371954874934276915216) (lf 59926403964941) (lf 59926403964941)) (node (lf 8117504253868195217548) (lf 9298077839840896450600) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1135037413930401964) (lf 630578717843881992) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 43432789794823) (lf 109964249595932) (lf 43432789794823) (lf 43432789794823)) (node (lf 4228325415) (lf 8264979098121896673304) (lf 4228325415) (lf 4228325415)) (node (lf 1990867) (lf 138552156323916) (lf 1990867) (lf 1990867)) (node (lf 17114783975) (lf 103363488645132) (lf 17114783975) (lf 17114783975))) (node (node (lf 10671546515) (lf 15033172003) (lf 10671546515) (lf 10671546515)) (node (lf 8523358271) (lf 900818886352863260) (lf 8523358271) (lf 8523358271)) (node (lf 1810635) (lf 9298113881832055013440) (lf 1810635) (lf 1810635)) (node (lf 139654889996480) (lf 1540144) (lf 139654889996480) (lf 139654889996480))) (node (node (lf 125906229502117) (lf 83572547584016) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535120453701) (lf 138549069316126) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443613413) (lf 1004393987374891044) (lf 16443613413) (lf 16443613413)) (node (lf 3375425) (lf 8707664933691781955620) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1138823) (lf 3375437) (lf 9002947946860493013028) (lf 1138823)) (node (lf 26940786663433) (lf 86871082516496) (lf 26940786663433) (lf 26940786663433)) (node (lf 128107132035209) (lf 8265006123018195828766) (lf 128107132035209) (lf 128107132035209)) (node (lf 1908841) (lf 122608164323366) (lf 1908841) (lf 1908841))) (node (node (lf 7379454317793767399558) (lf 3441023) (lf 855781789896474674) (lf 7379454317793767399558)) (node (lf 8707709974640019669132) (lf 7084261376612771282968) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8781650092566125297862) (lf 9297969755648862617644) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7449747505) (lf 8560036922513145774088) (lf 7449747505) (lf 7449747505))) (node (node (lf 44531361898505) (lf 900827138461597726) (lf 44531361898505) (lf 44531361898505)) (node (lf 11585104751532957909018) (lf 9372080980121890029592) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 974871) (lf 9371846808334429126708) (lf 974871) (lf 974871)) (node (lf 17114816699) (lf 90169483231246) (lf 17114816699) (lf 17114816699))) (node (node (lf 10671579275) (lf 1008908582051905594) (lf 10671579275) (lf 10671579275)) (node (lf 175926223028280) (lf 918844280247222300) (lf 175926223028280) (lf 175926223028280)) (node (lf 794719) (lf 9372081019704308629600) (lf 794719) (lf 794719)) (node (lf 3522841) (lf 12752224318) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1122437) (lf 3408215) (lf 8781505954281794551846) (lf 1122437)) (node (lf 128104447402149) (lf 112159850332176) (lf 128104447402149) (lf 128104447402149)) (node (lf 13893197963) (lf 94569274638376) (lf 13893197963) (lf 13893197963)) (node (lf 7181262891) (lf 116010422566962) (lf 7181262891) (lf 7181262891))) (node (node (lf 13624500363) (lf 1008913528579162128) (lf 1071961172301299768) (lf 13624500363)) (node (lf 92487031319405306755432466) (lf 7527046284777389129752) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 53331750395977) (lf 113261777895476) (lf 53331750395977) (lf 53331750395977)) (node (lf 2007157) (lf 846754804666581004) (lf 2007157) (lf 2007157))) (node (node (lf 114358941237384) (lf 1134999476013858856) (lf 114358941237384) (lf 114358941237384)) (node (lf 138001528610987) (lf 864783491727163420) (lf 138001528610987) (lf 138001528610987)) (node (lf 9076798002143725928598) (lf 9298023806540972556346) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16980484317) (lf 8781587005880947834894) (lf 16980484317) (lf 16980484317))) (node (node (lf 87421577519247) (lf 1135012670153392192) (lf 87421577519247) (lf 87421577519247)) (node (lf 97926681115941660810297348) (lf 1135030259721961500) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 106994141370981130044981282) (lf 1004392886386851854) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3309861) (lf 129757942218856) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11208302727) (lf 3162467) (lf 8560145027595900534826) (lf 11208302727)) (node (lf 129205167022219) (lf 8265006115321614434320) (lf 129205167022219) (lf 129205167022219)) (node (lf 130305886871693) (lf 9371756729744811786280) (lf 130305886871693) (lf 130305886871693)) (node (lf 7315497005) (lf 127558315638888) (lf 7315497005) (lf 7315497005))) (node (node (lf 95117487743109) (lf 1144021517937393688) (lf 1071971073140834384) (lf 95117487743109)) (node (lf 134702859460787) (lf 6862999526919656341528) (lf 134702859460787) (lf 134702859460787)) (node (lf 123709085556937) (lf 116561118134336) (lf 123709085556937) (lf 123709085556937)) (node (lf 16443416757) (lf 846766899294666764) (lf 16443416757) (lf 16443416757))) (node (node (lf 116558434287748) (lf 13087752250) (lf 116558434287748) (lf 116558434287748)) (node (lf 139101174472885) (lf 12080021532) (lf 139101174472885) (lf 139101174472885)) (node (lf 14564270233) (lf 8265042170506912530496) (lf 14564270233) (lf 14564270233)) (node (lf 140204310388927) (lf 11140530214) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1351717) (lf 1135023667417153620) (lf 1351717) (lf 1351717)) (node (lf 4899528711) (lf 7600833264370896437278) (lf 4899528711) (lf 4899528711)) (node (lf 8929278100447367282850) (lf 1540179) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359031) (lf 9002776810074652622884) (lf 3359031) (lf 3359031)))) (node (node (node (lf 110510650499207) (lf 3277173) (lf 127555966140464) (lf 110510650499207)) (node (lf 59926403915789) (lf 10200776728) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707854109071898083468) (lf 9298167911833444024360) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8523735143) (lf 846754804398145544) (lf 8523735143) (lf 8523735143))) (node (node (lf 87420906365063) (lf 116561319460892) (lf 87420906365063) (lf 87420906365063)) (node (lf 7986421799) (lf 7527136356769936703512) (lf 7986421799) (lf 7986421799)) (node (lf 1531287650886656082) (lf 138552290541646) (lf 1531287650886656082) (lf 1531287650886656082)) (node (lf 2007257) (lf 801717703244398604) (lf 2007257) (lf 2007257))) (node (node (lf 1261038683667218440) (lf 16912769148) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 69823216705567) (lf 1135006070465789980) (lf 69823216705567) (lf 69823216705567)) (node (lf 2056415) (lf 8265060189303468556360) (lf 2056415) (lf 2056415)) (node (lf 3326211) (lf 15570108464) (lf 3326211) (lf 3326211))) (node (node (lf 8412526037914533249156) (lf 9297843639466133225488) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 57729259970569) (lf 7527082316872943042590) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443547813) (lf 1004400584444756004) (lf 16443547813) (lf 16443547813)) (node (lf 3506497) (lf 855774093315080228) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1204363) (lf 3490125) (lf 103365233475622) (lf 1204363)) (node (lf 57727112241161) (lf 7379409277394614468624) (lf 57727112241161) (lf 57727112241161)) (node (lf 8560262138234951729288) (lf 9298059819944828796958) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7047028777) (lf 122608164356138) (lf 7047028777) (lf 7047028777))) (node (node (lf 2885787659) (lf 1597475) (lf 1071954575231483954) (lf 2885787659)) (node (lf 4362477613) (lf 9371657641756916432920) (lf 4362477613) (lf 4362477613)) (node (lf 8781650092016033906830) (lf 7600959372857044434988) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7047094321) (lf 1071931485487235080) (lf 7047094321) (lf 7047094321))) (node (node (lf 44533509398541) (lf 1134996726899245086) (lf 44533509398541) (lf 44533509398541)) (node (lf 105016045559979) (lf 810734797835190300) (lf 105016045559979) (lf 105016045559979)) (node (lf 1777863) (lf 9371864822732938641460) (lf 1777863) (lf 1777863)) (node (lf 2072701) (lf 114358739402766) (lf 2072701) (lf 2072701))) (node (node (lf 837756402512576650) (lf 1144021520219095098) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12953575613) (lf 1135017065582231580) (lf 12953575613) (lf 12953575613)) (node (lf 1843423) (lf 122604673695752) (lf 1843423) (lf 1843423)) (node (lf 3473693) (lf 15839232108) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11074117765) (lf 3359067) (lf 103365501911082) (lf 11074117765)) (node (lf 127554691580068) (lf 139647641436176) (lf 127554691580068) (lf 127554691580068)) (node (lf 42336231399437) (lf 109962437656616) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906726059) (lf 1099000916571226162) (lf 15906726059) (lf 15906726059))) (node (node (lf 24740957921293) (lf 107212584484888) (lf 1062963868517138488) (lf 24740957921293)) (node (lf 837768498751226002) (lf 9297933715856727310360) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 53331750395921) (lf 139650057355316) (lf 53331750395921) (lf 53331750395921)) (node (lf 68727329300533) (lf 93467883945996) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1269907) (lf 13087637548) (lf 1269907) (lf 1269907)) (node (lf 9224227824150620029098) (lf 954855485616750620) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 5973385241) (lf 9371846811632964010042) (lf 5973385241) (lf 5973385241)) (node (lf 9335178535360133824700) (lf 11006246948) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 999903581552459926) (lf 954873085252239432) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 112713432342661) (lf 6641584558137745408030) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876163) (lf 1062972117136277518) (lf 1876163) (lf 1876163)) (node (lf 3227943) (lf 747687701318516772) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13355835527) (lf 3457383) (lf 855781789896425520) (lf 13355835527)) (node (lf 8633913990596238000266) (lf 8265042144118633463824) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 130306960662733) (lf 9371783751342576058408) (lf 130306960662733) (lf 130306960662733)) (node (lf 130307900154029) (lf 1004417078864248894) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 774698310208405636) (lf 94568939094044) (lf 7674728344649111994430) (lf 774698310208405636)) (node (lf 12685058213) (lf 8264952076524132401176) (lf 12685058213) (lf 12685058213)) (node (lf 1008921229322191048) (lf 112163608428616) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 9298262528114529304756) (lf 9002749775282748817420) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1237015) (lf 13087801408) (lf 1237015) (lf 1237015)) (node (lf 1135012671898730668) (lf 13690830876) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 1007699) (lf 8265060184905422045248) (lf 1007699) (lf 1007699)) (node (lf 17114833089) (lf 130853024677926) (lf 17114833089) (lf 17114833089))) (node (node (lf 88255274378863047984037892) (lf 1135030264486920288) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13893181639) (lf 98966650126366) (lf 13893181639) (lf 13893181639)) (node (lf 7315693605) (lf 14966882372) (lf 7315693605) (lf 7315693605)) (node (lf 3522871) (lf 855774093315014692) (lf 3522871) (lf 3522871)))) (node (node (node (lf 84122371432581) (lf 3187075) (lf 936853181466918960) (lf 84122371432581)) (node (lf 130303739125925) (lf 900803493189877784) (lf 130303739125925) (lf 130303739125925)) (node (lf 100949364644900102929465358) (lf 102266124582956) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140203773452495) (lf 12617580552) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 113810124955783) (lf 139648916504604) (lf 113810124955783) (lf 113810124955783)) (node (lf 11437512784544167936022) (lf 9371810764144247308312) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 16443482325) (lf 139652204838996) (lf 16443482325) (lf 16443482325)) (node (lf 8523849851) (lf 103363488710668) (lf 8523849851) (lf 8523849851))) (node (node (lf 1261056277933662216) (lf 17047249022) (lf 1261056277933662216) (lf 1261056277933662216)) (node (lf 140200686117023) (lf 918836583665713180) (lf 140200686117023) (lf 140200686117023)) (node (lf 1728667) (lf 9371900862525073948744) (lf 1728667) (lf 1728667)) (node (lf 3211529) (lf 11945836594) (lf 3211529) (lf 3211529))) (node (node (lf 127004935774343) (lf 774698303697944592) (lf 127004935774343) (lf 127004935774343)) (node (lf 99135754527527676485877768) (lf 9371756724247253647390) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7449927751) (lf 122608164306980) (lf 7449927751) (lf 7449927751)) (node (lf 3227973) (lf 1062939679261130788) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 90119) (lf 3293511) (lf 1044938478649671716) (lf 90119)) (node (lf 126455045701766) (lf 900799095143366672) (lf 126455045701766) (lf 126455045701766)) (node (lf 128106595147913) (lf 8264979101420431556638) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577798375) (lf 1071979317867429924) (lf 16577798375) (lf 16577798375))) (node (node (lf 92919001391241) (lf 3441021) (lf 1062963868517138480) (lf 92919001391241)) (node (lf 130304812884133) (lf 1134990677302804504) (lf 130304812884133) (lf 130304812884133)) (node (lf 131405666967751) (lf 116559775957036) (lf 131405666967751) (lf 131405666967751)) (node (lf 139654017630414) (lf 738665108900970504) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 927828394321764486) (lf 13087522846) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 4362543129) (lf 9371864807339775852568) (lf 4362543129) (lf 4362543129)) (node (lf 974937) (lf 8264979113515059462196) (lf 974937) (lf 974937)) (node (lf 8523833403) (lf 936852085981970444) (lf 8523833403) (lf 8523833403))) (node (node (lf 2080612379) (lf 1144013272338382900) (lf 2080612379) (lf 2080612379)) (node (lf 1144019871287689374) (lf 900825483422728220) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 15101305045) (lf 9298167931624653324364) (lf 15101305045) (lf 15101305045)) (node (lf 3408145) (lf 1540152) (lf 3408145) (lf 3408145)))) (node (node (node (lf 7158066364012550996100) (lf 3539279) (lf 801731996895559718) (lf 7158066364012550996100)) (node (lf 57728185999397) (lf 9371657637358869921808) (lf 57728185999397) (lf 57728185999397)) (node (lf 7181279307) (lf 9371864810638310735902) (lf 7181279307) (lf 7181279307)) (node (lf 15638241449) (lf 116010422517808) (lf 15638241449) (lf 15638241449))) (node (node (lf 10403029131) (lf 9663963152) (lf 104466221613112) (lf 10403029131)) (node (lf 4362477585) (lf 7600815246673852039192) (lf 4362477585) (lf 4362477585)) (node (lf 44535523155985) (lf 9371900847131911159852) (lf 44535523155985) (lf 44535523155985)) (node (lf 1657384043480219696) (lf 855787292420718600) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 79724190736521) (lf 13087604776) (lf 79724190736521) (lf 79724190736521)) (node (lf 138001394393267) (lf 927828389891653660) (lf 138001394393267) (lf 138001394393267)) (node (lf 1728663) (lf 9298167918430513791028) (lf 1728663) (lf 1728663)) (node (lf 208915598835820) (lf 936826793187737614) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 19059154956) (lf 918841539252813888) (lf 19059154956) (lf 19059154956)) (node (lf 614467) (lf 1144026463994478620) (lf 614467) (lf 614467)) (node (lf 1585320401457315920) (lf 1044957718224109576) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3440927) (lf 129755123646526) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1105927) (lf 3375457) (lf 9002812842170206535722) (lf 1105927)) (node (lf 1400875) (lf 9371756716550672252944) (lf 1400875) (lf 1400875)) (node (lf 12249124497688531386380) (lf 138549740404776) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 15772246187) (lf 129757338239032) (lf 15772246187) (lf 15772246187))) (node (node (lf 81000833945388945089052676) (lf 878307490654584856) (lf 1099009158747635768) (lf 81000833945388945089052676)) (node (lf 1482805) (lf 109961363914776) (lf 1482805) (lf 1482805)) (node (lf 6510223377) (lf 116560715481146) (lf 6510223377) (lf 6510223377)) (node (lf 16443662549) (lf 104463000387596) (lf 16443662549) (lf 16443662549))) (node (node (lf 14295441555) (lf 1008900885470511148) (lf 14295441555) (lf 14295441555)) (node (lf 106115557187765) (lf 810742494416699420) (lf 106115557187765) (lf 106115557187765)) (node (lf 14564368585) (lf 8265096210403906191418) (lf 14564368585) (lf 14564368585)) (node (lf 14093884494345342271550) (lf 107763145932836) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 319523) (lf 1008918479804039244) (lf 319523) (lf 319523)) (node (lf 7822338331541218279556) (lf 7822176178857304195102) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892515) (lf 14161362986) (lf 1892515) (lf 1892515)) (node (lf 3244331) (lf 8560036937906308562980) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13745036271621) (lf 3375473) (lf 114354578456624) (lf 13745036271621)) (node (lf 59926672416811) (lf 8265069165716397735952) (lf 59926672416811) (lf 59926672416811)) (node (lf 130305886822541) (lf 9298023796645367906344) (lf 130305886822541) (lf 130305886822541)) (node (lf 1135037413930598604) (lf 1099008066416705644) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 1171471) (lf 107214463729692) (lf 8781695128555888640080) (lf 1171471)) (node (lf 4228325427) (lf 7527109335172172431384) (lf 4228325427) (lf 4228325427)) (node (lf 696403) (lf 113263388508236) (lf 696403) (lf 696403)) (node (lf 2089207) (lf 8707628891700623392780) (lf 2089207) (lf 2089207))) (node (node (lf 10268893331) (lf 13825761358) (lf 10268893331) (lf 10268893331)) (node (lf 35738356244511) (lf 17046683676) (lf 35738356244511) (lf 35738356244511)) (node (lf 12765696389844098957338) (lf 9298086860234290741312) (lf 12765696389844098957338) (lf 12765696389844098957338)) (node (lf 2072769) (lf 129753781469226) (lf 2072769) (lf 2072769))) (node (node (lf 99517145063557) (lf 684626310076760080) (lf 99517145063557) (lf 99517145063557)) (node (lf 15503777927) (lf 113260301500446) (lf 15503777927) (lf 15503777927)) (node (lf 16443580645) (lf 15972810835) (lf 16443580645) (lf 16443580645)) (node (lf 3506491) (lf 801730897383931940) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1204357) (lf 3490121) (lf 8560145024297365651492) (lf 1204357)) (node (lf 22542605918217) (lf 1134986279256293392) (lf 22542605918217) (lf 22542605918217)) (node (lf 119310502109321) (lf 7527136360068471586846) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040911015) (lf 122606686961702) (lf 16040911015) (lf 16040911015))) (node (node (lf 7379382255801213173892) (lf 3359103) (lf 1071984262045827120) (lf 7379382255801213173892)) (node (lf 1062952877763674276) (lf 86871619387416) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 113813078204559) (lf 6862999537914772619308) (lf 113813078204559) (lf 113813078204559)) (node (lf 7449976881) (lf 8560027915313891016712) (lf 7449976881) (lf 7449976881))) (node (node (lf 26939175854093) (lf 878304192522305566) (lf 26939175854093) (lf 26939175854093)) (node (lf 35737953443865) (lf 9298113859841822457880) (lf 35737953443865) (lf 35737953443865)) (node (lf 778263) (lf 9298023803242437673012) (lf 778263) (lf 778263)) (node (lf 16980598971) (lf 7674701295563557027852) (lf 16980598971) (lf 16980598971))) (node (node (lf 2080595987) (lf 918836589504331834) (lf 2080595987) (lf 2080595987)) (node (lf 35738356228145) (lf 1008911876090232860) (lf 35738356228145) (lf 35738356228145)) (node (lf 16980353237) (lf 9298167936022699835476) (lf 16980353237) (lf 16980353237)) (node (lf 3375385) (lf 15838576696) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4630618117) (lf 3473749) (lf 1062940778772758566) (lf 4630618117)) (node (lf 57727649128457) (lf 102264245534736) (lf 57727649128457) (lf 57727649128457)) (node (lf 15772262603) (lf 9371900839435329765406) (lf 15772262603) (lf 15772262603)) (node (lf 7315742795) (lf 14966816816) (lf 7315742795) (lf 7315742795))) (node (node (lf 11476787339) (lf 878304191582781456) (lf 130854501072952) (lf 11476787339)) (node (lf 7717953587) (lf 94568200896536) (lf 7717953587) (lf 7717953587)) (node (lf 6510223439) (lf 105565196386356) (lf 6510223439) (lf 6510223439)) (node (lf 16443662515) (lf 78074720927756) (lf 16443662515) (lf 16443662515))) (node (node (lf 79724123619464) (lf 954855490918711336) (lf 79724123619464) (lf 79724123619464)) (node (lf 105015911276699) (lf 1144001175226662940) (lf 105015911276699) (lf 105015911276699)) (node (lf 2023623) (lf 7527136375461634375738) (lf 2023623) (lf 2023623)) (node (lf 139105067245757) (lf 1098981672701820942) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10551960982613777399822) (lf 954868685058244672) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1613893) (lf 1144027563506122780) (lf 1613893) (lf 1613893)) (node (lf 15101305041) (lf 116011094343692) (lf 15101305041) (lf 15101305041)) (node (lf 3178789) (lf 129756331606096) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2617368583) (lf 3490145) (lf 1044938479052324906) (lf 2617368583)) (node (lf 102815948431499) (lf 7379562399781945344016) (lf 102815948431499) (lf 102815948431499)) (node (lf 114912724082829) (lf 7822230227550390878248) (lf 114912724082829) (lf 114912724082829)) (node (lf 8389501029) (lf 116011631607876) (lf 8389501029) (lf 8389501029))) (node (node (lf 95117487743115) (lf 1008913529116033048) (lf 1071964476071067716) (lf 95117487743115)) (node (lf 64325255864357) (lf 123155503644696) (lf 64325255864357) (lf 64325255864357)) (node (lf 123709085573321) (lf 109964048269376) (lf 123709085573321) (lf 123709085573321)) (node (lf 16980549813) (lf 6272631652368769122316) (lf 16980549813) (lf 16980549813))) (node (node (lf 14295670937) (lf 12080930868) (lf 14295670937) (lf 14295670937)) (node (lf 139100906021045) (lf 1008900880973791260) (lf 139100906021045) (lf 139100906021045)) (node (lf 1843417) (lf 7527172407557188288576) (lf 1843417) (lf 1843417)) (node (lf 17114783983) (lf 130852890460196) (lf 17114783983) (lf 17114783983))) (node (node (lf 1368227) (lf 1008922875703066708) (lf 1368227) (lf 1368227)) (node (lf 1630279) (lf 94568603549726) (lf 1630279) (lf 1630279)) (node (lf 1990851) (lf 14966734898) (lf 1990851) (lf 1990851)) (node (lf 3211569) (lf 846770199440212004) (lf 3211569) (lf 3211569)))) (node (node (node (lf 79791760605864921497911300) (lf 3506545) (lf 134148203675696) (lf 79791760605864921497911300)) (node (lf 26941055082509) (lf 9372080975723843518480) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707800064226900869260) (lf 9371864816135868874792) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1135037413527748780) (lf 78074452492296) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 9961593089371192508422) (lf 112161125400604) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 4228325399) (lf 9297996766251510611992) (lf 4228325399) (lf 4228325399)) (node (lf 1728659) (lf 139651667968076) (lf 1728659) (lf 1728659)) (node (lf 2023669) (lf 855760899175481356) (lf 2023669) (lf 2023669))) (node (node (lf 10671546503) (lf 15033720928) (lf 10671546503) (lf 10671546503)) (node (lf 69823350956063) (lf 918833285130780700) (lf 69823350956063) (lf 69823350956063)) (node (lf 2056413) (lf 9371900858127027437632) (lf 2056413) (lf 2056413)) (node (lf 3227907) (lf 12751192112) (lf 3227907) (lf 3227907))) (node (node (lf 6641602578041397330052) (lf 6641512492847125954576) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 40136939708425) (lf 139648580960286) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676933) (lf 1004396186398179364) (lf 15906676933) (lf 15906676933)) (node (lf 3408193) (lf 8781451909986754379812) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1204359) (lf 3391821) (lf 9003074047650059616292) (lf 1204359)) (node (lf 57727649128487) (lf 6641539514444890226704) (lf 57727649128487) (lf 57727649128487)) (node (lf 8560262142083443769540) (lf 9298023791147809767454) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7047274569) (lf 1004407181648838694) (lf 7047274569) (lf 7047274569))) (node (node (lf 7379454317793767399556) (lf 3473791) (lf 882803388063350834) (lf 7379454317793767399556)) (node (lf 1062952877763625100) (lf 7379409281792660979736) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8191291231262545068174) (lf 9371756731943835041836) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7315726417) (lf 74770549178376) (lf 7315726417) (lf 7315726417))) (node (node (lf 44533509398543) (lf 918841536971112478) (lf 44533509398543) (lf 44533509398543)) (node (lf 11585104751532957843482) (lf 756691601501437980) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 103367511432038938879508502) (lf 7600977391653600460852) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16846315707) (lf 91268994875406) (lf 16846315707) (lf 16846315707))) (node (node (lf 12550660251) (lf 1008913531397734458) (lf 12550660251) (lf 12550660251)) (node (lf 175926223028272) (lf 927851479636181020) (lf 175926223028272) (lf 175926223028272)) (node (lf 778319) (lf 9127485448) (lf 778319) (lf 778319)) (node (lf 3375389) (lf 13154877508) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11074084997) (lf 3424599) (lf 8560226090190170095654) (lf 11074084997)) (node (lf 128104447402121) (lf 116557896908816) (lf 128104447402121) (lf 128104447402121)) (node (lf 15772246155) (lf 98967321215016) (lf 15772246155) (lf 15772246155)) (node (lf 16040960235) (lf 122607492333618) (lf 16040960235) (lf 16040960235))) (node (node (lf 7453250302387237781643) (lf 1135014318145765392) (lf 1098982770468175928) (lf 7453250302387237781643)) (node (lf 133603213615283) (lf 7600833261072361553944) (lf 133603213615283) (lf 133603213615283)) (node (lf 5436448841) (lf 116560312827956) (lf 5436448841) (lf 5436448841)) (node (lf 68727329415253) (lf 7674485122781442850828) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 114358941221000) (lf 1135014319756378152) (lf 114358941221000) (lf 114358941221000)) (node (lf 102816351084699) (lf 900812289282998300) (lf 102816351084699) (lf 102816351084699)) (node (lf 1777753) (lf 9371810782835944980538) (lf 1777753) (lf 1777753)) (node (lf 16980484285) (lf 8781695092272004923406) (lf 16980484285) (lf 16980484285))) (node (node (lf 105014032031887) (lf 1135014321366990912) (lf 105014032031887) (lf 105014032031887)) (node (lf 97926681115943859833552900) (lf 1144037459110920220) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892581) (lf 122608164126734) (lf 1892581) (lf 1892581)) (node (lf 3326245) (lf 130857453863016) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13355786375) (lf 3228003) (lf 8781505956480817807402) (lf 13355786375)) (node (lf 837764100167843978) (lf 9298023783451228373008) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 121510062301381) (lf 7084387486198430908456) (lf 121510062301381) (lf 121510062301381)) (node (lf 68726792233005) (lf 129756533588076) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 112709673787525) (lf 107212987154460) (lf 1062977068025610344) (lf 112709673787525)) (node (lf 12148170917) (lf 7084360455804573614104) (lf 12148170917) (lf 12148170917)) (node (lf 114912724066449) (lf 123158187999296) (lf 114912724066449) (lf 114912724066449)) (node (lf 139104664461525) (lf 7010501415318493364236) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 116560313385106) (lf 12885426211) (lf 116560313385106) (lf 116560313385106)) (node (lf 139100905971885) (lf 12482723868) (lf 139100905971885) (lf 139100905971885)) (node (lf 1777817) (lf 9298059838636526469184) (lf 1777817) (lf 1777817)) (node (lf 9408965512754617893054) (lf 12617826342) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 29140078370853) (lf 1144030864524427348) (lf 29140078370853) (lf 29140078370853)) (node (lf 6912860231) (lf 8264916051025648255006) (lf 6912860231) (lf 6912860231)) (node (lf 7047258181) (lf 1728700) (lf 7047258181) (lf 7047258181)) (node (lf 3408183) (lf 801730896981262372) (lf 3408183) (lf 3408183)))) (node (node (node (lf 92919001325703) (lf 3342709) (lf 129754989428784) (lf 92919001325703)) (node (lf 11068532859376786243596) (lf 810731499300290584) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1695823) (lf 9371954888128416448552) (lf 1695823) (lf 1695823)) (node (lf 8523735119) (lf 8781289765007005958152) (lf 8523735119) (lf 8523735119))) (node (node (lf 113809185431687) (lf 123158389325852) (lf 113809185431687) (lf 113809185431687)) (node (lf 4228276263) (lf 7600923333064909127704) (lf 4228276263) (lf 4228276263)) (node (lf 1531287650685304900) (lf 139651802185806) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 1908953) (lf 846774595876175884) (lf 1908953) (lf 1908953))) (node (node (lf 1261056275853262856) (lf 16913031292) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 8523341855) (lf 1144013269854748700) (lf 8523341855) (lf 8523341855)) (node (lf 1826971) (lf 9371864833728054919240) (lf 1826971) (lf 1826971)) (node (lf 3350935) (lf 15838576688) (lf 3350935) (lf 3350935))) (node (node (lf 8412526040113556504708) (lf 9371630615761105649680) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 99135754527527676485877828) (lf 7822230222052832739358) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15369543845) (lf 116009483042852) (lf 15369543845) (lf 15369543845)) (node (lf 3522881) (lf 882795691481956388) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1335435) (lf 3359055) (lf 936839987327270950) (lf 1335435)) (node (lf 31339370061861) (lf 7526983229984559317008) (lf 31339370061861) (lf 31339370061861)) (node (lf 8560262142083443769480) (lf 9371846796239801221150) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 13282128667113555558440) (lf 1004410480452206634) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 2885804043) (lf 878285499884830736) (lf 1071960077353467954) (lf 2885804043)) (node (lf 3288702993) (lf 92369177608216) (lf 3288702993) (lf 3288702993)) (node (lf 1712209) (lf 9371846803936382615596) (lf 1712209) (lf 1712209)) (node (lf 1657385143260479568) (lf 103363220275208) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 44533509398537) (lf 1135014319085289502) (lf 44533509398537) (lf 44533509398537)) (node (lf 105016045559963) (lf 837756396002066460) (lf 105016045559963) (lf 105016045559963)) (node (lf 2023641) (lf 9298086853637220974644) (lf 2023641) (lf 2023641)) (node (lf 1711436586065756268) (lf 129751902421006) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 156132597514252) (lf 900825489529700416) (lf 156132597514252) (lf 156132597514252)) (node (lf 12953567420) (lf 1144024264971190300) (lf 12953567420) (lf 12953567420)) (node (lf 1827023) (lf 122604673761288) (lf 1827023) (lf 1827023)) (node (lf 3490077) (lf 15973449838) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221601413) (lf 3391835) (lf 855777391849898026) (lf 13221601413)) (node (lf 1044928033423917192) (lf 6862999522521609830416) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 44535388872717) (lf 112161460944936) (lf 44535388872717) (lf 44535388872717)) (node (lf 16846282987) (lf 14966816824) (lf 16846282987) (lf 16846282987))) (node (node (lf 42333143965709) (lf 878288798956634136) (lf 1098992666072973368) (lf 42333143965709)) (node (lf 1089973376486105250) (lf 9371720692151699734552) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 5436448785) (lf 105565599039546) (lf 5436448785) (lf 5436448785)) (node (lf 68727329169461) (lf 9395634188) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1466515) (lf 837764099630121004) (lf 1466515) (lf 1466515)) (node (lf 9224227824150620029082) (lf 1008898681950502940) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510288969) (lf 8265060181606887161914) (lf 6510288969) (lf 6510288969)) (node (lf 2089087) (lf 97867541135396) (lf 2089087) (lf 2089087))) (node (node (lf 999903581552459918) (lf 1135017070347386952) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 125908377215173) (lf 6862945487022662680606) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876131) (lf 14161313828) (lf 1876131) (lf 1876131)) (node (lf 3309863) (lf 6567788577942053109796) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11208417415) (lf 3211625) (lf 936846584397054000) (lf 11208417415)) (node (lf 1053944578863022218) (lf 9371846788543219826704) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 121510062301325) (lf 7379562412976084877352) (lf 121510062301325) (lf 121510062301325)) (node (lf 139104127590605) (lf 1099000917376532542) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 918813498284261508) (lf 107213926793244) (lf 8781587032269226901566) (lf 918813498284261508)) (node (lf 134702859460773) (lf 9297969744653746339864) (lf 134702859460773) (lf 134702859460773)) (node (lf 941365585509941392) (lf 116561655005256) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2023543) (lf 6567806579146423091212) (lf 2023543) (lf 2023543))) (node (node (lf 2080579607) (lf 13423108168) (lf 2080579607) (lf 2080579607)) (node (lf 1135011022429913260) (lf 13825064988) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 679963) (lf 9298077853035035983936) (lf 679963) (lf 679963)) (node (lf 2089185) (lf 11408900138) (lf 2089185) (lf 2089185))) (node (node (lf 88255274414891845003001860) (lf 1144037461594194016) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15503794375) (lf 102265185058846) (lf 15503794375) (lf 15503794375)) (node (lf 7852564549) (lf 14966980688) (lf 7852564549) (lf 7852564549)) (node (lf 3211577) (lf 936838887815643172) (lf 3211577) (lf 3211577)))) (node (node (node (lf 92918464454789) (lf 3219847) (lf 1044939574134423600) (lf 92918464454789)) (node (lf 103915460059277) (lf 918817891967795224) (lf 103915460059277) (lf 103915460059277)) (node (lf 100949364644900102929432590) (lf 105564659515436) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1144045712696983758) (lf 104462731952136) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 711647915559436422) (lf 139651063988252) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 4362543157) (lf 7822320290746845429784) (lf 4362543157) (lf 4362543157)) (node (lf 16443416773) (lf 138553498501216) (lf 16443416773) (lf 16443416773)) (node (lf 8389615723) (lf 936825693676175372) (lf 8389615723) (lf 8389615723))) (node (node (lf 10268893321) (lf 837768497676632116) (lf 10268893321) (lf 10268893321)) (node (lf 140200551866527) (lf 927843783054671900) (lf 140200551866527) (lf 140200551866527)) (node (lf 2056395) (lf 9298167929425630068808) (lf 2056395) (lf 2056395)) (node (lf 3293449) (lf 12617924658) (lf 3293449) (lf 3293449))) (node (node (lf 92370185240710) (lf 9663905808) (lf 92370185240710) (lf 92370185240710)) (node (lf 99135754527527676485861384) (lf 7084387480700872769566) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7449927719) (lf 1004407181514620964) (lf 7449927719) (lf 7449927719)) (node (lf 3260741) (lf 1071946878650089508) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3375433) (lf 1062952877159186468) (lf 77978150488493595035746308)) (node (lf 1384489) (lf 918813493921284112) (lf 1384489) (lf 1384489)) (node (lf 128107132035269) (lf 9297996769550045495326) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257863) (lf 1098994318561935396) (lf 15638257863) (lf 15638257863))) (node (node (lf 110511187435657) (lf 3473789) (lf 1071971067906097200) (lf 110511187435657)) (node (lf 130303739076749) (lf 1143997876691763224) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912858267791) (lf 123156845821996) (lf 114912858267791) (lf 114912858267791)) (node (lf 1144045712696983758) (lf 6567779555349635563528) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 927828394254614662) (lf 810737553727979550) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 3825541145) (lf 7822347312344609701912) (lf 3825541145) (lf 3825541145)) (node (lf 729111) (lf 9371783757939645825076) (lf 729111) (lf 729111)) (node (lf 17114833147) (lf 1044938477039058956) (lf 17114833147) (lf 17114833147))) (node (node (lf 1946378259) (lf 1144021519816441908) (lf 1946378259) (lf 1946378259)) (node (lf 139650863194270) (lf 918839882200645660) (lf 139650863194270) (lf 139650863194270)) (node (lf 15101305037) (lf 9372081008709192351820) (lf 15101305037) (lf 15101305037)) (node (lf 3457297) (lf 12751192120) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2483101701) (lf 3375445) (lf 7674647266661679644710) (lf 2483101701)) (node (lf 57727112224777) (lf 92368640737296) (lf 57727112224777) (lf 57727112224777)) (node (lf 7181295691) (lf 9298086841542593069086) (lf 7181295691) (lf 7181295691)) (node (lf 15638012073) (lf 14160429104) (lf 15638012073) (lf 15638012073))) (node (node (lf 11476770955) (lf 10939924496) (lf 114361826410552) (lf 11476770955)) (node (lf 11215908654132547092496) (lf 7822176175558769311768) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 53331750412361) (lf 9298167914032467279916) (lf 53331750412361) (lf 53331750412361)) (node (lf 8255348851) (lf 1044938476770623496) (lf 8255348851) (lf 8255348851))) (node (node (lf 114908697059469) (lf 837761900606865448) (lf 114908697059469) (lf 114908697059469)) (node (lf 103916399583387) (lf 954849988058529820) (lf 103916399583387) (lf 103916399583387)) (node (lf 1827015) (lf 9371954894725486215220) (lf 1827015) (lf 1827015)) (node (lf 16980599029) (lf 1062927584633159694) (lf 16980599029) (lf 16980599029))) (node (node (lf 1302559) (lf 927847081589604387) (lf 1302559) (lf 1302559)) (node (lf 1614019) (lf 954876376337989660) (lf 1614019) (lf 1614019)) (node (lf 1585320401457315920) (lf 1099000913752653832) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3473695) (lf 130854635290686) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1006706695) (lf 3408225) (lf 1062942977796014122) (lf 1006706695)) (node (lf 10994736881380184383522) (lf 7084387473004291375120) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 12249124496039062568972) (lf 139649252048936) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 9224444023324234301610) (lf 134154579509304) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 81000834017446539126980612) (lf 900827138058944536) (lf 882809993186279486) (lf 81000834017446539126980612)) (node (lf 31339638579237) (lf 112160387203096) (lf 31339638579237) (lf 31339638579237)) (node (lf 114912858317001) (lf 123157785346106) (lf 114912858317001) (lf 114912858317001)) (node (lf 16443662517) (lf 114358605185036) (lf 16443662517) (lf 16443662517))) (node (node (lf 14295670931) (lf 1008913530458210348) (lf 14295670931) (lf 14295670931)) (node (lf 106115557187757) (lf 837764092583575580) (lf 106115557187757) (lf 106115557187757)) (node (lf 1777877) (lf 9298113878533520130106) (lf 1777877) (lf 1777877)) (node (lf 115457101795695841518534718) (lf 114360215797796) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 352291) (lf 1135019269370642508) (lf 352291) (lf 352291)) (node (lf 8412634141899923931268) (lf 8264898036627138740254) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990891) (lf 14966669354) (lf 1990891) (lf 1990891)) (node (lf 3309867) (lf 9002758795676143108132) (lf 3309867) (lf 3309867)))) (node (node (node (lf 22541666230281) (lf 3408241) (lf 127550328602672) (lf 22541666230281)) (node (lf 24741897609229) (lf 9371873810140984098832) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306960629901) (lf 9371810772940340330536) (lf 130306960629901) (lf 130306960629901)) (node (lf 1135037413930598572) (lf 5239505895649074839560) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 43432789811215) (lf 105564055535644) (lf 8781713142954398154832) (lf 43432789811215)) (node (lf 3825623079) (lf 7600896311467144855576) (lf 3825623079) (lf 3825623079)) (node (lf 1745107) (lf 116561923440716) (lf 1745107) (lf 1745107)) (node (lf 2023655) (lf 801717702841729036) (lf 2023655) (lf 2023655))) (node (node (lf 10671562903) (lf 13826023502) (lf 10671562903) (lf 10671562903)) (node (lf 69823350956091) (lf 837768490630152220) (lf 69823350956091) (lf 69823350956091)) (node (lf 1827037) (lf 9371873836529263165504) (lf 1827037) (lf 1827037)) (node (lf 16980385985) (lf 11945787440) (lf 16980385985) (lf 16980385985))) (node (node (lf 125906229469349) (lf 5829855753602429288464) (lf 125906229469349) (lf 125906229469349)) (node (lf 8486430125394151096454) (lf 116558836432926) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638241477) (lf 15973736558) (lf 15638241477) (lf 15638241477)) (node (lf 3522875) (lf 7231925407792333471780) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1335429) (lf 3244363) (lf 8781505953182282924068) (lf 1335429)) (node (lf 57727112241189) (lf 1143993478645252112) (lf 57727112241189) (lf 57727112241189)) (node (lf 128106595131529) (lf 7600923336363444011038) (lf 128106595131529) (lf 128106595131529)) (node (lf 15503777959) (lf 950357389050527782) (lf 15503777959) (lf 15503777959))) (node (node (lf 7379454313395251101828) (lf 3383707) (lf 1071986461069115440) (lf 7379454313395251101828)) (node (lf 1062944631225090188) (lf 6641539518842936737816) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 131405532717199) (lf 7527082324569524437036) (lf 131405532717199) (lf 131405532717199)) (node (lf 7449944145) (lf 747672308155727880) (lf 7449944145) (lf 7449944145))) (node (node (lf 44531361898509) (lf 878307491057238046) (lf 44531361898509) (lf 44531361898509)) (node (lf 11511056563710483300376) (lf 9371900836136794882072) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 974919) (lf 9371810779537410097204) (lf 974919) (lf 974919)) (node (lf 17114816755) (lf 8707800028486463782924) (lf 17114816755) (lf 17114816755))) (node (node (lf 3959676955) (lf 918841538850160698) (lf 3959676955) (lf 3959676955)) (node (lf 1441187619047669808) (lf 1135012667535654940) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16980353229) (lf 9371954912317672259668) (lf 16980353229) (lf 16980353229)) (node (lf 3408153) (lf 15972810808) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4630814725) (lf 3490133) (lf 1098969576328593446) (lf 4630814725)) (node (lf 57728185999369) (lf 105562780467216) (lf 57728185999369) (lf 57728185999369)) (node (lf 13758980235) (lf 9371954882630858309662) (lf 13758980235) (lf 13758980235)) (node (lf 7315742763) (lf 122608297689136) (lf 7315742763) (lf 7315742763))) (node (node (lf 13624270987) (lf 864780748316999696) (lf 1044939574134423608) (lf 13624270987)) (node (lf 3959840787) (lf 6641602569237720039448) (lf 3959840787) (lf 3959840787)) (node (lf 53331750412305) (lf 109963242962996) (lf 53331750412305) (lf 53331750412305)) (node (lf 16846315699) (lf 6124958620587021942796) (lf 16846315699) (lf 16846315699))) (node (node (lf 936828446616682632) (lf 1008898686447255592) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 138001528610995) (lf 11274616860) (lf 138001528610995) (lf 138001528610995)) (node (lf 1630359) (lf 7600923351756606799930) (lf 1630359) (lf 1630359)) (node (lf 16980549869) (lf 8781532962685419290638) (lf 16980549869) (lf 16980549869))) (node (node (lf 10551960982613777367054) (lf 954870336271843392) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 46734412161093) (lf 1135023662652096540) (lf 46734412161093) (lf 46734412161093)) (node (lf 1013431976714764496) (lf 122608164110348) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3195173) (lf 130855843250256) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9597689991) (lf 3514795) (lf 1062952877561839658) (lf 9597689991)) (node (lf 129205167038635) (lf 7527136352371890192400) (lf 129205167038635) (lf 129205167038635)) (node (lf 130305886871749) (lf 8264952085320225423400) (lf 130305886871749) (lf 130305886871749)) (node (lf 8389501005) (lf 122608701374532) (lf 8389501005) (lf 8389501005))) (node (node (lf 112709673787531) (lf 1135014318682636312) (lf 1044949475376562256) (lf 112709673787531)) (node (lf 103915996995749) (lf 138548666662936) (lf 103915996995749) (lf 103915996995749)) (node (lf 114912858284177) (lf 112163071557696) (lf 114912858284177) (lf 114912858284177)) (node (lf 16443547861) (lf 6567779557548658819084) (lf 16443547861) (lf 16443547861))) (node (node (lf 14295670917) (lf 13087703092) (lf 14295670917) (lf 14295670917)) (node (lf 139100906021037) (lf 1135001672419213340) (lf 139100906021037) (lf 139100906021037)) (node (lf 15101272217) (lf 7600959383852160712768) (lf 15101272217) (lf 15101272217)) (node (lf 17114783935) (lf 134151425392676) (lf 17114783935) (lf 17114783935))) (node (node (lf 1400995) (lf 1008922877850550356) (lf 1400995) (lf 1400995)) (node (lf 5302198343) (lf 6641602572536254922782) (lf 5302198343) (lf 5302198343)) (node (lf 1990819) (lf 1728568) (lf 1990819) (lf 1990819)) (node (lf 3244337) (lf 7010528450110397169700) (lf 3244337) (lf 3244337)))) (node (node (node (lf 84122371432583) (lf 3178869) (lf 107764756545584) (lf 84122371432583)) (node (lf 59926672416805) (lf 711652306021744664) (lf 59926672416805) (lf 59926672416805)) (node (lf 8707854109071898132620) (lf 9298086847040151207976) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1957999) (lf 6124958618387998687240) (lf 1957999) (lf 1957999))) (node (node (lf 87420906365067) (lf 112163272884252) (lf 87420906365067) (lf 87420906365067)) (node (lf 7986470969) (lf 9371783742546483036184) (lf 7986470969) (lf 7986470969)) (node (lf 1744981) (lf 116562057658446) (lf 1744981) (lf 1744981)) (node (lf 2023657) (lf 936825693676109836) (lf 2023657) (lf 2023657))) (node (node (lf 711652314142883974) (lf 15033172035) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 4228341791) (lf 927840484519739420) (lf 4228341791) (lf 4228341791)) (node (lf 1810587) (lf 9372081002112122585152) (lf 1810587) (lf 1810587)) (node (lf 3252619) (lf 13153894448) (lf 3252619) (lf 3252619))) (node (node (lf 8412526040113757855906) (lf 7084234350616960499728) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 57729796874309) (lf 6862999530218191224862) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676901) (lf 122606552743972) (lf 15906676901) (lf 15906676901)) (node (lf 3440961) (lf 9002812838871671652388) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1335431) (lf 3440973) (lf 9003083054849314373668) (lf 1335431)) (node (lf 31338833174537) (lf 6862900443329807499280) (lf 31338833174537) (lf 31338833174537)) (node (lf 7969930299079227113608) (lf 9371810767442782191646) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7047274537) (lf 1004410480183771174) (lf 7047274537) (lf 7047274537))) (node (node (lf 1138699) (lf 3506559) (lf 936846584397103154) (lf 1138699)) (node (lf 3288703017) (lf 7526983234382605828120) (lf 3288703017) (lf 3288703017)) (node (lf 8781650092566125297806) (lf 8264979109117012951084) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7315726385) (lf 103363220209672) (lf 7315726385) (lf 7315726385))) (node (node (lf 26939175837705) (lf 954870333990141982) (lf 26939175837705) (lf 26939175837705)) (node (lf 94905178124557991190806554) (lf 774706000279355420) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1777875) (lf 8265060178308352278580) (lf 1777875) (lf 1777875)) (node (lf 16846250171) (lf 9529851918) (lf 16846250171) (lf 16846250171))) (node (node (lf 12550627475) (lf 1135014320964337722) (lf 12550627475) (lf 12550627475)) (node (lf 1441187619047669808) (lf 954873077803057180) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1040479) (lf 14966390792) (lf 1040479) (lf 1040479)) (node (lf 3391773) (lf 13960183888) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221568645) (lf 3490135) (lf 801734195516145706) (lf 13221568645)) (node (lf 128104447385737) (lf 123154966773776) (lf 128104447385737) (lf 128104447385737)) (node (lf 8634004080183119200394) (lf 102265856147496) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846266603) (lf 936846585403932722) (lf 16846266603) (lf 16846266603))) (node (node (lf 1155085) (lf 1144003925214478352) (lf 1098986069003108408) (lf 1155085)) (node (lf 133602810945683) (lf 7822194189957278826520) (lf 133602810945683) (lf 133602810945683)) (node (lf 44535388905489) (lf 123157382692916) (lf 44535388905489) (lf 44535388905489)) (node (lf 68727329415221) (lf 8781289767206029213708) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1204243) (lf 1144006675268616232) (lf 1204243) (lf 1204243)) (node (lf 138001260109995) (lf 918826688060915740) (lf 138001260109995) (lf 138001260109995)) (node (lf 6510288981) (lf 8265042167208377647162) (lf 6510288981) (lf 6510288981)) (node (lf 16980353213) (lf 91270471270436) (lf 16980353213) (lf 16980353213))) (node (node (lf 105014031999119) (lf 1144019869408149568) (lf 105014031999119) (lf 105014031999119)) (node (lf 117111747322053) (lf 1144052852273938460) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925349) (lf 1004410478573158414) (lf 1925349) (lf 1925349)) (node (lf 3162407) (lf 130857722298476) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10134610055) (lf 3309923) (lf 9003074050948594499626) (lf 10134610055)) (node (lf 1053944578930204834) (lf 9371810759746200797200) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 130306155323589) (lf 8264979106917989695528) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127639757) (lf 129757338894444) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 112711552868493) (lf 92369915805724) (lf 1071984267280367720) (lf 112711552868493)) (node (lf 134702322573477) (lf 7379508360984463310872) (lf 134702322573477) (lf 134702322573477)) (node (lf 123709085556881) (lf 138551351017536) (lf 123709085556881) (lf 123709085556881)) (node (lf 139104664461493) (lf 7674584201973245181964) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 116560313335940) (lf 12886237248) (lf 116560313335940) (lf 116560313335940)) (node (lf 864795044787683500) (lf 12885426204) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 778315) (lf 9371846814931498893376) (lf 778315) (lf 778315)) (node (lf 2089213) (lf 114360350015526) (lf 2089213) (lf 2089213))) (node (node (lf 88253503491431971867082756) (lf 1144030866671910996) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 6912794631) (lf 9297933719155262193694) (lf 6912794631) (lf 6912794631)) (node (lf 7047258149) (lf 1827004) (lf 7047258149) (lf 7047258149)) (node (lf 3424567) (lf 90163711967268) (lf 3424567) (lf 3424567)))) (node (node (node (lf 110511187370119) (lf 3252619) (lf 130854501072944) (lf 110511187370119)) (node (lf 103915460059301) (lf 837753097467166744) (lf 103915460059301) (lf 103915460059301)) (node (lf 100949364644900102929465414) (lf 9372080988917983051816) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 69826438291535) (lf 9127198728) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 113810124972175) (lf 138549404860444) (lf 113810124972175) (lf 113810124972175)) (node (lf 11437512784544570687510) (lf 7822284261949826400280) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 14564368581) (lf 123159530176596) (lf 14564368581) (lf 14564368581)) (node (lf 135256306680024) (lf 7674647252368028483596) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 1261056277933662230) (lf 17046986878) (lf 1261056277933662230) (lf 1261056277933662230)) (node (lf 106115691405471) (lf 864793387331960860) (lf 106115691405471) (lf 106115691405471)) (node (lf 1728715) (lf 7822347338732888768584) (lf 1728715) (lf 1728715)) (node (lf 3547567) (lf 15972810800) (lf 3547567) (lf 3547567))) (node (node (lf 1368103) (lf 711647907975233552) (lf 1368103) (lf 1368103)) (node (lf 99135164195684672269221896) (lf 8264952079822667284510) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1892455) (lf 122606552809508) (lf 1892455) (lf 1892455)) (node (lf 3547567) (lf 936838887815708708) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597579) (lf 3408207) (lf 1044926379994775590) (lf 1597579)) (node (lf 26940786647049) (lf 7600770206279531741200) (lf 26940786647049) (lf 26940786647049)) (node (lf 8560262142083443753096) (lf 7600977379558972555294) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15638257865) (lf 1004417077522071594) (lf 15638257865) (lf 15638257865))) (node (node (lf 5033287691) (lf 107212047613968) (lf 8707718984583891894322) (lf 5033287691)) (node (lf 35737416572945) (lf 6641584554839210524696) (lf 35737416572945) (lf 35737416572945)) (node (lf 44535523156041) (lf 8265060173910305767468) (lf 44535523156041) (lf 44535523156041)) (node (lf 1657385143260479536) (lf 1044909887320424456) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 10035389090457605750796) (lf 1144003926154002462) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 138001528627387) (lf 864777994168942620) (lf 138001528627387) (lf 138001528627387)) (node (lf 1777815) (lf 8265096207105371308084) (lf 1777815) (lf 1777815)) (node (lf 208915598884980) (lf 130851414065166) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 19059154970) (lf 900827140743299136) (lf 19059154970) (lf 19059154970)) (node (lf 1597507) (lf 927853678659469340) (lf 1597507) (lf 1597507)) (node (lf 2089183) (lf 116011094310920) (lf 2089183) (lf 2089183)) (node (lf 3522845) (lf 16376103028) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1351813) (lf 3490139) (lf 1062942977795948586) (lf 1351813)) (node (lf 1044928033423917192) (lf 7527082309176361648144) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 59928820162573) (lf 113260972589096) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040943819) (lf 122608297689144) (lf 16040943819) (lf 16040943819))) (node (node (lf 42334217707533) (lf 10200834072) (lf 1062977062656868408) (lf 42334217707533)) (node (lf 1089970077883973778) (lf 98966247473176) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 6510223433) (lf 109963645616186) (lf 6510223433) (lf 6510223433)) (node (lf 13724936101522781798452) (lf 97865930522636) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 12013723795) (lf 878304193461829676) (lf 12013723795) (lf 12013723795)) (node (lf 9224227824150619963546) (lf 1134999473395925020) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6510288921) (lf 9298077849736501100602) (lf 6510288921) (lf 6510288921)) (node (lf 14093884496544902529118) (lf 11006312484) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 999903581552427150) (lf 1144024264971190307) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 117111478853765) (lf 7084306415907579953182) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925351) (lf 14966620196) (lf 1925351) (lf 1925351)) (node (lf 3326247) (lf 747687701855387684) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13356032135) (lf 3309929) (lf 1098976173398310960) (lf 13356032135)) (node (lf 1417261) (lf 7600977371862391160848) (lf 1417261) (lf 1417261)) (node (lf 130306155323533) (lf 7600923341861002149928) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104127590573) (lf 1062972121565462608) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 918828891648401546) (lf 1335324) (lf 9003056047545201262654) (lf 918828891648401546)) (node (lf 16443220149) (lf 9371756720948718764056) (lf 16443220149) (lf 16443220149)) (node (lf 1008921229322190992) (lf 123158724870216) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 8523800679) (lf 765688906225369100) (lf 8523800679) (lf 8523800679))) (node (node (lf 204823) (lf 13423370312) (lf 204823) (lf 204823)) (node (lf 1135012671898681516) (lf 14227767324) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1007691) (lf 9371864829330008408128) (lf 1007691) (lf 1007691)) (node (lf 2089153) (lf 11408965674) (lf 2089153) (lf 2089153))) (node (node (lf 99517413531813) (lf 1144037463741677664) (lf 99517413531813) (lf 99517413531813)) (node (lf 13490512007) (lf 105563719991326) (lf 13490512007) (lf 13490512007)) (node (lf 7852564517) (lf 15571083368) (lf 7852564517) (lf 7852564517)) (node (lf 3326265) (lf 1044925280483147812) (lf 3326265) (lf 3326265)))) (node (node (node (lf 110510650499205) (lf 3375485) (lf 1071961172301299760) (lf 110510650499205)) (node (lf 130304812884139) (lf 927825091356753944) (lf 130304812884139) (lf 130304812884139)) (node (lf 100949364644899552838074382) (lf 109962706092076) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139654017663206) (lf 114358336749576) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 7600770206283894702214) (lf 756694358199435294) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 3825639465) (lf 9298059816646293913624) (lf 3825639465) (lf 3825639465)) (node (lf 9003002018649834406084) (lf 139653010145376) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8389615675) (lf 1062926485121597452) (lf 8389615675) (lf 8389615675))) (node (node (lf 14563877001) (lf 864790095440904244) (lf 14563877001) (lf 14563877001)) (node (lf 105565935583390) (lf 1008908577555300380) (lf 105565935583390) (lf 105565935583390)) (node (lf 1663131) (lf 9372081006510169096264) (lf 1663131) (lf 1663131)) (node (lf 3244301) (lf 114361155321906) (lf 3244301) (lf 3244301))) (node (node (lf 126455112851618) (lf 810727101253779472) (lf 126455112851618) (lf 126455112851618)) (node (lf 128106595147973) (lf 7379535385880762466334) (lf 128106595147973) (lf 128106595147973)) (node (lf 6912794663) (lf 1004417077119418404) (lf 6912794663) (lf 6912794663)) (node (lf 3293509) (lf 1098968476816965668) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 1106053) (lf 3408201) (lf 1071960076413943844) (lf 1106053)) (node (lf 26940786663461) (lf 927820693310242832) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912455598217) (lf 9371783745845017919518) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638257831) (lf 1099000915631702052) (lf 15638257831) (lf 15638257831))) (node (node (lf 110512261177481) (lf 3506557) (lf 1098992666072973360) (lf 110512261177481)) (node (lf 130304812884109) (lf 6198817661073102192664) (lf 130304812884109) (lf 130304812884109)) (node (lf 131405666967695) (lf 138550008840236) (lf 131405666967695) (lf 131405666967695)) (node (lf 7449976937) (lf 738665109437841416) (lf 7449976937) (lf 7449976937))) (node (node (lf 1187857) (lf 878300893987373086) (lf 1187857) (lf 1187857)) (node (lf 35737953542185) (lf 9298086838244058185752) (lf 35737953542185) (lf 35737953542185)) (node (lf 680007) (lf 7527136372163099492404) (lf 680007) (lf 680007)) (node (lf 16980599027) (lf 1062952875548573708) (lf 16980599027) (lf 16980599027))) (node (node (lf 1946378251) (lf 864793393975787578) (lf 1946378251) (lf 1946378251)) (node (lf 139650796044446) (lf 927847081589604380) (lf 139650796044446) (lf 139650796044446)) (node (lf 16980386013) (lf 9371900865823608832078) (lf 16980386013) (lf 16980386013)) (node (lf 3490065) (lf 13959299128) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4630585349) (lf 3391829) (lf 936839987327336486) (lf 4630585349)) (node (lf 31339370061833) (lf 94567664025616) (lf 31339370061833) (lf 31339370061833)) (node (lf 99740291179273090748661770) (lf 9371873817837565493278) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1049465172316979368) (lf 14965735472) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 13624254603) (lf 13087408144) (lf 127555966140472) (lf 13624254603)) (node (lf 1466419) (lf 8264898033328603856920) (lf 1466419) (lf 1466419)) (node (lf 5436465225) (lf 9371954890327439704108) (lf 5436465225) (lf 5436465225)) (node (lf 7852679219) (lf 1062952875280138248) (lf 7852679219) (lf 7852679219))) (node (node (lf 114908697059465) (lf 900827139132686376) (lf 114908697059465) (lf 114908697059465)) (node (lf 138001394393259) (lf 1008893184392282140) (lf 138001394393259) (lf 138001394393259)) (node (lf 2023647) (lf 9372080995515052818484) (lf 2023647) (lf 2023647)) (node (lf 16980599021) (lf 846774596010393614) (lf 16980599021) (lf 16980599021))) (node (node (lf 10551960965571011592206) (lf 927847087293972544) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1630403) (lf 1008919572671741980) (lf 1630403) (lf 1630403)) (node (lf 193520556818520) (lf 14966423564) (lf 193520556818520) (lf 193520556818520)) (node (lf 3490079) (lf 130855037943876) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2617319431) (lf 3440993) (lf 1098971775351849002) (lf 2617319431)) (node (lf 10994736873683535806474) (lf 8264979093723850162192) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 114912724082885) (lf 6862999535715749363752) (lf 114912724082885) (lf 114912724082885)) (node (lf 1941613) (lf 134155384815672) (lf 1941613) (lf 1941613))) (node (node (lf 81000834017453136398098442) (lf 918841536568459288) (lf 936853188714823742) (lf 81000834017453136398098442)) (node (lf 64325255864371) (lf 113259898847256) (lf 64325255864371) (lf 64325255864371)) (node (lf 123709085573325) (lf 138550948364346) (lf 123709085573325) (lf 123709085573325)) (node (lf 16980549861) (lf 129751768203276) (lf 16980549861) (lf 16980549861))) (node (node (lf 12147957893) (lf 1144008874291871788) (lf 12147957893) (lf 12147957893)) (node (lf 139101174472891) (lf 918828887084204060) (lf 139101174472891) (lf 139101174472891)) (node (lf 14564368537) (lf 9371900854828492554298) (lf 14564368537) (lf 14564368537)) (node (lf 17114816751) (lf 127554355527716) (lf 17114816751) (lf 17114816751))) (node (node (lf 417827) (lf 1144026468625399884) (lf 417827) (lf 417827)) (node (lf 8412670170696942895236) (lf 9297915704756752678942) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925315) (lf 1728560) (lf 1925315) (lf 1925315)) (node (lf 3326251) (lf 6567806592340562624548) (lf 3326251) (lf 3326251)))) (node (node (node (lf 40133852274697) (lf 3457393) (lf 129749620293680) (lf 40133852274697)) (node (lf 59926403964965) (lf 9298167898639304491024) (lf 59926403964965) (lf 59926403964965)) (node (lf 8707854109071898132676) (lf 9298059825442386935848) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1067481769849749676) (lf 76974940848136) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 43432789794827) (lf 107215269134364) (lf 8781713156148537688168) (lf 43432789794827)) (node (lf 7986421811) (lf 7822257240352062128152) (lf 7986421811) (lf 7986421811)) (node (lf 1728707) (lf 123158993305676) (lf 1728707) (lf 1728707)) (node (lf 17114783987) (lf 76969572433932) (lf 17114783987) (lf 17114783987))) (node (node (lf 10268893319) (lf 14228676692) (lf 10268893319) (lf 10268893319)) (node (lf 4362592287) (lf 864790088797028380) (lf 4362592287) (lf 4362592287)) (node (lf 1810643) (lf 8265096213702441074752) (lf 1810643) (lf 1810643)) (node (lf 1843393) (lf 458800) (lf 1843393) (lf 1843393))) (node (node (lf 99517413499013) (lf 6346364587667236257808) (lf 99517413499013) (lf 99517413499013)) (node (lf 1646665) (lf 123155906297886) (lf 1646665) (lf 1646665)) (node (lf 15638241445) (lf 16376389748) (lf 15638241445) (lf 15638241445)) (node (lf 3350935) (lf 7674647265562168016932) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597573) (lf 3293515) (lf 9002866882067200196644) (lf 1597573)) (node (lf 31339370061863) (lf 6198817656675055681552) (lf 31339370061863) (lf 31339370061863)) (node (lf 128107668971721) (lf 7822284265248361283614) (lf 128107668971721) (lf 128107668971721)) (node (lf 9076870068535266164902) (lf 122606687027238) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7379454317793297612932) (lf 3408255) (lf 1099008059235991600) (lf 7379454317793297612932)) (node (lf 1062952877763674252) (lf 6862900447727854010392) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 131405532684431) (lf 8264952087519248678956) (lf 131405532684431) (lf 131405532684431)) (node (lf 7449944113) (lf 747672308692598792) (lf 7449944113) (lf 7449944113))) (node (node (lf 26939175854089) (lf 900809546275553310) (lf 26939175854089) (lf 26939175854089)) (node (lf 1531963) (lf 9371954879332323426328) (lf 1531963) (lf 1531963)) (node (lf 581655) (lf 7527172400960118521908) (lf 581655) (lf 581655)) (node (lf 17114816747) (lf 8781587004781436207116) (lf 17114816747) (lf 17114816747))) (node (node (lf 10671579283) (lf 954865386523361338) (lf 10671579283) (lf 10671579283)) (node (lf 1441187619047669808) (lf 1144019866924613660) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1135030266232471756) (lf 9372081013107238862932) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3424537) (lf 16375513144) (lf 3424537) (lf 3424537)))) (node (node (node (lf 9463472261) (lf 3359063) (lf 1062952877293404198) (lf 9463472261)) (node (lf 92919941079177) (lf 109960827043856) (lf 92919941079177) (lf 92919941079177)) (node (lf 15772278987) (lf 9372080983420424912926) (lf 15772278987) (lf 15772278987)) (node (lf 7449960491) (lf 127558314950704) (lf 7449960491) (lf 7449960491))) (node (node (lf 11476885643) (lf 878307490117713936) (lf 1062953972912341048) (lf 11476885643)) (node (lf 7718002739) (lf 7379472332187444281368) (lf 7718002739) (lf 7718002739)) (node (lf 5436465169) (lf 112162266251316) (lf 5436465169) (lf 5436465169)) (node (lf 9224480056519836713138) (lf 639588116121894924) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 114358941237388) (lf 1008913530189774888) (lf 114358941237388) (lf 114358941237388)) (node (lf 105015911211163) (lf 837761893560287260) (lf 105015911211163) (lf 105015911211163)) (node (lf 2023575) (lf 8265006138411358617658) (lf 2023575) (lf 2023575)) (node (lf 16980549821) (lf 8707800029585975410702) (lf 16980549821) (lf 16980549821))) (node (node (lf 86441664369572064459407374) (lf 1008913531800387648) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 97926681079912863791333380) (lf 1144030862041055260) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 942183) (lf 14966439950) (lf 942183) (lf 942183)) (node (lf 3227941) (lf 134154378182736) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10134560903) (lf 3539297) (lf 7674701312056231444522) (lf 10134560903)) (node (lf 129204227498123) (lf 7600923328666862616592) (lf 129204227498123) (lf 129204227498123)) (node (lf 112713566560397) (lf 9297969753449839362088) (lf 112713566560397) (lf 112713566560397)) (node (lf 8389500973) (lf 127557510332520) (lf 8389500973) (lf 8389500973))) (node (node (lf 112711552835723) (lf 1144003925751349272) (lf 1062963873886077008) (lf 112711552835723)) (node (lf 12685058227) (lf 139648178307096) (lf 12685058227) (lf 12685058227)) (node (lf 123709085573265) (lf 113262583201856) (lf 123709085573265) (lf 123709085573265)) (node (lf 16443547829) (lf 738667308461096972) (lf 16443547829) (lf 16443547829))) (node (node (lf 98966248243332) (lf 12483584058) (lf 98966248243332) (lf 98966248243332)) (node (lf 106115557138605) (lf 1144008871808172060) (lf 106115557138605) (lf 106115557138605)) (node (lf 1777865) (lf 7822320312737077985344) (lf 1777865) (lf 1777865)) (node (lf 17114718399) (lf 11140464678) (lf 17114718399) (lf 17114718399))) (node (node (lf 1466531) (lf 1135023665269669972) (lf 1466531) (lf 1466531)) (node (lf 6912811079) (lf 6862963501421172195358) (lf 6912811079) (lf 6912811079)) (node (lf 1597603) (lf 1826872) (lf 1597603) (lf 1597603)) (node (lf 3162419) (lf 8707628904894762926116) (lf 3162419) (lf 3162419)))) (node (node (node (lf 92918464454791) (lf 3195253) (lf 114361826410544) (lf 92918464454791)) (node (lf 59926672416781) (lf 756688302966538264) (lf 59926672416781) (lf 59926672416781)) (node (lf 8707854107422429315212) (lf 9371873823335123632168) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523735147) (lf 639585917098639368) (lf 8523735147) (lf 8523735147))) (node (node (lf 113809185431691) (lf 116559171977244) (lf 113809185431691) (lf 113809185431691)) (node (lf 3825524759) (lf 7379562404179991855128) (lf 3825524759) (lf 3825524759)) (node (lf 1531272257522516036) (lf 123159127523406) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2007273) (lf 1062926485121531916) (lf 2007273) (lf 2007273))) (node (node (lf 1253401) (lf 15033983072) (lf 1253401) (lf 1253401)) (node (lf 8523341883) (lf 1008905279020367900) (lf 8523341883) (lf 8523341883)) (node (lf 1827019) (lf 7600977402648716738632) (lf 1827019) (lf 1827019)) (node (lf 3293443) (lf 13959299120) (lf 3293443) (lf 3293443))) (node (node (lf 8412490009117514285188) (lf 7526956208386795044880) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 44535120437257) (lf 7084360459103108497438) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443547845) (lf 950357388916310052) (lf 16443547845) (lf 16443547845)) (node (lf 3473729) (lf 103365099323428) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1597575) (lf 3457357) (lf 91263223595046) (lf 1597575)) (node (lf 57728185999399) (lf 7084261372214724771856) (lf 57728185999399) (lf 57728185999399)) (node (lf 8560226109437932765320) (lf 8265042151815214858270) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7047258185) (lf 1004417077253636134) (lf 7047258185) (lf 7047258185))) (node (node (lf 1006739467) (lf 3539327) (lf 1062947375842525234) (lf 1006739467)) (node (lf 35737416605713) (lf 9297870665461944008728) (lf 35737416605713) (lf 35737416605713)) (node (lf 8781650092566125265038) (lf 9371783753541599313964) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7315529777) (lf 1044909887320358920) (lf 7315529777) (lf 7315529777))) (node (node (lf 44531361882121) (lf 1008913529518686238) (lf 44531361882121) (lf 44531361882121)) (node (lf 105016045559987) (lf 10603446300) (lf 105016045559987) (lf 105016045559987)) (node (lf 1827033) (lf 9298077846437966217268) (lf 1827033) (lf 1827033)) (node (lf 9372081034555501134010) (lf 9529917454) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 12550627467) (lf 1144016570873266234) (lf 12550627467) (lf 12550627467)) (node (lf 175926222979120) (lf 1008916274136809500) (lf 175926222979120) (lf 175926222979120)) (node (lf 778271) (lf 1004392885984198664) (lf 778271) (lf 778271)) (node (lf 3440925) (lf 15570796648) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1155205) (lf 3539287) (lf 93462246850602) (lf 1155205)) (node (lf 92919873962120) (lf 138548129792016) (lf 92919873962120) (lf 92919873962120)) (node (lf 1679437) (lf 105564391079976) (lf 1679437) (lf 1679437)) (node (lf 15906726091) (lf 1098994319501459506) (lf 15906726091) (lf 15906726091))) (node (node (lf 15944059559941) (lf 1144021517400522768) (lf 1044949469739221048) (lf 15944059559941)) (node (lf 133603213598867) (lf 8264916047727113371672) (lf 133603213598867) (lf 133603213598867)) (node (lf 6510223437) (lf 138550545711156) (lf 6510223437) (lf 6510223437)) (node (lf 68727329300565) (lf 90169349013516) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1237139) (lf 11544059948) (lf 1237139) (lf 1237139)) (node (lf 7010609527555859234970) (lf 927833887449874460) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 5973385289) (lf 9298059835337991585850) (lf 5973385289) (lf 5973385289)) (node (lf 139104664527037) (lf 93469494558756) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 999886538786652302) (lf 1144021520621748288) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 125907840344261) (lf 92369580261406) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990885) (lf 1004417075643023374) (lf 1990885) (lf 1990885)) (node (lf 3211559) (lf 134156257230956) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11208351879) (lf 3342691) (lf 97860293378096) (lf 11208351879)) (node (lf 1053936882281627786) (lf 7527172381168909221904) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 114912724033677) (lf 9297996775047603634216) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104127639725) (lf 130856850522222) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 112711552835717) (lf 107213658325020) (lf 1071986466303623276) (lf 112711552835717)) (node (lf 16443154611) (lf 7822230218754297856024) (lf 16443154611) (lf 16443154611)) (node (lf 123709085524113) (lf 139650862661696) (lf 123709085524113) (lf 123709085524113)) (node (lf 139104664330421) (lf 8707601870102859120652) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 116560313385092) (lf 12885450816) (lf 116560313385092) (lf 116560313385092)) (node (lf 1135012671898730676) (lf 13422362652) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 680011) (lf 7600977398250670227520) (lf 680011) (lf 680011)) (node (lf 17114833121) (lf 129753513033766) (lf 17114833121) (lf 17114833121))) (node (node (lf 88255274414894044227608610) (lf 1135030262339436640) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 98531217785703672605851654) (lf 9371720695450234617886) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315693637) (lf 14966833214) (lf 7315693637) (lf 7315693637)) (node (lf 3506487) (lf 103365099257892) (lf 3506487) (lf 3506487)))) (node (node (node (lf 110512261111943) (lf 3449251) (lf 882809985133166640) (lf 110512261111943)) (node (lf 95119232770189) (lf 864774695634042904) (lf 95119232770189) (lf 95119232770189)) (node (lf 100948774286038799349235726) (lf 98967589650476) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 140203773485263) (lf 9127264264) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 113810124955787) (lf 138551552344092) (lf 113810124955787) (lf 113810124955787)) (node (lf 11437512784544570589206) (lf 9298023787849274884120) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 14832804037) (lf 138552693194836) (lf 14832804037) (lf 14832804037)) (node (lf 2056315) (lf 9002812825677532119052) (lf 2056315) (lf 2056315))) (node (node (lf 10330573028832560988168) (lf 17046683715) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 140200686117051) (lf 900822184887795740) (lf 140200686117051) (lf 140200686117051)) (node (lf 2056403) (lf 8265069196502723313736) (lf 2056403) (lf 2056403)) (node (lf 3178761) (lf 16375513136) (lf 3178761) (lf 3178761))) (node (node (lf 10847144904496058220550) (lf 756683904920027152) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 99135754491495030974873608) (lf 9297969747952281223198) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 7047274535) (lf 116011094540324) (lf 7047274535) (lf 7047274535)) (node (lf 3195205) (lf 1044925280483213348) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1335443) (lf 3440975) (lf 1062940778772693030) (lf 1335443)) (node (lf 57727649128485) (lf 8264852992934283558928) (lf 57727649128485) (lf 57727649128485)) (node (lf 1663051) (lf 8265060166213724373022) (lf 1663051) (lf 1663051)) (node (lf 15638257833) (lf 1044957720505810986) (lf 15638257833) (lf 15638257833))) (node (node (lf 5033517067) (lf 734173610343907344) (lf 9002893911361545863218) (lf 5033517067)) (node (lf 4362477609) (lf 7084306412609045069848) (lf 4362477609) (lf 4362477609)) (node (lf 53331750412365) (lf 9371864818334892130348) (lf 53331750412365) (lf 53331750412365)) (node (lf 1657385143260282928) (lf 1062924286098341896) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 10035389090457605750792) (lf 1144021518340046878) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 103916399648939) (lf 900806791724777500) (lf 103916399648939) (lf 103916399648939)) (node (lf 1728711) (lf 9298113875234985246772) (lf 1728711) (lf 1728711)) (node (lf 208915598884972) (lf 6567779558648170446862) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 156132597514252) (lf 918839882200645667) (lf 156132597514252) (lf 156132597514252)) (node (lf 565315) (lf 1008918473160097820) (lf 565315) (lf 565315)) (node (lf 1826975) (lf 122608164077576) (lf 1826975) (lf 1826975)) (node (lf 3359007) (lf 107764890763326) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1613957) (lf 3539291) (lf 1098971775351783466) (lf 1613957)) (node (lf 127554691580040) (lf 8264952072126085890064) (lf 127554691580040) (lf 127554691580040)) (node (lf 12249124497688531386436) (lf 116559507521576) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16040943787) (lf 127558314950712) (lf 16040943787) (lf 16040943787))) (node (node (lf 42334217805837) (lf 10201096216) (lf 1099005860212703288) (lf 42334217805837)) (node (lf 8929061900174174208146) (lf 102264782405656) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 53331750363153) (lf 112162668904506) (lf 53331750363153) (lf 53331750363153)) (node (lf 13724904574675183108148) (lf 9395699724) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 12013756563) (lf 900814494413422636) (lf 12013756563) (lf 12013756563)) (node (lf 9224218816401005428890) (lf 1144006672784883740) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 5973286937) (lf 9371864826031473524794) (lf 5973286937) (lf 5973286937)) (node (lf 14093884496544902398014) (lf 12617809956) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 8191210140077751713934) (lf 1144024264971190339) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 125908377247941) (lf 7379454321087469649950) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990887) (lf 14161330214) (lf 1990887) (lf 1990887)) (node (lf 3162411) (lf 846768000416923684) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1122313) (lf 3342697) (lf 12616925232) (lf 1122313)) (node (lf 26941055131685) (lf 8265060158517142978576) (lf 26941055131685) (lf 26941055131685)) (node (lf 130306960629957) (lf 7822284270745919422504) (lf 130306960629957) (lf 130306960629957)) (node (lf 130307497500845) (lf 1062977070374420584) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 918828891447050372) (lf 548892) (lf 9003074061943710777406) (lf 918828891447050372)) (node (lf 16443154597) (lf 7084387477402337886232) (lf 16443154597) (lf 16443154597)) (node (lf 1008921229322158224) (lf 138551887888456) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1040503) (lf 846770197829599244) (lf 1040503) (lf 1040503))) (node (node (lf 253975) (lf 13691543628) (lf 253975) (lf 253975)) (node (lf 1564735) (lf 15033171996) (lf 1564735) (lf 1564735)) (node (lf 614427) (lf 7822347334334842257472) (lf 614427) (lf 614427)) (node (lf 17114603713) (lf 12617859114) (lf 17114603713) (lf 17114603713))) (node (node (lf 95119098552453) (lf 1144052854756982908) (lf 95119098552453) (lf 95119098552453)) (node (lf 15503843527) (lf 109961766567966) (lf 15503843527) (lf 15503843527)) (node (lf 6778560549) (lf 15839420524) (lf 6778560549) (lf 6778560549)) (node (lf 3359035) (lf 1062939679261065252) (lf 3359035) (lf 3359035)))) (node (node (node (lf 92919001325701) (lf 3391869) (lf 1098982770468175920) (lf 92919001325701)) (node (lf 130303739125901) (lf 954846689523630104) (lf 130303739125901) (lf 130303739125901)) (node (lf 131405666967755) (lf 112161729380396) (lf 131405666967755) (lf 131405666967755)) (node (lf 131407344877774) (lf 130851011411976) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 927820697673220230) (lf 878294296917508126) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 3825639449) (lf 9371846792941266337816) (lf 3825639449) (lf 3825639449)) (node (lf 729171) (lf 139654889193596) (lf 729171) (lf 729171)) (node (lf 8523833459) (lf 1098955282677432332) (lf 8523833459) (lf 8523833459))) (node (node (lf 118757524684936) (lf 900818892459933748) (lf 118757524684936) (lf 118757524684936)) (node (lf 139650863194298) (lf 1135009369000722460) (lf 139650863194298) (lf 139650863194298)) (node (lf 2056347) (lf 8265069198701746569292) (lf 2056347) (lf 2056347)) (node (lf 3293455) (lf 129754318340146) (lf 3293455) (lf 3293455))) (node (node (lf 1035920284480454790) (lf 837748699420655632) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 128107132035271) (lf 7527109338470707314718) (lf 128107132035271) (lf 128107132035271)) (node (lf 108203214782563847118569510) (lf 1044957720103157796) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3342661) (lf 882808892064038948) (lf 3342661) (lf 3342661)))))))
set_option maxRecDepth 524288 in
private def p33567 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48442d3527386c20e42938c2a9222149be2cf837b2205168e29d84bd0b4549b607a9120a4d713a42c052698df2482a933c06702e549961e583f8a3cb179c0f651c983061be41b8819d23924792930c59f24c1494637c925121f1498e29d84bf0b4911ae27185350b4613bc24d83ab08d549861ba9102a44f2234445920c8f3f1fa43f8888d109a1e7c42592270351497e904815b109e06a43d4c7f50f5149767c18f9d05963cfa92dc58509aa16b23eac8770fa9496629e920902ea495e423925590ee1e3a929c6e50dc21742928d1132415475e8eb81a890ff220443f871ea49f1be4902524d8fe2213442585a6a40b0da4902920ca3a7474c445524b8fd20e3a918c59524614886910879ea493121c33f52478e1e1c342e85245806e053c00c80dea42b13a438686ae8f4f1e9c90a8392a4871674388837b0ea5490607a8492a47f0ed427e523d8b221fa4421887d072616a434b871ea47717843325239883e11ba91bc4e509f948d6426884aa46704ec15c52318a7a48642d3522f83120672916c19d2457476c3c651cd8306056c8e681a8a23344640ba522982b647e2049c16b07ba14c2048c091000e024a913c5050b4d1b1636286cf0ba1478e27191e2a44b1bf438e522385fe0bd290fc595243d48864468842a3cb16548f2521f8b4e210c44691e58f3e222c8f2521d832203b40db51eb8a72138c8f547d98fea1f6290dd0fb24330e4490bc84b242b21343f85213a4164846421920f911a222a906c5950dbe0da439f520b8b2a1b7c1b9873ea3cf0dac8f352098a7a169a903c73f240b222c44687e90721480e0c686fd0b2e057c154836d06221f8444087a10351480636f836923dd47fe1ec841aa3fb44a438e51fb910221fa8fcc59706c606340d44883910620a427851f7908a43ea8fac0bb0c9a3b1a413c3fb100f209c4408806a3e744a487d482990ee20a28f8c4e30a6a13c489b90faa3df165437c91d10e7e47b643f8881111d47ae278817523d3209c440878ca3cf165437c91d110fe22043d0888f23cb06a4288873ea3c713c441488770f2e0672894d12910fd478627286cd0c761742363c6c10d8e17428efc84d0f4d4776895819ca3b722043ca51d986ce441c8ebc39123ab1e7c8e9c88d0fd1474637c871ca39f060c88391cd833a472e3cf91c9911a1e4a8e3c165220510ce0cb84330b0145562cc9154a38b06440dc41d9805a07628e1c0a522ad470631f867c8403072c3068200a2771b9489d413f8b8a172409f82bea37f00dc06f51bd814a03628ddc639014a09fc12c5173854a45cc3d6518b8c0e462a070c0af0b01037606e800901c146e631c8254a36f154c8dac6e30de945760e7915ca36718bc8d751b180aa14c28aec13b05ae45728d7c09b048d46b62a786250de946ae0558256a3531604878844f01bd469e3df87aa8ffb21043fe51a58f6a1eaa8d1c45108ca16028d0c13b233f00dc0a7519d889e1602230c4610b01466e1ee8022a333073c2de85c50406004c1605197839e004400c82030b7e0b028cac097021603028c9c5430a61464601f84fb02a9080602e8200a27718342984873807e44ea3b9c77310e5463e3198664a31b065c0ca8022a317015c10151898b8a19f28c3c10b054946162f68664a30719042c043c9874a118c1e45181839200f416c81f2a2ff117c22685808f9f0b648bb479190f21f3a3bac7750f2145f62bd846ca2f70e941e4517980ba14c2438c6010c4d21864308870a2ef072401c828103d545c60e49170a2eb015c0ff517390f61f2a3dac8790f6945c601e81f08f73072402085f303e11db63b687b8a2df1f1c42bc5b10ee6215a8b6c3a700b2123c30483e4a2d7198c8b4c6350c6e16023e0c87b0f81459e31c8256a2cb0e9402085f30789458e1d280410be60f1a3dfc8790f7d11c6238856908d54586216846ca2bf1df43fcc8750ff1457635582bea2b7072402085f303dd1ebe43a87aea2b3190c058825890a71db442985b0a2af18fc12b51558b0615042d6466b850e19a633485b50cd5454e0e2804b03ed4546446879e8207144c3d188771065040608080110205453e0588580a29b02ac31c825a8d0b18cc342514b8b32152426b85ac8813166427285410a610ff620483fd0a61452631f867ea28f451c34c86972179451e832869320cd451631d867aa2870cfc8a0c7150e26174289fd10d037e44f60c88022883b0f6c1ee8202882f107428c8416a2770e9427d85ef079118ee31e863b0b0144e62a8817ea26f211489ac881104d44ce0c880b2a26313bc0cd912f905221dc3cb512d83361694895c79522532204422512788621262892c1c9039608f2891ccbd06f63382285c5110a161cfa890c59b07b210a42628492a23f166426583d9092d44763858738a2373a3474982171d2d1a0e31f825a8d031a0c2de8680a2331e7c446878aa22f154c0bf51158e7e444e3d3884d112944460c48310a21f190c2c04339864a02bc12c4337867215fc19b510d82d2063c0df510b8caa196c2e85109854612ec05d811ca20f165c0c190fea20b195c32e85d0a207064c0dc510185f60d8415482f4a1ff0d9c87c50fd8d1a1a2486950fb8b2214d42d350f982be06a287bc4b9088143d62c884c321e714f42d150f18146029c2c050ef8b9216d401e81f2a1db04ec15e50eb83820762874c03701b5) (ReplayFast.packedGroup 6 0xec61cf83b087670e7c1d941d78382075a23bc59308ed13ce27184f28b5316442d4473f8b2a1cfa0d7c597035d069e2cb81a6835b165c0d647418b2a1d0239ec5950e791d162ca874488fb164c23e447b8b2611ea23ac59308e911e62c9847883b707040ed41d5838207523f2c7f50fc920d64268834901b21344064787909a1e1a3cdc84d0f35202e426880a8ed721d43b5483990f621ba3fbc87b0fed1eb643d87ac8bff21a42ff481790d2205a3e4c8690f911e164348784901f21dc4074831910220c2409c881102520ce44688328fbf22343ef47e78fce217a3ffc7e70ffd109e42084268ee321043b8477f90821dfa3bdc8410ef516c643c85b087af21e41eb45ff90b217fa2d8c8510b6120de42a85b08ac720fc2b14835907a158a419c8390ac520c641d85628a2720dc289480f9066144a406c8350a25200e4188512884f203c2134801901a109a1ebc80107ad1dc640183d6800b1dc4002476b8ed60012986c703031a4a5a2d1c5910b454c2e0af81a98b2e06a2984c53d0b4b16442d2530780320afa91fc5430b1248fa982c16503711d0e2ca8742a1ff165c87f44fd8b1613f292dc59924b547162cf91c4a467073c919518b8396462a8d9c1c5236546ae0e691aaa2eb072c8ba51c3839a470a8a6c1cd229910760e5841ca607182c8a451278b36449a341c1cd0d0507ce0e481f283e307240f843c7874a0f1a357c4e90d5d0ce60e6833883db07240f641ef839207ba0f5c1c903d5080e0e5820284a7073412945ad8b3216b20ffc1cb03fd07f60e581fc83f7072c0fd4435875210d21e1c3a507850f161d283c48927166c24943e5874e0f9212dc1cd04b509560e6825484b3073412c4257839a095a24ac59b092912462cd8490892f166c24b44998b3612623a9c59d0ea50afe0e782be8583073c16042bd839e0af215cc1cf05710aee0e782baa1db073c87641bd8b3e06f20dbc59f036d440e2cf91028373167c0dc41bb8b3e06ea976c54925d948563739214a37707348dd5159839a4562886c59f221906fe2cf81bea6030f6c29852ff834e157c23b52fd87b2133420d525782ba14f4879c59102ee495c87952fb885211b297cd21d00454bde269841489fb139436984fca5eb166c1ec8530a5e705fc0a19280a43b167c90e52f1880614c2977c0b50756191c23848838d76220a976c5990b0a13442d652ad8b220c1495652eb8d76478a974c18324a14b9e4438819909a2062441c4e311054b964168886a5c7179c313488391061c72403c80707e548262c89208a59f03b40788022a3cb059493745a78b22169a8e3c599238d1fce3aa87f29947165c0ad81a8909707248f247f39862212c63d8ca30fe64b3c1858761156d4b3e63d8ca31862212c96787f325ca1c0c1b28761156e0a7c1c692070f1f1fb4288850310ee1e3c0ba52cfa5c61fce63c92cf06161fcc55d52cf8b224b3c55d829f25424822972c761194d328e651876119094b8e3b08c94a5c349ec1c752dba3a60e3a651cc7b109630c496d830718f24b840a587f325be328a3f9c5910fe54b862c88c930fe70a7c3818365259a0e4c28187f30e7e1fd444b52df8a6a4b3296ec7090e0e174296dcc7b109630c463c829f072e4b663ca87eaa5af15b42bf8738901321dc40444ef89c648bc89784eea5ab0e34969d2b102ed4b463c788770fda0e42967c3650e064b3428192068f3b1fd43ce488b911a1654445873ea59b16442d392cb908a1e564408795245d4b26381859506de1b7c39f52c78e0606241b8921fa43e4b16282850322294b0e381836f24e149062cf83d9099a4902402c81b10094b060698022a57f138c27752b3a5660e5a944c59725114af68ed87eaa5771fa41c952b990c61a82943c3cd07f1212e4258c7b0306165c618830121fe0d9c14f9286a54f0c04953476f800a21043b752b78306497e2cb925ea2af07348ab52b582b605d2952c36b07214a7e0cb842d0b0143e62cb837321f113c627184f08f07476c3c1484b8ec2212a416c84d10591e263fa87889037223440d5167805e03620bcc1cd22cd05c60bc850502e1212e5e592a5069631dc6428c7b18620c1c4258755253e16449568abaa56705d4958d2550fd9212e2cf91c706f632242c88c31060e0d7c1c887f1109a212c2d385030fd622043ca9207255f15840ce523f89ca48fa433c86910cd4ab60ae9258a54b1d5495244fd877613f2952cc8918f62f2c9528c8518620c04955929f86d24a7a955c59f238d4a969528c84a55314e40ba52a5832630c418092a4a54705942cf81b702fe03b495152a586be4a7c1af8c31254a30c4513829d1ed14a960b2859f036e03d436f8c81254a4a9e14f8394a54b16543f4888d111619cc3a1511ba03a08b488d52a382824a02950c84b109a1fc41cb529fa4622aaa8ebc59723ad47561b1815b072247548fc529da3f61faa94dc19d253348ac0ba529786e244562ca9114a40f16549035295829a051401152938b161ce2948c0bb03354a3e2148580a51b051c01152758b221be493a528b8f3621344435115a22a06a2944c1a9250f47541ca5285a3a60e4a941c08522714a0603c806d00451f4e3e987e191021f823e8c88d0fa120be446882f0a2549fe37386e90ba149f62b0920aa4f71fd43f95279912620864348820a4ef019c0bb52518b2e0dcc92852758e7e)) (q (ReplayFast.packedGroup 6 0x175487591a503ed522e36f9274a913063c0b481b8a90f1aec8f847b38f660ebaa42c16924c1520e0ad8858a5334a649175481890e1372a3fc15d10b151f62108478a8f719cc3a15479832a0af2997c16b265d44fe2598421079a44fa88cc53903064462a3bd2c30fc2223c9644a658b2a164c532547582ba47aaa39c6470e3d51c60c18ca2a8df1934a36c6fd0e3d1f9602f84148a271f94289546b886a160294bc6df252d51a641a8886a233057c88c930aa7070f349c1470f8e1e1d4aa33c7af0ef95196329871ea8c30a248a682929dbf518476f946520713b7e12f826b1dbd51961328ee8a8c33f5ca308fcaa09b097c136904ca8c7099c839546184c23b42a2fc13702d9517601e945b8be207caa2cc36f06e62f6a9c1c0672705103e3a192110b490ffe20783ff0a61181630286030a61209e2598826a8af204c2215449a8923e72a2ac4c328a1514e36f945191161692a27c5ed050a07ca0bac15d02e951361d692bea5cb4b948e8544ba46a1692a24cf7b05923cfaa23c27f02f1511612685d08fb31f6444b47d382ba0aa41b786df25861f4c17a47c18f821f2aa21c189033d39ae7558e6b022a3c52a20c4c30b5150fe1b3943d90aa0e4294dc2ff253550ee3df8246a8734954954522da45a05ca445c88b108547de3cd87e282af476c8fb415382ae002c0a9483f897202ec41f5437a74a11eaa0cc15d0d765062a1ac607040550ce8fd87a0a863221c3cd819ca85f0024045542d8ece31eaa10c8330f254cce29b93328edf1dbca10542b80720362a14c0ab0045509e429880080c312f464d400590ae018400254258c9a110aa11c6f9110550863378836a30b18e48c2541f830650768ee9208a83748bc8959208a8330bfc8f5541785fe05d2a0ac0a504ad504e9ad8842a8230ea42c0540f80d2047aa06d22121f5502e8898742a8131aec91254078c221a82a02c36d031a210c8a8930aa807190c12b54018c8602c412b47d78fae1f548ef927d912249f29ffc18d06e21c0c90f53fd8bda4fee01c81f2a7f318cc2e853f7906e1ff41d753f58e220cea9ccc0e5273211e25a3c55f0885069e07281a6911b19345a347ff80ca22323d9c7ff0f654fce33c86770ba14fc62f583c4a7df064407b81b6a1f3060c87c53978ce61be490793970e82038c1af81bca7db1e4c0ce53eb830606a29f4c3e50a614f9e0af930c90eb193423b887508854f9602680fea7c7057c93486df101e22429d0d3a1034d4f8618887e511114f7e216846ea7bb4f3489585a6a7b748d42d353d981ca3c629ebc0a101b14f563888752a7a70f6424853d1908a1c768ed91fb0e394f3e2ae8442a79b060c0ce53cb910e4f2691a85a8a78f108441953c58dc21aba9e1c3cd25fd4f0629a84b1075a4cc29dfc0f300454ef61e385eb08d94eee02b820290d30f3443453b9a6fa1ce29dbc70b06961ce29dac62b10654ece91085a4a763020c0bf53af88f6043c35053ad8dbe4cb29d5c6230ba14ea62f9917a9f533ea47aa820d1e894e9e297817ea74b208442453a382ca05fa9d0c50f08ed4e7e24f92fea73b0db40c6930aa73719cc23d84790a1e4e662af81a6a72f483c40d86f90ce61cf4286847aa72b18cc3335393a3b6066a9c8c0bb26c94e3e2bd8738a71b20844498742904f0eb441392bea7174b9438d53898b2a057436f880d112a1cf29c3c47524f21cf29c2c03104814e0e0ad80e502e6207e92a881e8eeb1dd444451e9a3d213c29c0c67326ff1a047da537d8af611ba1ddc5430d9a0eec91b537b88864de640b8798a6ef189431183c4a6eb0134045486981ca21a29b9c08b26e3004c0a7536fa5ba16029b6c6b109e14dae37c873ca6d31bd430883f8a6cf00d40178470a6cb476c409819b0abe11029b1c03701b14d8621585d0a6bf157439e535d8ac21cfa9add151241e49f693e90f8a6b30cd42c05357832606fa9aac03101154d4e00c814ea6a302ac8ab481f8f46207c434533b86e64cec905534f8a1e0fd29a6c63b091a10d29a5c3d909254d260ae82ff02ed4d1e2168468a68b0f3423b5343806a0f0a9a0c5e90cc94cfe2158580a67b028406f533b912a477c0d6533982b6060c0d353378b4e060c4219151034d4cd6043854f0c4a4bf2999c3ad257e10fc40b882aa6634afc89a88450b49201e1d68807257d4cbe0b48022a65b1be439f532b837a4ca60db819306fd1c76957871ca64f193434f53258a9e189492cd25908314c8e02f83f4a643017c0b9531f8c221bd298ec5ef07894c6e2148490a52f1c0c94b53198abe11da89bc5a5226e13c298bc35f037d4c562f283c4a3d347a40b95313814a037a988c64d0d354c3e02085f303e54bfe2108474a5e7476c0ce52638c4a106c92cc52b0de9495e91b814d0789493637a83ab0c220fca8f0d237239b00fc1e251b98852124a8d7c4490b0144fe3398474a263189420b512d8ed61df2446c30524ad2206018808e90f7014c2984879877e48da43bc3d9082921d640d881088d71644235486f8d864782434c59325fd217e2a392f290b3164492c48558b224932428c59723991e7e2c8879e909b167c89f484189c644c241fc591225920f62c8926283b3177c0ec40938b3e024a41dc1cd23711fd60e191ae8357165c0d542b1838e0ac20fbc1c303ed091e0e28246848b07141224249838a09221d7c39f075d) (ReplayFast.packedGroup 6 0x36f4a8887ad0f960e248c38dc89b67543405587b5046d36863d795109b2b1b7c9f347cd87ce1362152ce1b1776010c05a87cd051236541528e1f1b4238aa6cac59d0b3e0ca41c142a59776010c05a87cd05120974161859d0b3e0a941258dd90706375a152c59b0b3e36f46e495110f5a1f2c1528107022a36cca8d8d949cbf14ec6a74e5da2e6544270dcbbb008602d43e682931c360b8272bc3690b3a167c1b38bea9c3f2eec7244e1da8ce030270dc59d0b321cb43b44e17820236ba3e6c7cd1776385616985730ae216742cf83850675380e00b85d08f9b07743e68bbb1b4a39223e6c59d0b3e1f342ce859f1c062ef41b88c649c0716742cf836306ca2f226fec37306de2fea6ecc59d0b3e36e665d8db797ba0dc466b4db5808e07da6d9c10b1b5d36c630581fe9b4b16742cf83828087010c5ddc353069e543a021c0432a2a395a3e0c59b0b3e2eea3dac59b0b3e1776026810480871f047158dad008609fc2ee8d9f1b4a04a43da4da59c561f046d680430bba367c7158dad008609fc2cd85990d161a3c3da84df0822397a6d0c38b1c75177613f85dd0f6b1a443458e5c8bbb0b0c12e802503aa1ec43bd87fd04fe17741f387b51b42041c092806b0d1601146dc4da18b36166426e47b5886e115c0128de11bb217641d745dd8b3616646da80d509bd010e3e08e2b1b5a545c12e828b0bba1eac3d887b50f7e1ff43bd8da11b4a177c0168db11b66010c1f78db708ba36d26dbc59b0b3e387431791b3048e36dc04a800303ee437470b40438b36167c1d784371b6a37f4083810f023636dc05080fd0086015c0fb8e169bfb01ac34880031c3a377631782469b6b166c2cc84d89b67017c2cd85250b32145c1f3841508ba1374083812500d601146d74db184ba166c70c862f2366091c04a8db31b3e048c9f24da59b4a18bc70d4da18076118c2f583c51b621a3c6d045dd858607542ee81d69b4317ac01d8463078a1a446ee94e1080a36826d8c2c30d1e36d431780251b62469c0ea4db1858600940ea87b10ef61a3c6d88db59c3e10143488e1c9b630f9c01d8247012a000c0358da9820e036a6d2c59b0b3e386c8d982471b6a025400181f721ba38522eec5dd0baa177c0128e4d08c621cc73094e11b49316602581f69777048c08047cd98a62eec1b58c588f83545c6d495270f82544c6fc47c187120d3c6f5825d0b3616642cf8ded05165454701862f0f9a04046d8809b0f82044ca6a8dfc8f9b18bc12e859b0b3e041c06587c1054a000c04d87cd1b621db408280571bd207de2fd81f6aa3318bca8c552b8cb21742a93d5172a4e36a2a94c04b0bee07daa93c27b1bf154960558682aa47060c0cd55219086222aa8fc6730e81547626185a4911714d42d247e78df2222c2d447bd8fce1ef2a8dc04d01f9546604d87c18f820a92a8bcda705023752a8ac59b0b3a1a02a89c3532a1d544601481d4aa1f16742cc8768aa1b166c2cf950b8156437602b81049c5f38bc71f8e27043e37d217cc15f06e61f5c17c4e2fa1ba38bc1118deca1bb086c1148dfea017402c16590dcaa1305eca2f40c380560ebc8af80c2aa0f017402b8492a49318cc3059248aa0b00a487547c18f82091a3e9c2ff0fa5540e2a6925aaa031aac15e54ad805e048ca564d6f896e35baa7fc4a1094e35c26b7c4ab097a35baa7ec6330cc553ee027817b110153e62a2858b0d9248daa7bc0f722654dbe2c6936e881b10342f28035078d49662a79258a9eb14ec25285a4a9e704e40548022a9e314ec2d254ef80ae504aa76d2c9198153ae255867329d21cf4281850d0b4a4e9423a54e991262254410923508ea14042d2538d8ce644fc36f938ca9cf14ec25e9450a9cb3ba47eb827120e5538e31186f4a9c300d42f2840d078942e685c90630d2a42daa6fc6390bda09e433354dd9f6a3ece7ba86951f65536e13b803901bd52fe12d82889d1752fc7fb8fc3042a3a2aa5fd4bf0412088474854bf9d3a082c8144e8d8b1616348bd4e839d06087c109822b1d013a0e7418225041a3a32741d4bf1d05412e825900304be41c2782d0031e0a09ac83854d982760b02a6bc00700260542a6ac45d09b9534e0cc8580a9a317b40f751378a6a44daa67c789109d533605d8120a99717c40f64f03a0023c0c135906ea993476c0d154c7a256067aa62cfd12026098c7f054c39db2404c1378fe0a983022426f54bf84323ee294cc53d253152f600c8154a97743c49b15035a46e0552772d0351d9a097c772503584ca09847e94edb9db640d41358fc6a97300dc0aa54b7817e06829ddc60b277552d601f8022a9670de496754b1896e1692a57c0f901ee008aa56c0a101b552ae05280daa95317042e3867ea94f16d433f541384061ba430587529923504c2d34c8d9922193c3268c8c9923345c3288c90a8af515c42254a5a1e2036aa51c55d08e952869748a8ca93f48dc01f814ea93b0354147540b86e6502c87c549ba276080a426d10d293606fc426857d07c2124aa4dc52d02d6124ca4cc43100454b3ea4492cf227b52240de81bb02d644f2a27c07b00de008aa12c039289d20de05080fe8ee312eca1244238aae1084211882f106e01243b843e987d22da2a4bc4ab28a152563819450a92715ec2335491832606eaa47c51d0a5a1062a46c4d3082d5036a06930a81e70f840798492a34b))) (q (q (ReplayFast.packedGroup 6 0x17b40f855a38c72198aad0c5bd0cc5567e31c825aa17b42f47fc82251d3d014611c80510481145e28b8580ab3b16dc2e28662ab3753a43a151378d6244daaccc49f0b49565e2f681f2a77f03bc9df527d8be207c23d1c7a324f956562cd83d92325564e2d98202ab231be4a28558f87b23722ac6c5e92b1753f43878662ab131674388914f067901460288202ab0f0a64555558582b64c32ac1c36906c2301aac0d29d072555fe2a484cb23fd55f614f8299186155ee14b8396aaf30dac8eb8561240d55de9e7871eaaeb1934391557383ba08daab8c2590b6a07caa62c3a709ce14c2847c6510d3d415606580d1004540fea62903f04da097c82a503fa11e099c81f556f88361054ab6c5e522f555ae026802f0119298e25d84b70942298aab4c88f0fc20c42ab3c4e3106123be47788f1004551f6339874324f251f248cc9191236008a9a5c4cd269555962a484cb0b59558e28c85aca28f133c2d685190a3a124c2be81b6a173451c85c51eb8d7647aaa0bc15d282d209e29b8826a677057c99d48078a6e201a6fec3691bf953fe25594fea8c705a40db480184be518a213c3a3084d0f5e1d1880087430e841eb51e78306479aaa8c59d2aa1369e2f78da6aac31be49065509809e5422a7bc43129ed536e05294da83b302ac12941c183820762998c5352661557e0b29260aabb0b7ca2e44fd8a8613f2a51c2b32429526633994a30e81125e3d381aa87c3125c24a83e12931556e2d184bd1092219c351519389ca464a9a6c4a5079a11d2244c4890cfd4bae2c080ad2699220e9758561110555660c9859f0e1616342c05557832606daaaac16502fe487494055538a6a4f72aa8c4e7074e154c3718530aa9f1c0ca75554d86c22562aa5d0c707164292aa4c0830c4d512ea258886aa8f1b7ca7355458a82160c91b55198752171c1d385c1099e5462aa1c4d3213540ce85b9081041e40caa9dc7170b0154c60bd8530a1c71c0c37c8994a1c34384840868b21c5546633e8490a98319f424c4e8b8ce625e2741ce831d15523e1d283a70aa21062a23d48f22714eae1b8873f271714440d4432f865e1602993d1e3208a09b481b51e384be099c833509b874a0e9c042855108293976a63888a9c2f4b2c9844e15a13642ac16290069c170d246edc1dd05c137260778431092537169c584f09b5f12ec9934da789f60f1a652c61f2755328629c91e297ab0a6c5e9c64f0d3d2f469048b4da4224b225a4c0890c4a09023e0cb490f82041c2cd859f1b4e37240858e1696931f047058e2f1b320b0c6d38dbd1cba3722559c183243d2a262d4922103551f0654480431c5e382c6188ab31bb62a240218e2f1c1630c4a9d85170a5200dc06c80a502fe1f046cc8dc91b5e54540898dc49567166c2cc85290a2e54eca60817e951338541af8e0b1b4a010c2cd859d0b32167c3b18a8915662f5c5e98bd117aa1be429e84ab0ce6169455cd2110e812ace0218e0b1c2a0d7c6d287631512166c2ce859902b62acc95b8183194e328465281a90df219cc3d488970e812ace2cd859d0b322d2c5a68b4f288e2d22544c59b0b3a16642cf8a89156e2aec5598ab9288f1be4a75855f243d37166e48daf1b8a54646f24e1587363692705cdf912660294a238e549bf338aca988e189b3739246cd43c9807617ac1e44da59c5636946fc80431b3231ec6d2893304be3954a9b8e189b4b0b4c70a85730ae20cfc6d28e0a9c2b0b7c0218e15107615c42b287392a1d55060038009020954fe4b889730ba154f6169833aaa7714a428b93b0aa73073c0e6833eaa6f0294a2342f98dbe0be2a9ad1d30e8554ce0e682590b8e008aa98c25f1bf154be00680de9cab3954715826d1bf1534601c94d0aa5b14d46485517aa2e36f2a93c0a504a5545e6e4825f1b89544e2f3950d807207baa6acdbd1bc209b46e454678e661da2724c60703f90ac635382b0926736b44998df89c17382c724493384d638aa498c93312624a0272bc5e7046a38fe01981ee9b4708cc6d94d9b9b4637d46cd82251c7d389e3bd87b09c2716f43334d999b920e242ce859f1b9e37541c58dd72a1e0d2c1c14d9788421be4a75421d843a365c6f682211b31365e113821b1b2d08767138df5043a366a708c411011937066e08dc89c1f303c1d68c089c1716742cf8e571b7137a66f48e271bda08247054de99c2237a410d8e0e9c23083c1038df49bb318b412340438b3e16746ec834f06920e0c02194671c22384aa33c59d0b32167c5aa8cd319ae2f749638cbaa7cf33fc8c3c67319e145ce30581fc9c7719cc5ad4dc19b82083c6e74e2d80ae07ea70fcbdd199e03945164e118b3a167c7088cc906d62f6a708c59d0b3e0d8c1b28bea9bb3010c6ec8e2b1c2238ea709c2051c5a38f410782270452387c7094dff962e2d8c9ff8b529b47368c11682211bfd368e6d182231b2d4376018808c9c5f38bc8c391731c4e082411090dca30f38bc1028ded1bea083c1138de91b66365a8b9c205040e086c10e8e0f1b66366a86ec2051c5e382c6d98d989cc301440ff4e1f83fa07ec30380511b45386e02881fa9c23083c7084dd9840a38ac71d82270452367c7288db380a22eee30381fe8087010c2cd859d0d0237943e5c59b0b3a3114152c6731879010e1528bbb008602d412e82c303ba0a246d987cb1b5d0116022806a8f97) (ReplayFast.packedGroup 6 0x4e64b6041ad835a06ac28785110abe158423e92790e895be60b281bcadef002c004831f04ea09642e282beadeb0fc41d756f3820e5a442608d50ade30da49429560a7030d9c0af81830f4d31f663f8761190e19a432693811f5612cc2508c7d19024cd4abe8f72a5474a8c0c79554a70331fc3268c892dde133c9c08c80addf1c6463f8a270cd219341518f72a5430a8c9509440addb289c26382a319021a043398f74a3df140c8f756eb86d60c241c856e98c7246aab73d18d251d142e1b5850aadcb0bec1c652c5831a1c0c96285a48a17483c8a8850aadc719cc6995399903645449cc540f853a503aad9c84523f65a1a43cc6cd0a8a21e28eac30923a9560e1b39582ab4f14d4278556b889a569aa26c5372899518e091956aa333063ca3151978c8656ca2aac329232e466412d44238aaa108a9d7c4af275d5b8627294ba9263020c498529b82ba4a6a9f1c59527c521a62548868a3d314e48f4486f90de48fab6fc42b0c895b76364923e85ab0b54b6dc6ab0db14eae0c6920f22a21c0c9d556d986d619cc9c5567b8b3a59ea8e0c60b23815a7e0af969eac27584c42756d7a6b65b022f7c40d006a0f1c2f786f48a1706ac0d685610a155b5625685a92632210ab69c61d2da30f6c209543f85f650faaf9c4ab2be55b3e25585a8a717454490787410e8615849c556cd8be21b62b65c6f92d930bec90256c78c32556ab62c28f2b4a0a22b61c26f1da1581e35d9606ad83210c2d45221a44216a2b5fc5e72d7b00f40f956bb8c721992b5cc5e90db15ade3898715194a450437286f4ad6b0ea41d2846e9e471be438f4eb39d66045479156b389d613a415e56b186020e52b0dd61b0d795abe3a1850d29315ab635891f0ad5714f4b54c303287d5a9e02f9324acf312f4b3c56a5994a0902b4dc0652d355a8e26187fead4314f4648569f8dbe4452b4ed26909864f2444a569b860a05da98cc81b22a203940d681ab0a1e4c62b4cc15b03595a5e90b85a4ab1f1334ac75695885a02caa08c4e728214ea69d48842ad27292c2568d4cad2312f42618a4aad1f11bc238842909bd5a3625f84a5149d5a2e2148494ad13198439c538f88e211b427d938ea25344a438f56038852580c24c56878dfa5a16327871ea51f166c94753a1903645442b0855d274143ce25f806721e54e6e072939aad0711742288490ad03191cad6539981ca4e62b3fc1df05254e669cc850f08f559f621484c527a559ee214867924d717448a0926aacf312ac6a653a787be14c228dc51b274d59de3398b86aceb003400f814eace743c406f5671a7e61362b37c4392acd59b604395fcacd717ac8bd564da40e59341c856698276176601e815483af17640eb5667a0aa04aa6d3c03f1b4d599614c8392acc709c47b95661a2a2597625e965cacbf1464249565d908653c29cfc3cd29e2210c40d939eacb70d8c1b58b80acb3163406a86612c29595e01e81eaacab0dac5b1565382be0d9c0d65651a1f62d728cec58b09ca1c2c3978321233a48dab27c12b0266038c24d8476ac9b1fac8ed92aeac974884883564986a63e42b23c6911f0d59161c58f68ac871d3c7d05641839e073419b55fd89a657f2949c6d7252558fe42291db279955beab79282ac7b0f3424e83f4ac7717ac2f49236ac7300dc0a853cfa4564ad29bcd637296e4de49e756378ca652dcb1ad28b0e3d46e626491b8ac670db492f56318b7a19926bac4bd095635d2ab7c52d2add0ce631c8338ac5f074c7f7562d89a60ed423451b180b246c2b15c8872c5348d42d15627809a008ab12c393257a067a420c0bb075a21029ded3bd08d1588e1518a36ac43020c0bf8241046e059ca1a528986ce057c944561f853e310ab0ec4d522a9586e2d8886cac3301b482a812eac2f16e4011561588521324236558185465602b09d27b072558461518392ac1f0a5c1c9560da5620e5ab05c0b9033d582614c8396ac0f193c391471b887e574438d47a78f4e06a2b02c64d017612ecabbc19f0f321e7440b88892aed4f0e24e93c2a91b0ed4042948cac07147c2c0560181aa11c2affc3b50a86466c0388414abfb035409955638b0a131cab1931a892f0a8c0728496abf7131c2d655f989ae4552afbc54d0b5957d60508132abe70a645e94483890614c2af8c71f0aba10faaf7c867110957b615189e8abd72cb414e89faabd30a7c1cb537b81764dec94855e78fae10628c9c167232557961ec84cd2add578e05a8288abc31db43be508f8532423aaefc643086957761518396abb719b49ea55d9a8664e72432c8650d4511169738444abaf574422255d58a920f642658414a3370e9c8cd55d38fda0e52ae8c3ab0d625512ae7c4cf22a9573637c86fd1a65572e2109566ab930a6464255c7853e3102ae2c39123ae570e3f5856110fd1ba637487528da71b4c32e8738ab8300e493e53e1a7c24892adfc60b047d56f689d81feab4316ccad0553b8b96171c1d4953aa31708dc8c58240a98317041d385c707525302addcc8d1f61402e80590aca753483c3a147d780824ea218ac7d706e60bd20e2c1c5038e0c52adcc03d2b2d5366a6c82e0ab6f16d42db8716ab6b07ec0fe805b227556ce058825aa3270f748c955b18392073414455af86520a2aad6c1dd05254c562029314ab5707747058329051156a62408580ab4f17ac31b8662ab4b)) (q (ReplayFast.packedGroup 6 0x3cdc1318f688ff7175c01397db0ff6218432786bc9ec31fdcb7a4f5b85b207aa79bc25d2fbe3cdc7ad8f5f2302179c34a8f60adeb009c1f883b12dea13b421b81552fc700648df57e182464f5abefc26d04ce3d6abe3c01101b15f16be397c4afbb1fdcbedc651075d5f5ebeb8ec0afb300d49f8413f864204fa3dec7bd0c355f5e7cc82691ebd5f4ebe697cf2fa65f5a75cd7d91d72097c75b57d984d6098479b57d79d825f561308f5eafa75f2c39997d184ba19a2be7d7cd2f963d6c75d82651e723da412e85ed23015f3612e80dcaf970974be380dd2f895f2616d945aaf8f5f1c13782691eb55f1e7b182611ee55f1675d8ec704c63ae2be1c083222d5ac614e96b09b0311dc6c054c7861221628a3c36b27151e960c480b9298e16a2105c7a9112e1e9441080e50ce6451a031cf4f1e72082c73a400580c60012412c825289944661b3830322315f061b18850af7f4cbc29852bb86d64eac95d57bd810604aaa4ac3cd095211ea9aec7030e8138969ae888a9c471b7ca4a4e099c4a388c1728e08aec702e414b94cea7534ea49044825904a206c9e155d7a4de0dec388852f2ec606ea973d2e70e3d1e663cc879d102e222438f87230aba575a9acc33326b15eee18497bb03461e5c8ed92550fd605c408d8396af77046408b97b9872e5ede9588170af6b00bc045801101b55e8631297a0a5df4bbc38f54218b2a138c0c4922f0e065082bd9c57f036d5ec62c58580af5f1e4c8ed920f108a1cfc28185a6af5b1b2cbc357ab8aa64a8abd4c6050c4d533ea6785a8af4f1ac48e855d3a4aa574a3c3c7870fe15e960c6925eac5b153c97a55ffaf4615f42b684d32c5a4d1c09c96fb019a57fc94a57a38afa15b426983b901a611a29dcc58d0cc24ee2bd0c54f08355e7e2438680aebf0594baf571b8be25c6abcec2d324655e6e298840302fd5bd62e996f4a2e7064c388837b06793cce7998f2d07e239ca374c1fd22e61ba2bccc5e10cc55e5e2c483b508cd5e56b5990ed0d5a160289cc08922715e4eaa889b6a2b3456431c80e104b1486690c9208a513060c9445791858a4282bc7c015003603fab77c42d01fd5bb60e781cd06810afe27482be87e710fc34383f2ac631aec9f040ad815a03faad4cebb021239d2a16c36706c22f6a87ec16710f541368268f38a19f16ccb18504d9eb6099475d503999760db45ee41b3836656a2642cc8518fb31f42c2854b0eb61d9c2d6925b19125bb463d4c7d8eb650b43b08c8718fa5bba802c6030c0a0ff42a283c69f973f2c87e90cd0d0e433a7e5d0d121aa1a4c86b48019f96413440090389f973f5c80282631f955e369288cfaaf1703742c690f0af130bec8ec57878b1a19849db578582ca555a5a3c0bb1e46221c3cd8819168e067abc1c673095e1be46d788632f03206c90792ff2eff143439e577d8a7a49d2afdc5852bf55dee1258022aef312dc2d446d98b66181c36c86f4aeef47b4a375775ae5206f2bb9c70306de55a615495692591444637e9110aee30e64830576f85f60e42bb6c85507254f6e28193daaed707746528238aed31be4ba75767a67e1742bb2c4c72d155d8e9758752aec30a3c16c828caebf1534b93d7272df15d76381974eaeb701740ff5727ae4e06e2bacc24305195d5e29e88552e855d5618395e8a7c31bf415493e0aea719cc255935da226210a3cfc7e910aa1e7c907850326b95d460b3807522715d3e1819204ae9b474c96452c5a58a4eac4215697861214f4b4b8390ae97033c06b8022a7ef0e7c9fb56459f2259147c157498bca0f1a333c25d0ccd5d1e3038201840207fc02d8530ae8b3cfc7b482071ea546ce0868eba9c4f009c713806a8137026c8d980eb0efe1f120edc5d503b55d0e1819272ae830dac4284175860605d293bc53f24ed5cfe2a8919b004601d420a573d86e64e32b9dc82528995ce60b2817f2aaa049c0c781b6a27f193437c913f10fe20722acc4cf0ab15cde0b380f1036d4d1e04285510b120ed42698149082a050c8cd80cd268d0c5636f8314a8fb1284a3e42d785ae43b2b9ac013003203fab99c13903315cc63399112ae5f58fc2d4572d8392072c11b4e279c4e0702a91d52323b621142d44d9b9b3656d2544c1831511515e210849f0c9a515c2d45709adfe533ea67811c9e8f5c247a3572bab4a0a3c0f557298aa65c9e0bf804d006253cab0bc1c92c2e07c2b92c0332e47179c0f857218106460411b571f89d613940aa571d82ca48740db8131031e4a02b8dc2df22e15c66a30803d2b4a07c414785b52e2f02ac12d5715895a16a2b61c00901fd5396a7296c2ae27064c388924326a20cf2a9ec2d92a7953bea0994ef02d606fab88c67319015c3e3208258ae1b0aa417e9022a227206c907914699470dac37c87412226328a8f5c30923d55c2e3c9922eaa0b087ca824ff79faa3fdc1098fbc9e8f3ce479e82291e8d5396b8594e504d63c1ab85c27104da3ba2b61d0052d865392b84d709043e086c7c457099ee25c1e1118f66ae0b44ec9f442f78dbe0bdab81c64104a95c060b29138adff12e42d456fda79221aa9e3c593278d5bee09c814ea733139427486d8a653059499496f8a6bf1894044957ea28f11ec23c850d26bd156607a91470ad215b4249852d036d143e287873f1122225440791df0ab606ba287c5610ab2040c0d7447d895a) (q (ReplayFast.packedGroup 6 0x624b42946f0e3e0c4c6428ce70c8e090ca4e474585de144e3b3876319f50bbe28982ef06ea0de41af8745157e2b3c55e97fb05de29c43a2c51306ea0de43a28b5106f20dd4289874516c60de41ba85130e8a0d7c3ec8b528e8b48243a2884717a249548d48ca88e8b05746648cb905fe4a62289c3990ec60bbc1ba83790a262b346638bd119fd144e177837506f20d7c2898abf159e1bf49d6888f23b61f848fd8a7103120c4c38f82430c8e068405a8269051e2aaa289c37906ea144c6648b630dfa48244228f8323b647ec18294432d0a1c7c62280b52d023222289c53d05e30d7ca4542ef8e8a0594941885706ea0de41af82ef12ea253c4ad86df0e0614dca2882ef0ece25aa177c16505de1d14941885706ea0de41af97ab12a225e44ae88e10dbe1c0c29b945112de1564a8187650fa62592177c85709da05941ba837906be2484bfb855325061d140bf923300f2386c49f89632e724ea43b380f505de32d465c85351c450bbe27182a92d36409471a9095187230f45968c4505e20bbc29b83cd0a264b0a4b1c02102a924fe0b2817f1c3601e44a88ca9186a5ce417e8fc120c6409cb9182132065248600f800d10ae13b40aa485790ae059490e837506f20d7c3a2893f0a76248467c8e23198524860b2921d06ea0de41af859f09ca05242a393b102fe56d40a58143246601b4b0b896310be253c490894b2e1a0aa417e910e92c725444bc88e12ff6253249fd28312b6257442f8cda90af059490e876712d625bc42f8cf48fa7138c2c9895112f22584871818928e917ee0e185fb10ad1d165a58165243a4a0c3a287d312c60de43b3893f09360dd4b8e8c8102664a0464a84a519822d6ca3b97ab196132561ba8cbd16ae51dc0a08cac9903048c88b496392b612944b14745893605941ba837906be03d40db81810afa063c24984950a320e9c336955512ea253c46e86df0e061d14097888f016a4e4a5a5c49b1696156407a896b12de5c725a5c16525061d9c66e84a719dd250e1cc9718927f338467984a519f91f4e4ae84a512c9026e5658cb50fa62d7a030c06101360de41ba97fc813701843ae8aab127e322436f97e12922026c07a86f9190232149048843241e2506339873c927f32145558c890a7a1b7c49f8c7924ea026a49fcbd1190924de30286f480c305942a9817f1c3601e4a018c31126e07ac03049378aa624dc49c92a280c30594941875d0aa6557c9198767127e329c4a38949192e018464997392d3524fe0b292830dbe5f8437c893f128a539c4a0493f82ca4a0c36f893f2e724ea47e080f5128632545a549438df2539c64c493f8df2250ca73893ea8071d8c6434c99895632629d4d7392e392ab611b94350481026e643809b06ea0d1c1cd409b99121b7c5a0810718fa321c63d87f306d25fdc55686cb15560c0cb8880f52aae1474296852f02d61bd430f82031ea2026c9d487432b924b6a04dcf17009611cc3368499224e026ca018f5cae231a04b888f8c955b5ffcbfc8aacafff0da436f83032c995ff66448c8518f24b2444a923524122aaa64acc95191e5fee0c495698e0655a2bfcc3690dbe0becb2657f782ca5f0abfad20f23b65fce957920c9c4b12ac3398e24afe30c2490d57ef86de1f6636f87d92591492e1518369225a492a8cdc41b082e0ee48cd420984124192bf6c4f12c374afc2ed961a8fb31f64911c15d0552488a811d0232dfd5fae05d96ff2256068abd0c5a70a0a47e20d6c4af03595abe29597a0a25b483c40d8673095e5aba060d12d018106b61b581acafd3128432686f91e4619ccbf3d78110f951a6a34946eae7721f4a37570582ca0dfc0dc41ad8ce6082c07281ac968f193425d8b46a50b4a143a05475884220ccb9d52678a7e499a40fc0e509520f340ad881f24ed45e68bc9704a3970c0ca3a510f9fc6081c82b41a983064f348e581a8a04744ac948501ba21e0d02355d02d1f7a0b2481142d78d560b5a7e0cfc120c6409c1038ff49f83406c7ed820f1f81406e104821b20355f9691581729d0f3a4c74782071d0d44063e89100afc30dbc63c537380624dcabefc0a121d152d6941975102c652d2beed22f2fb748ac95457cf802e00840b694c4af9340a410f9016adeb14dc278569b85520bf484a51a98a7a505a8a9c53d1edb0574b4d4f61a77e0f8279bd1df2739218600e80210332504242ec31b063a468a022d7df1e6e098c0228f3890b700ec8d44045808a3cdc1318f6d10c209742f99180808b3cdc13197df1e72011479b82631ee221843fdc25d0f7b179c8c0404590c20eac79b826904c65f7c12e804507ce0fc41f68f39007a557416c8ebb1cea3dbc09480dd01b2116c0088019011605540be92368c3705540a785d78a8e48da022c8611e6e09a413197df008a3ce43e78eba808b3cdcbef8045004e08142eb826904c63ce473a822f2dea3d3c2fb87bd22a501164308f3704d2098cbef825d008a16bc2fb8f391d763d3c01c822f2f923d9c73a8f770ff60b0c16393fb1eca16dc8764045840a21842eb8f3704d2098cbef825d008a3ce475d96f5007239d430d885b05b23d823fbc82f0f01011610297db0bae3cdc8a997dd10b621743fb877b075e10dc1028f3704c65f7c79c8f4f2f9e08bc08380451ce95f7610285d70c355f6e2eb97dd0f6d5bd612e8f391d763c5401997e090c3) (ReplayFast.packedGroup 6 0xdbca3b888f13021f843b189d92d0e51bc38f8313128a270c323824301aa11aa465c8e3241e232c49792c913b924be4b2819911c61d7466d48cb8cea454447189650332336c2a983a5204e550c3ae89c129ea21148fd876313c2232cb43871f1292191c06a84712d6a15b4497939d123d409e47189650332336c3b1875d0956271c4f088cb11f606249e3946f09fe512a66dc9af19b626cc813899d2a86268c210954f0eaa26da813c3a519b626cca7c902722a2483c8fc939d121947e60b292c92f25409e4d784a52a4226b266dc9af19b6268caa1899d0a76129447392cb0b49336e4d788e70312336c37e84ff1f4b4f1cb9d4cdb893e1bf466d890d02ca5e4c1b7945299b75014acc492f803a005c0b293a3036e049c07f48e3833223263b3895890c3329c4d642e78eb626da0ccc19905ce2324471818d19b60c3c4b2859302be24bc7d28421204e43fc94b88610f41409e8e788f69f4b057c3b0818d06c62714a8187a7054622ca430c5990b0e218437b87052ace4092497c54b0b325f3c3718d9511a1066617388c919b625947d287190b320c3c2738021003a409c4638585033224ba813d7e90eb623427d2c2e71192238c4b28fa502be06341b18497204e241c9f5502791da540c44e4fa58dfa06342c984211f4a559c3d090fe9f4b1c642cc830f0b8e172c3ad87171f4a160c4304fa5afd22752173c2e71192238c4798f5ba73a241e3ca87a091930d8446448cb8e061bf44f048c985ce336c4b28593120e232c2a58ca7117223240c484e31eb6226c92d8761118e233421086fd28d13d6e45c818905460e4cb1287e90fd602d405d912d23f6231c46885850eaa5ad4466864728d924be3ad953a920f0b9c4b285c70b82397433d890713ba4b2444b927b254e24bcbfb961111612d3629b880e9253540cbfb8928920f1d841878e5d07122d344f088fb0dfa48bc48391db0f3a1fac44483931ccf1a2c38f4b4d861e39741c48673120f0dfc7d248e385ce245c3b0896505ce336c45d88d3002e007400780211232245c1b088e3122a138c37e830f0b8e172c0c49631120e51bc733875b0e2d241e2c9887d111220cc93d84210726244c15195031141238e1d2954511a6052c358818927c2241a173c96511c6409c17383a5169a246ca7c891521f6210c9078edd0eaa247a76ec3651db92d364b288e3204e0b9c7ad8b4d2aa205648fc915121eb210c87a4f5b86c6259425592c4969b06341b185a1074a2784a7c8f5a85cf0b9c47fc15f221d0b9e173923d169a247a173d55102b21b8c37e8593221e0d8491e8843108a213c3ef881b23f649ec38f922507260e4435882fb0602241c47f814b235a2454488868b09c614d41e6934d105e157c1738310a47b53d42d497151222126c84d88a0a21f1bf41b191f92077454491e502799b62302471ccdb11c6397446048e399b640ec46090270dfa43ec88787930fbe483c1b092c913aa052c47192711309443e91788e391f623c40a596cb11c543d6b678964a077259481d902521c74b2444a92352d9d40ee87d90279086211490791db259248bc47d4e5d82ca554266dccdb1cb93d6e4ee940d13a93b76381951e9cbb238476e8f5b204a1c0c770941b1cb940961d289d529f2278272ec3a51cb93d6e29c922f0f2e3bae92a81749dcf0c24bf64edd9dba1bf477097692eae2772770c16f194e5d3c4ea4edd801e05bc01084ed02a1399e4838913122e36642c288609cbb2764a7c89cc91df0e940078021003a005c47794f911ed38d635f943b10d9336e3ad8cda9c470aa41b0909099b75d5c18188f3197b48bc95e9272994f0e9400780212a8a3266368814e992b1c2c61e4c818dc652a49214c3d8b3e064ca084c39846a5c925a5c5770ae214c22b2c5650ace18124b1c0d300fa04ca452c8a504d6099481d48a59dd6097c77048359d9e3b741338efc8fcf162c91b4613817e3972289c03d1eb50de69e8920885ab17c416a42ef8a261d9c1ba837906be0bbc6628cfd16be1b7c37e8189265a5fec4478cb523b61f848fd944306265a1c38f80b504863214323846b869e0a3a177c51305de0dd41bc835f0c2611ac51c8b630fb3130c3e2d2cb0b5111ae289835f06f20dd417786130dfa16443e288a7114a27ec36f92c917a25fec0c487d929ce223c44a89e9145228cc517913523f648d40a0814709c65a1ca37871f2ea220d45138a310c8e008c20f80cf08d51f16289835f06f20dd4177861309861e965a685a88ceb483c96446139456332426186df0fcd144e289876705de0dd41bc835f0ec6331c67d8cff146e4b2444a923521ea2b340a58b612ff632da289c3790a261d8c67f451385de0dd41af85130ec6331c51b8cf70e061b7c29a9454884f130c3d243cf879a0f3ca1342478982223c8fd96871126219c410889110121f8438185950a6e138c0c49111244a0714418946f0e3e0c4c35386b7074618ac04f82470f861f144298427079e19d430993af250d256e0858e66929f2d5c5ac83ad16b924fe0aa80072d8520167738ecf04be3b7223bc3cd075a1084b1e880508ed110640b84408137026c67e49218d76569a42bc6df2efa29c23ecc2ef06ea0de41af8a3914562f44bfd89e9029628a23e9cbd115991d162d3850326590bbe17783750ece33141bc8cfd0e8a4b2444791fb0fc20d7c381839916be))))) (q (q (q (ReplayFast.packedGroup 6 0x1d84a9f420b8eb612920c5c4af04150306060818b12dd12b60228f72894700840a8439d854614e40ccc3032c1a05d20c5c4a3073a06643b084ad09ba0a8c3ad899912922344181815d113230f437b839703163b8244cc9e1001e171c00e85b90b0a23ec06d866323ea271a26ec4ad0ec2066426e89950fab0da4ab0889724f6584226ec73b095a1d844b285c70b82252433d87d509ba23323eac2a3001e005cbc187d525da022c33982a3095e0e947d38e7f09ba23141b483f1225a4ae23eac8c709bb0c0c92544ad8ec2066445588b31292226c3ad9769116d128e1ce84a30ece06644c48949001e00846538150894703044d780c111e606644c9875d13ba557c1ce88b112ca003c2e380210b8219ec33984ad094602ec2d889c2895b557c0078021003a16c406d44a3818222c44b284af001e008478785b109b90e76060839d119225ba1cec0c112ca0e7425184a50ec25fa44b944a5818225ba251c96f0e76152c3b0925b138a23c41b4889724f65da446392a712510fce2a5925a831750e43f640c18182062c1cec8bb190225e20c5c8bb094a03044b08965093e10840c586df0ce6566a0c5c35f093e524495588c101c614f42d29731108503a688996c081cf038c88940c1894a25840cc895107e6128c48181070eaa1d74371896529524f541af89730c9a127c210839d0b52515c4218845109e4544409927b122e10fc4ac889900565994b2990ff01d2039c0c580c08947259448184a3093e16a442189592db225e2251c9790b9616e42e385c112ca365c3b1953e88fb05ec09543f3894a1f544b288a7095a16841d283a709ba242c23e871909460394489890d0b9e1d5415183f31116247c48888490ce6153c2098867280d128e23e85a109ba005c00e80fd12ca229c25685c70b821d5433d8f310ce6247c25189c688fb242c2d084dd002e007407e8965114e12b40cc85c70b72198c46189450dc62604797891b2daa11f41af95da9237244c326891a928b16843b4490b8b42137400b801d01fa259445385c70b821d8c3ae867b12160394489891f1b2e246a485c4ad1d163cc2461c5b90b8e198c4c68995121603943268f2e8fab25143ea876311851f564ac84a50faa259445384ad0b42171c2e084dd0cf626142d4884306d244b24c2c00f003a036c25689c711f602ec7458f0e8fab22ec4a28965114e12b42d083a5074e1d7437187551cba490c26e89b3138a233433682a30a7a1f54b7e86a1137618442a78412928b22ec38c85a1128a32043b44945803a005c4a2494982ca007400b89489283153c20c48f1aac2271a252c4a511e2229a469c8d32abe239a478c8f112ca25044c08017094a007407e85c104063c4c4818f1705d25b524c0c0e51205250645d894112c9252607f955692830ea4273955912e639744bc84ad0b52210c907859f0aa60594a6286db0df225024a2c37501fe5242478c00f004216c2474c6730dbe1cf2252c4a5117706644a848b9ac7e5b3a2d8c91902a112964788965094a16c425588fb06e61b7c45d86f928a214ec45c48bbaa5a23ba2d8c4a511e225942d888bb03062784812940d06ce1d8c4db48bba6b6210cb6745b1894a060c478925112f1129647888e912ca247c36f84a5121a16c4339936b112a48d490485a31176550c48844a586d22514aa18911079a1294a7a88431036483ca4c48f191d223c44814945917624be0ae89278606216248cc3a5001e00842a28589193248da48bc183261523c63ae896512b2238488384ab244123a64b28c810752139caac88f10b8e172c2e085b9122e23a4a9f4917936e557c1ba926111a2056442c82ff130a24561a1839a91d31b7c37c89592abe23049048843241e3a2c39e48b991d214f4aa188b891e30ea42739559118623c4bb4897891e30ea42739559118623c4bfb954325560d7c4bc948b0df2481429d8301124d23c646696cf11a2210c471d20f2ac1232e358886c9187171c2e585c10b7254fa452c46708d2035433244a389464f6244ec165250521b6917879d111248923ead4b1274a4f0a1f9c4ab1116211c4048845102614ec1e68421075a0fcc9cf47bf8dfa3e923b9d1ed1e451856aae95448b631d8c48d446b8da248fa0ccc46b11c625942d8819911a2277447d84ab1c2d06663ae846b0332230c47189af2836239a2d8c6150b622594381853d0dbe0dbca4b4615918211ae23587730f7e0bbc30a47bf91c611ac4b2886d0f7e21b43ea88e308d6259445288b1113a4b1c45b48a5a73a1ea444b92c92daa27723dfc91711421efc48f486d8eba1dca3fac8a51fb23f341308ed28fbb40c417290b08fab0db41b7891e8ee706644b288e308d622bc3b9890d02ca5e4c4d787bf895a1e923b9c9af06da5b5235fc0890c4a523a30ac01d002e059407f81bc8bff4ecc9f545cf874a003c010801d002e2454a7c89188b63238c4b7446b8b6211ac471892f13b916c646590f488d7232c43e884311c625940cc8cdb08d64b2444988210956222c33985cf0b4a168ca7485050a02157c210842508f616c447888ed268e23a22d8c16f073a4b1c2d885ff010a550cb808763184117fe1d289b929f226ea2d8d4772592223c3f0836f0e06071444887d511261b7c912968722221c7c18982af0c961afc43687730f7e16c43ee87f505ee17fc30a830c88d71c0c47981892592) (ReplayFast.packedGroup 6 0x18cc33f494d85ba1bd2460c0372e3d1eee39b88c08eff0f9c6d340a1805e139c27580a12c4d145e28a851681d71eec3bf80ea927324e4135826f04c23f3a49cc9391dae097c771493984c609b47654923a2ca5c6c91b48e185965e42198c3310de923062f4939881f716cc2da867c802f005c00e80fa915f22bc25d84b714b122be52b84c31ae1122e2cd851f091616021cac39523a61d02453c3e727e10cc63718384865f0cc419748a58ed21bbc39c4805827605423f2c2a3146916e689485a48b6320142d88fd504c23f222d8c26b04ca40da285ceb92099128e0c993f4801f003c3ad84a2801f128c060800f0752171c1d3801d0b8216e433e89c50922229c26389610ec225cc3318e9711c1128e06083a90b8e0e9c2e0896f094616c44ac87e50cfa271c4bc849101c603d4266890312ba142cb2e47e58eaa25cc2d88959094616e42e3896f01820ea41d387e5120603d4920849909262574336849b09923a3c29d94f112c2198c42288471092204c8fd925510ce51bc34d869f12a2064cbc2837b129a06fc4608fa307e205641c581768fcb128c06087e512c2132445247e58b72171c4b78973094616c44ac87e512ba12f4a78884910ce211c92a884523f6204c42191510a7603042cd83a9074e10dc3268663115e1264336869b0d3e18643718923129a0eb41f889671272151404194c5118205643a7817707163e8a4a6c64d2be124e61d380c1075212644ac874f1f460e2c74f48af81c6594a3f2c0c1075222ba2d8c4a312de03041d485b112061f94457c4cd2696426c07188c10a7a056c99b88e08fcb16c4481896f12ba14ec3ae8c9112f11afe3268f228b63128c06083a90b9600841d385c10b72005c07a82ef0932124c4e3949104060b04264875912e653f474788ae894703041d485c7074e170425186bf0b62258427084910fca19f22d8c4a312721afc4a6897912de25742d18843241e003c01085b12abe4b244a8411d853604724a6c75d094524e6251801d002e03ec3ae89c68d7f229c4b784c30d7e16a23f2c75912e6193474546bf914e1f941508923053624e44b783a5074e170442392550a9e189435f84191182014402f853d03ba4d244a647e592de229c26180c1074a0e9c2a78daf01c6238474394cf109e02ec3c48961023e13143f24daf92de229c25180c1138e44844b096ff1092219c3ac897301820ea41d38499224219b46d7896089473a444b388e109463a72748c4ed001e00844708151094717042dc85c70b9625bc4ac84a312ba168c421920f22a23a444a880c10752139c1d391071206397433e89790922558427095592a7d128e4b789591d26259c87d8843109e454493d88e109461afc4919107254e240c1b48e5d12f1128e2518e9392de229c4ac84c30b52213c93d8e931d3b0e94a7c8973114e003c2e3801d0b72238448c89610cc63a5e06d91f49d271afc49183012bb93a464b788a709863a442d4854f1b2e256445383a5074e213c93d87891d26038c08f805f2a9a1064953862512453a4e42291fb0182171c2e585c10b72271c890896128de1d54a9f4e9192de25742d1884523b648bc47048a581820ea41d3849301ea240c2dc85c712de038c1d288a511c216244b3853502be4cda747c0c1099219344b04e8b8cda229c4b784c31d0e2124433869f0eba365a743c5a912dd365e4ac82a3114d1e7e1b5879e99b750b481c4c9986f65c4a640c53f21e5258e269896285cf14fc1734c478a724afa61ec26b2a090ece2ef83b2953b09e48c249e18c6648ea4eec2cd2ded271ea6080c0938b5464060433984fa0ce24e1c28529a1270605895de90f3162443c44238746108a4ddc6772cf526e62c5938e935f12bc9cd49958b36580a18ac15f0629264e0cb9588931b0b6401e814e876700b41d949858e7a49e4a4a498189725c222aec9810abe1574b1a9290930302ec221937b102e1584442871e92cb060cb05494982924b3a494c15f0351247e01793d6923709c4132903c92270dfc177838692231d3cbcf413f827e18ea486c26d04de3ada031c063077a243479a43bd8422083c74343b9877a0ee42c7490d84363d42485cff904de3b3a479d09705e642ba10bc21711e6446c11482271d2123ce10b8e8f202e08ac8144217842e086410882131d39086610b8e930432419210bc20f042e085474b420991e608247fb820f042e3f72479c8f32f92086c111901c91e73ef47dc82291f850826103820d041123c62cf85810a4606e2473c1cd00120074055913c919b29ec571947716052326a6e88c7918e1a2c3478fb0918f3dcc462c6871ee1230e7768ed504da3c3245dcc4d188e2a745e88c5091670f9c1f248af9f463dfc1798f568a5f49bc297924291330dd407a949090c3154c9d144dd82aa008c0b3885e894b02dc0cd42e789524e0a08ec0b90239082e16f923681fb162c64a40c18182240c252820b01fa137417340fd894a1d9c25280fd0b0a082c4b289a30942082c25280fd0b0626b4473818312ca164c2c389b30df216144d184212ace223c40e867325fe14349b540fd8e76082c25280c112ca171c00e85c1002e137433d867310c203f445780e51e392186430914b2a062674b9e89a290c3218427684a3801e128a26ec767094906ae0c181aa84171294105897911c2171c2e585c10b72441c3d488972ac2)) (q (ReplayFast.packedGroup 6 0x24546614b0d8a5a4d5a48ac91516195046b0585612d09501e3248004a7eb115c149491586ea2452586cac927ea2bd63ae8cf8956b33943b19403156a482442392550a7a05d46684ab595ce2ad43aa8b0c956b2bd436f8369280e5994bd68ab4a80f1fa43f8920f246a1d0ca3d85a30cda2becb3e8b04a80b0da490c540395924fe6904884724aa46a465953f5ad422f929f0d25523514f6e1b8818d2ad14f66aee87ed24aa019c0b8510185f60d84a1e92730a0a140c88087e8a7870a8cb095185810a461295ac36b0df25bac18487ed240e495428192b4844b089474d5385a62653924e0c9c1065d482ea9394e4a09300f49c2487f8df2482c43f888e8aaf4e1c2ab93888e3719cc37c864d08425e04408887d0e35122e4e08580815b016428f8581091602b2822c5852ac65bbc2c04c319dbe0a24618483585f60bfc54f426981e610a49da426584d2411441a82651ff13fa617781bc9fa75f8ca5c4ee58a7617fa76dd049200123867728edb04da2382772c2c5058e530a76dcecd1fa609bc7f44a579f86295a76ccee51db516c62d88fe1058a0b1c76c53b5800e004406f53b38e160cfa824d04904be41ba9d7cf3f27533d7c12f8f689c330e9c1d48491018136b605282589927060c0ad97db0335006e00d952e8b27164cae54c8f9c5638641308dac99171394bd84b43991e324c5a18c8b258e2f328bbd17703d600cc0954fd5801a007c0aa4fd19fa23f529d2c16302a905f60be971f2a6140de009800702a93f5681b8fd4a73f074c14a8fd4a64f151c993539ba6a65cca79cc0451ec63ce47b94f63808a3d8a79cc25f1e91243679c890d1e9209ac7634f399e72598c75d539384a607649c7c0af036d4e0e1779220a6f70dbc1b98beca64f4c3ca2e87e6a60f00cc11781ea93bb4c1c4ee81f2a1bf517491b509da13a42bc16390de9fa34c9c9bd4ed99db209847e8537b9f92098c7fc53718032002c06c5353801252f29a5c0a5237d37be1638dee9217242c7ea53078b6a16dc9838258a0b34164830507f8be24fea82cd07f058e41629a4c03303d5478e84b82c9218140de8f19036a667108499953378236043c75953178cf62322988cc870536290297fc00f24414bf62c295f6a4bb1bf42dc51719f3a43b416b85b722e2497295ccf9d2572457492e52b9a5723e767c18f7b058a0b1c7ce971b1e7d4be607b9126a31316fc8c452e78e164b2e2c69688a58b221c3cd81a2a58715f40ca919108dd3df67a28f87058a3df295cc03d057616dc0f852998986512a94bd10f188530d661a836f188949e615986aea4eb16242a29236a4e3134c3308470a4c3152c2d6523daeee4b22911d7af245d48860b297752609443e8878bb6a3f351bc25b93ca9d170d849388e8b2edd47de3f09110a21f30d47ad910f165e06343ae9251167d241e4839106a21f057c8fb8b2f1676443c59851f79eb6473c62951f58b124f7a8eec0372386463483151858aa24bf2897c0832e4208dc2f3823e927f5cd449f511b897619347a841e3800e078c55650ff85de0e6a87ac4b7262143ce957871ea193021c992509bac16583cbb1818121351bee37d93b50e3d426e0719316a10f0da4a29506585de4c12831c7110681416e1c987e90fe2415e90792350e89413625d80bb0c9a3d449484e2385f6388a7edc6890d223dca49cc153100a0b8248dc257280209540cb8580918724e4461891b1fb509a641a826904e23f2281ed0f1237d264e12a899304ad40ee32d846e9fc340ec81e905d058a3f8281ec2cb058e3f4a81dd06b1faa0b2482b5039a0b6418c1639086a0634734aa25029833a44bca2644a386f6128a813c0ab01fd40767b78e7d022a3b1280bc5d5044a43aa7fbc4b71501384e2d98e128d831b043574fdd8b1a11b215ac2b50d5d3f3e6698fcd97ce473c5af4fc3808a3b1c7b182651e913ee62c4928e99b315142984a2f945e12f466c4a2f896212e45174fa78a9e10527d2c5ed050646027a8c55f0ac24b9c2214f3783125812798d49f02a53cbe1468a569e2f1504a4f4837a7ae001c41b4f13816a5d62787c00726e13b4e06a846c8e1b130c38642a98eba0aa265ec4b7289651ba386d1dd0b510aa6769870d0e0a1c441ab8cbd05760aa47bd4ee3a8362b0265eccbd19553b8600493529daf5cdc97c4ed3997a1d743888cba9d9740143134e93831a58ca733c5e50bc648da3f1c36d0fc649c2681c0d5268132f63828e93196e15fc65e8d030e924c12681c7111d263b2c1c4837d0e223a4c382838906ae1d1c864875b1a062f6437b9381220e1e848fd8e669a071c4474986f716ca2dbc58c818d207643fa65ece93197a0c0c55e4cbd8e223a4c3ad8ed31a063b5c65e8a729daf1c44749875b1da6340cbab8cb49a072b446818ed586064862769c36119513b2e1b0836717d93ae6838906f0d1a41d274fc2a314513a7691791f722213a5e30483e49d270bec388870507120d5c7c14e91807a5c8a747d4170a06488a745c7df0fd11f8e79b87e2857f13ac15f4e878d163c8a730c70306ca0e4490393db0fe136be6228373176d1cde39b93409ae3084ca944a5984265784a944a578472082461849798c6617a4396866492e708bc730496f87ce189a4b3c5210de9176627284eb0bb125862f886f492bb00d4b3549598bc2189a273c60109d2139c2f093f892a3) (q (ReplayFast.packedGroup 6 0x57b41c9839705d23d3a0a8c0c52a32054429c8eea82a31d54371859d09da1c441bd924322065244a9f815902a2121c977892719f54bbea989209108a476c89a91fb03464abc9778c4682a30dec881816b2912524407f800902a103163ad80c4aa3b350469b88251a794d362e2867e818b5474a9d95430a6a169c42291db018a547a5e9c3012bd12a6e566837b0e22064ca7786e3248619b41bd871103265bb455e8bd30692128c8b982b3049a2a6c1c9839705d2406254dc00f053e5dac54d4bd3ab0e2aac1cb95f317a60c0456384bd15364cd456140c58dc6490c3368755159a47c429a85a7108a44d495f85db075647ec8ed88431036041c95781a3033a5a1438f80b50056157c0c386470c9a03143be87f9075e4d3456289d1158d550ea9d8acaaa7f064c88181bb0a464baaa9dc5392a763bae775815d06065f74662553b8a723bac3aa953119f546e607a91b8aa6314e4441830302ea54bc3c692550c8e193c8ed87ed03460e5c05a8cb5190a571c1a495acaa5f14e40ba878d2a53476c8fd90f2a5d7163c975551d8eb65474a93ca8b2aa62b2aa90c5350b4e21148ed951fa45e2afaa8ec75b2a33541429c8be71dd748247758846aa0b0d9c42854e9af122af2a6ec4b70d3d4b4618192d102e91dd63ba871e8b73193495785b8a9a34f345ed52d5a7de03e4011521f82ba0c0c1b492d4a2231b7ca3e4e3586f65242316c1890dfa0d8490f92731d161fa43f587df23b647ec88883132886489438f82af0c5a02643258e34a57b577495e904ca92f5da46c65067853209743349066a63f1d64668521fad0e4a74b044af5885e191255ac6b1263d1d665ae87630eb11d962a880852bc91d663ac8ab52abe2f943b2921f15e91d963b29496a99f193443f549799ee1d6455a875d0ece557ca4b8c28a95752ac14554c182ce05fa9e1d5f5026147de00792ce9af347dc447475999861d8c3ac93c30ece339451984bb017635e43ec8d8a9af3062432695768eb31d8c3ac47658eca33d23acc7592786339491e8cf68eb31d643b38ab529824f0c672875d113a35e46c754c199862bd45f287672981530e0ee9620a9834b1c67a498181c626026bccd8d1af258aca3754bd89ae52a62508faca93b33e43398ceca7f300cc1444ab58ece2d745648ab527f233d22aec64d0976157255ad49d06862ad441fc3750735110e32684430abe20fa211c5f908452ad65648ab519e952766618ac919ea1d8c9e18cf70a7a32f467254998df2515a2abc6df0aad525e9748d8ca7871d9c9e15495ad0a57bc5ea548f83461e0c090546990fa5a12a2bd6852516582aa1ad28b2d094f0e21b8cf5273b090c5ae4f138c8e3c4a986d3ab1086547428285032619348604295fc987f03d406044ad823216a2121cd21048630fc256939d19a20d848809435278644aaa1ac36122560d8418785a102ca0dfc9c98f910ed21cccbfb8fa3008a1fca9cec4ad048633441b09101273a44ac6908c3f278732cc0b285532aa25fdcbd593a30b76170c0e581c91256416c104539da2020d8418785a10ed20dfcb248cb2852f02e414b96249a432f94256824319a234849e6512b9466361e9e194409aeb15ac2bd84689a431e4c8ed9151108a5e82121c75d0485275625e85b8848733942568243187d1f8e2e480228487090c3ec8a3284871d8c3f1886100da00c4bfb8165243a154c187824293a748bc89585a28fc724545f292c7273a1f8c8a88d21108605046c349d1899211c2121ce1b048627540b29393006222741ad81eb02aa007c01091992e7203d40918d7512873f04618424390c201b401897f702ca487448a8189061e03544a1814113a6273c1b792c9111e1f848fd871f0626191c1219760939f273c4e897aa92870554a448943233127560a089d3286a01824e9c9d513a6008aa1ad2c9111e47ecb438cf6a0b70214aa44fcb822a3d9a641c1892c1530fe256941b1591245638186fd1b1d12b65ae8cc3122a3394a1a946909592f0e03f82368e8b0d3497344ad895a3344a4787451f9628cc67c8cf705462f0a256c4ad0696515c6688c3f1f9628cc64182971ed130fe1a594570fe60a647b4474599f230fc1b483010e892f0e1b4905a895b12b46688bc3291f47945f2547bad9633da5e1ccf919660da417d874587221fa43f8920f246a1d1467b44ad895a51ec66844ad99a22f0c7e587f305322f940b291031ed20c6439984ac97870d3497386ef178651ee5198cb328eb0bec9504bc38b1a19843aa855301aa5964b5a868119662f0c7e5d7f717c92f0e5e18307214e42a434390aa97872f0c49597391f9551a6a1a9468a7934f243f8546d81aa197c14649618bce2582a34d1cf19a1515e36592e6a8ab0dacb325435a86a24523acc75919f150ee3868a32a86b50d457a4d8793a627542d185a91af2126c26184ab1466361c214958f01e64a32a1ad55f17ca1d8c90fc18306e6487c37c8cf6a8070bf4b1751138956444a76ac8450b4d2ad6a0f8be4922b2ad4a018ac9122a3b5466154278dc61d4a960c0cd25813b5667b9209109e49ec42392551086483ca13819302ba14f4a1a8ed519a20c0c0bb839700be33e438894ef2c120a7c6419573187d50e602f8611045608fc61f4ed586be0dec76a8d6aa86b558466854278a7a509c5c496a91649509e904884322a22f948838cd0922b) (ReplayFast.packedGroup 6 0x2f22624d1cf180d27464e28a9713a12b961809204952f5fdc2ac95032d9655841b4888f1892476caa449d18ab2540c4e284e3071227440c497f719d651bc3df888918de49ec5e949d1afee265cbd5835725723412318cae5151d13be27789d10a96310c660863115d606246c48a9727564fb26c4c7030ab22c1c92d8edd1eea2c02318cc4313a213bc6608d89031248bc1b28703284232843c9879723b60e8c3ef920f10521fac1898311038a18c435385390e7e0e4436e8ee69b13310c4e884ef198201fc2a58d892e8230126c4c559230e350492d86812a3a52f469e4cc1998236227bac593111d36262a592e91516156492d8f7495cb1564572925b2fd22b8a660ce872e82152c5ed85591982496cbf48cbe89df27442a58c4300fe518c6a48b112f8214e461784ef0ab2362492d8ceb075a12846be868127ce558aa31cc4313a201fc2a58cc9245e1e74444946f24b633aa972c4d52c01274662192e513a233ec87d884523b648bc66349d193a2548456589d18df23a1c66290fb108a476c89a91fb033a068c6238f230abe02d41d586470c9a53ac65f89d119813a1e37c922f06ca1e4c3ce9527241e22247438740a5cb01fc6218cfd159e474ea0d8cc899d3154c92d83890ab24ca48e380e306be33a436f947d19e1312637c8c491a271934471cf2311c621f2624cd13189223a48e992a6a3df1aec8f794229e5f5fdc2a997ab113a4e8c2dd85c3039207342e494630cc6189c7e18f2ea23346b404396ae9eeb2b14bf48ac689e34b9427841038dbe165487c815f0205310eaa8911900fe54bc67f97f91eea4d6c3f48369254e599465b956918853dd67ba8be8aad350446434f758ab25fdc34093e72c3e3dd288cc07f2a5e33fc03f95512aee55a488c8accaaef1b7c1b4855927ce1d0c4489255159a55ce29c8174aad30da4a9d8a96aa5f5544a978c3b8df2152cb659561240a55a4447830123f63c8ca8186f90b425a143268c85195e504461d5569aed2558444791fb1e46193492d8ac4aa5f01fc8e7854b2a5e27145f591c706be55a465c86bb2a325dbaab4c9752f5554be92d952eaac7135c7d6552f99d61934a978aceaaa301fcaa6c3890ed1550e38097eca3cf1aec8f3553f8692321aa9dc53925a154ae35d871ca81f1304a0748278c32209aa92c0e3035550462a694c2a3b30c048ec48418a6e21029c7c65f2a55201e1e6849d100d4d368ed91fb2821499626392faa3fb12ac7d44f4fa89e08da706c34922e52f0e1bd81930681086610c8f4e976f1a0ca92938e8897112c22d85809697004c0b193e8956b0a2cae0828e8bdf47f42d342eb86022a9a03fc75b00fd0b3617d8e9e819f16fc9a640c5853e2eda03fd53b156a031403f80cf0eaa550a067c5350b4e21148ed80cf059a50b46c342cda79a2842067c7550282154c37185350b4e210c8a89107109e49ec160884523f6476c42385910b3a138c9508d8717a60bb4175953f001e2fa4480880f028e504482683cb17962f841a481dd1ba6033c29842c1a20e284203fd53b156a031403f85ef05820b322f7c5350b4e212443386e3248619b416682a309861a84308855301410b363aa8a29290e28da03fc0c52a762ad403f85350b4e21148ed82cd0583059429a85a7108e154c37184e30b2216749508d8705c60bb417582e906be203c1e58b4b0a6213ac2748579058253bc70642cda45e28aa03fce5d0a6a169c4248867109e49ec2a986e309da064c388837b248653bc3368bc300fe130c350861101435ab437a407f80fe2f4c512407f86f61c440c994ef2dda0504a4887551cba05942a986e30b3a5534932853100e6022403f85670aea02842f7802301ee02ac26f9173068211a41a482cd0cd235bc4618a2697870dec38881932dda050414c82a3053e289c512834903ba55cc8b98bc300e65deaaa6c6e303261c44921949129de45b40449264aa7b0c0417d8c4caa772ad4062953b2a79033e388859d0a4614b40b38023231a092c21680cf0b020cfc14880b30566196432f84590202174433c8490aa7b1f949c08be6aa771f94a9d83612a4d54ee8f28cc4a4cb0dec38881932a7a08da55ac0c5156a54ec93285350b4e534642291db245e5342932d53b0a6a169c42291db1cba552429a85a7108e2024371859d07121d541ab85352d5a5fdc2a9889d27464ae437a8cad00be01e40be8611097a4992aa4d7f70aa64a8c9d185bb0b86072c0e4905b041248bc492553ba3ca1d54a9d95438a6a169c4219151220e2f64a438be8aa775ab48f285350b4e2124433884f24f621148ed884322a254ec5e9953fa20e2edaa9dc6e30aa61bd430891e501061894a5186e32a760e4c1af93d50cda1a8425e938117bd54ee00782992a760d2470581dd039e5a9412695e3034554ee8838bcaaa6315e40db4fcf8ada06da55ac0c5156a3f3ca98875507120d5c7b45531a3ca3f327e7c0c5156a3f3ca9d9531198954ee5f3892d8aa65fdc72e92a3113a16ec2e181cb039224b431382089f9f4e048f28be6956b03141c495c72fee3f3a391c723156a1a72a98c3632a4f4b641c9551f85f61aec1cb95198e3a1faa958d10f18e103163ad80c49dd757bc34f4151860605d495895dc818b0544a938151018a2b2caf685350b4e213c93d8eeb25df0e4c1b08abe9dd7064c388837b29de14d42d3884f24f6)))) (q (q (ReplayFast.packedGroup 6 0x1e8a407c51d036d1f967e785ac88ef14dc24e8476862b0a9c18a47b782ca48742ac80c125191e8e20f84668ed74db4170429d853a31120fbc1650b3e4fbc96a81f7004519c64ba83d5801e008a17ac6f915c905863b5885302c20f54407407f861251fa034c0690ec201fa14bc0f52f0906e63f297f72b8d01fe0dc829700fe0bd47e685352ff232445ec42f599fa554c5f541b9852e0bd403f81b90ce11bfe51f9477148d19c633886dd21f621148ed8843241e0e241bf86ff0f46130cbfc87a519511bfe0b281bd01c603d471294ec8dbb32d4a3b8cc48ce31bfc67e44ef85f64b6a0dcc2f5052e01fc0dc84ef0ce243ec427927b2ff24a9c61997f71b0e28a2338c35f255513bebfc8cb48373059465c8cfd21f6213c93d9755188a5fdc0dc8a38852f01fc14b84ef0ce243ec42291db0a6a1b749178c9117b519c61c484ef00fe01a41c2834b052e43ec42191510ce21c061b48f908ce3441c5f544ef8ce20bd40b2829721f6213c93d884523b601a403f800f2a921bfc277922f0f6e28aa277c7010986426c2778c788e03289c51583652cc91bfe87d884523b61b769178cc8894b1294bc2467180d21c2c1a581932a720bd414b86cb00fe003cbd586dd05861c6437f978706d2361c29a90fb108a44d495f839f1086483c4518a310dbe483425b86708dff43ec427927b06d259946c38a268dbb059487d884f0f1249ec42291db0d9628e415184c321363224bc38ceb22125334071805f29220d7cb589331278231141d5932519c1129661f97aa852f0a5c8e78be6873b1b7ca05429785ea01a403f8cfd001e25acbd587e5052e0e74662429792d6003cbd58a350fca1b2c1b483930fd21fac90791db241a158414b9291190a5e1c67342f585ea13b40a942f58dba0bd20dcd441108a476c6c3819d06be06040dc42f580fe2894034871900fe0bd425246dd80d21c6403f8a2505ea0da41a586cb0dba2b2c29a976d096e561c9738ac48dbb0da436f82c30e3222f445f8acb0a6a421c338c40f0e021bfc33886dc85eb0c0c0ae885912da25a417a4a25959e0c0c0ae885919f925c63049144920f4e045fc47b785460da43db85352ed91ede1a986cb05460da41c987e90fd6483c8ed920d2592158437b9291259634ea3d1d22f14765fe4524478382ce01b40bf45fd983e513460b42b38e161b8415986c0894b12941db459386a6376a252d0fb108a476c421920f2fe643ec42291db092348bc57643b795d22c3c0e3c1c7259107561819404838f1e54447406980d2071c0ea962300fe331c67f839d86ca549a0eac1d50faa075403481c705f33a1c51541f7aa6243f20eac0692aa201fc68d81d5054617f20eac2a307120e740b2837f26524c14071856d0302498424d911700be047c3c1819c82074e3c238846d076e4d82034c59300fe01a44838cfe80d301fc0e3955118de164c67f8a3712e201a41028a3719fe25c416182a309c60e241b486df1b120e1412e81dd17d2060c3d1935b281620a43c99187094a4d7c66f8537020624fc1e882a705f207dc3db87ad03aa3d02034c2a30dbe01a40c181ad25124d6ca0583010f2619b46368491252231a2248c4e3098e10a4b3e849118ce0f2c29b810280d31b7c1b482a3178e3124953924b0fd21fbc612920f0f0a1d0c3368a25184212ec88494cd01c601a488f8c18944b5d94b3e80e3281e30624b8c1410546152c8e3978502ca0d7c9d1814700be25c49769139295a3aec7b380bb060231a24b8c2a301c6003c4b88cdf25aa1304678811f225a1e0249fd36d1c15164e6379551038e164c3ea8a25127e28448f38a28927f152c27691c72f0a55841af888f23de47ec791864d147a57ec49f4a25944a558444a91df058128968e395612de2223c14f8299144a310c5134edd8a6244ecbad4d1b838e01fc51c459398de55440e3807f14720a8c68d8edd2702164c5fc4edd8546471c1af83930fd654ac65c4d1b80fe071caa88c6f14720a8c17b85fda7022faa17bc2a3238e0d7c1c987eb269a31f41a48f6885eb1654271815d0a721b7cab9878b105e0da418187d105ee17f48e582f50d4e1e3489a920f2ff2550c9064c6f98de346c5664d8986d231f41c982970fd215849134d1b838e31bc03f8cff1a360a8c6c44dd9a4a61bd26c4c3692ae60c0cae9406586160194bdb95dc9a3727c41b4953a98df071c6608c6e9a2f02e4962968499835da4af696f098df071c03f839d1471310e0ee834923f6476c38e92af03461ac438f80b51c16191c1948290873b0e7456749d186c2332236ed0fb108a44d429a86dc920f5fe465b46ddac3647c22c9c2a32a3d13be1b28d86838f01fc62184ef2aa2071c1c485930702560c36e890713a1315eba692a693a327447c28d9518930c045e349d1980a476462b49078aa60e247c8835729860d6236ed1cf185d164ea8183890ab25fdc36e8cff0df61c0c0c492c928ee223c68b85931a351f7e1bf92ce8df7350462b8673053e0c041b486df2a6a0e3a36ed503138a5eac0e58f2f2651071e2779551188601fc27189070b2a1be44e8818906ca48bc4368e9d0f26476c3ce86b30d6e071c3ef920f10661fac4448313265a0e8c1c98f230df6027c36e826322de37624e8c9d125d22f6a483c07f188613bcaa889d10aa60e241c095831f220d5c1ac8f85189201fc48383012986) (ReplayFast.packedGroup 6 0x1564060854b0da2052c92b85bb029a4b3c567895f86be4b4429f9122925b05dc03484798eb633e20bbc2d100d205dc23c8719204a33f467c84e50b1653e401f89c9028625d43f1c165243a167c0c9870b052e5cdc2c087e3086923ce49784911606476c422977885671c2c0c9834b2a720aca391c49f27910ace2cf858b03261394a7c803f0d92151415993b727e245a4b1d92530ba2187437a462d8286008a248c92f0921172e422862c88f305dcaa641b9896e16a442291db23f6172a0bbc75508f20b440bb892d07120d5c39181b911e612dc35085a92fee21148ed91fb0b96587c7b448f3997e440465741b995965fdc0dc953d072e1fac6738cfb23f651bc66247238e46276447947238e464824423925523525d5c680492d829615144b4892d0d42003c562895f254524b64968aca92d325a44c789d993b25d5c66349d9a41221148ed853d0b71263ebab8cbe92d31c8c479ccfb06063314a37929d24e51c8e69d89691b0511e60bb82d123ca1c8c23c8acb15461a8625b85a9108a476c8fd8acd0b971934879447988f2172c904884523b614f42dc9209108e49548d48cb68b9748244239255235232ba23cc6e3248619b42a28ce708f2571ca9e83970fd61fbc8ed91fb10ce172c30886f50d6255d467d45cb8d421a7421ec43d034511e6673871106f6064ca7786e3248619b4b7685cb2b1a1b0c36686ef047e021c181847921722764b3844798c9a0c0c23c88f3221a54022e5ccfb19ce19341c486e315361c441bd819329de490c33696ed060611e49ab910d158605ac2df85c50b964854ace867f20aa263c125831f2cfe4cba4c7d4f7131d11e632680e301ea33bc21084a108f254a440e4ac38e220dec88682bd09462f0c13e88f2954f124c06048f391e640aa54dd24323ca0d748b9863f1dc2095a4c7c28d03be4cba391c2c30e46263c55191e5096e16a4427884924f6219c54d4aa3a3ca2b124c7c54506f61b8c921866d0da2263a2dcc4b70b71263e4c792091092219c37186f50c222a8c25b90f5211e321a4c7c98f15470d24b22498fa412213c93d83032c1231fa391c6d10a8a479467d8acb06f6339c4c795c706060e5c3f788670fd647ec37192430cda1934391498f8dc6538cac583030c9a42a48338349190905de168806919ca05dc4c78aa3198644048fc8d1e9547362c6a1946f1543221c3cd922e931f01a40bb8ce51476263c5509209108a47ec67b946f19852a865508b0a931f154c72e89cf23f2263c9514aa1a3f22b9a51dc06919e905de37192430cda1c441bd91e50326339467a94ef19ee05dc5644a258c9a53720bbd2091092219c427927b108e495429e830302ba0e5c0bb943921e90b461f982d093a30e241bf89d11f21276e465923e939324bc56742d1886e01a416885532fee289438c875511464094272814b29f25b7443c814902861ee44e4897587120dfc4ba92ce9393059490e859f03260a5caac97372b6a111c01185c313b6272449a862723f928961c487692fee05942a984370b3e0e2437191e5144a13940a58edd06ae3d4c95c8ca9246648bc7bd91db0fd60b949394a25a3ca090c5128d43125a1bf4493ce8b1a390b4621b806905a22a8455189272dba1d545878a3b15d92a8e3aa91d319f92a862c684370b3e1d540c9870b192a228c27286c929f25b742a288792ab24a3c8bf842b276e527cb3a8013026e494c298893707c918b690485a70a762bfa168c2d10c5a55324b5d1db245e1c746a4462d886e25ac3168acb15422afc8808abc95431b44523d23f157e28ee91791db108a169c29d8ac28c5b24bc3164a27830206724c8d757195118b621b896b123218b42c48545132206440c7949f0afa0e241ab85892df613ec01b97a3007a289c23795c90cb252fa4c8c59f086e25ac2c484e5123218b41548581085610b48cb838906ae21e42a286e32cea0c0c4c886c309f617444eb8a272b8e572465280d5051e0a2422481df265e14c430490a5214e1a3485549d789a65b4a4c8c58909ca16048cb9275247e45fc2278a27051e5722316c58910f2151427286e30da249d491f899103020644a0e8145029a1514272859f0606289c31695c72b924cbc94a81dd289e14c402e82369323167c49786e30606289cae395c901aa1bd430f862d248e16048bf91972ec118b603489d70c5a2642513c1990a7e34d44b48d7a92d701a445e496980d20c0c31648bfa47e189a168c2d12a990f068b4866485a3064c21b859f00d20e24371837b0e22490cb768969018222fc49384e50a8a1624168863b12d619fc2df86010c161824298932f00620f0401e923708321ac4b528217154e2aa45508aa327a253d2493c243161122fe1bd8969086e01a445f89270a8a22f2512c2431b15249e493896b81aa03b4216824b2265249e4b5837b12d203040c987112dda1b8c921859f12da13942c489270c7614f433f86010c1214c499780310782106466e496d886e22f24b5c711032610dc2cf853f117a13942c48581085a249e371859f09ca490c1bd89690326162431d867f0c1214c40b581590b7e1c4406096ed265e00c401e92952d4a249ca9e95c7256525a607a8b0d237122fe1c4843700d20b4445ec24319e90b4637192430e22064c2cf84e50b12160431d94010cfe45cc5e1860106ba0b442a286f49147090c6c647a38756)) (q (ReplayFast.packedGroup 6 0x2b4011902707ca0cb418e80950bea18147a98f5f1ef63e5c7cd81c30c5e09248918cb912ee1f0c30b82ab10a501963ad8acf08f212c42488ca703261d6c2cf806513be349c1518309072e5ee43f5806723b635f40d184a501763612032c1930eb6167c0b887f30fc65eec18182a3072e01940a8855d2f721fa43f5850118d6017c40d91db093e18940d1957f021236023f9c55d1a311f8e0a8855d0a7e35ca0b8cca702e21e96b3a84a482e30c0c0b886b10b971c743f595dc82e321e42c18ca709ca152c78b9675002604d409b86fb0a6211ec1f285f506060a8c1cb81510fd61fb429f91db23f61c7492a8d11137a26fc0ce92af0e3e1ae435a8171030e501a258c4910eb612c43ad8ace896333fc18185cb0aba57743f5934d0962327a2e5c6d1247e0c0caee81510fd614fc9a68c9b09630d247c144a58a9613441da923f0d861bbcb68878e89231d6c51c42d182ee0b4424884a50b2628ac1b48d86894b28d4151831089230b440bb80690922129415997f91d3e0c461b48311072512965198cf504865bfc4218845241e476c90685612521124625282d085d7459414642d182ee01a416882eb0fe61d5424887a5029653e41d585cb0fc612c4917910123b6346442296dd107a34422e5ca492202290a248c7a50eaa124447991db2dba172a3f9ca330eaa228c6c68d470312408a3f1c0bb2dfe408c422855f102643da258d4751a090bae16884b105d51a86a0d8b10896305dc25886a102961f8c0a587f325420bec65447e39456440451446a18fc61a843f9c3611b0d1a863508abf02ba531c4c846a18fe618c43508ae28fe71b444978a468fc728acbab91010fc61b444f547e394565d5c52386a113dd12c62588cc506c20a8ca9344b182ee28d2175c2d100d205dc5198a3b048602ecb7f884523b6510c0cf911b1a890b460bb806905a20bac3d287e305661d5425847e38eaa28e23d2c75519f9123e02c848f204d1e5689d878f89ca21e42c48723a2825d9a37dc6e524a6450499f42eb80d205dc17586fb0e465fac0dc8a6a8e4729a42ae8d908df705dc37d84371c6a1b8c9219481277612dcb218f5505d23e1a37dc177086e38d43719243290228d415184bb1edd0bae168838905d61da2258d2a105f632e224fc55f25e511ee94787152282494c9d342eb8a8a13940c9859f0dc638d41bd87112486038cb76866d093e0bac0b28e5d0a620f2c247860922da452425886fb2882130c421881b08f6338a37dcd7f1b0612bc23d881d10464d3493d8c9d2bba383417d8d1485d7127c71a82eb19ce2b14318c30325410bae1bd910302d6064c38896ed0dc6490c48c82ea893f1b8c921866d06f6064c38896ed1c6a038c2a284e50b3e127c0b28e5d0a620f2c247860922da12c452f8a5d095650dc2d444b18b1221ba24fc37b03261c44b7686e3248638d4881816b093e24bc44d82eb13dd127e1bd910302d6064c38896ed0dc6490c52f88b105d721e42c488f113765bba168c2d10eaa33e2168ca3312da339405d82a30aba363c6c589811c6905de034817705a20bacbff84b12bf20fcc2ac87610c620da424f97f702961beca3b8c57189d18c639d89c50a960694ab0888f0f2a2a5c31844b180d205dc16883f30ab21d846728cf72fd233b2175c3f30ab21d8439d97ff05d657e461d8ce9093f2c1c5808afd06d24e32175d7ff0ec21cec1758c3b19d10bae61d8b0a85a305dc03482d1093e129417594f9074a12c439d838906d21e3c39197f915a225ec1bf89488f1f0bac25883690dbe1e3cbfb953d2c991e3e574947715b1164e1b2872285d712c417583690b261c8e38192228b27052c55f43118fd25fd43f542eb82961b24574870303120da436f964d25920bac44788970fc249ec1889665054e164c55b44b18712129425882b329f200fc2cf84e503261c2c2c5858101fa0594bfb973702861ee490e87e3004645fc22781cd2a723f0c1a687f28963129415997f915790ace07e834b0565129639d954c893f5ffc0bb42b38da2064c272859f0e160acc2c594f922fe447221ec36519850c0618482f5a40e1e3c1c842d185a20bd421e83890e760dfc12183690dbe127c2a981652fee06f4a4480f52c9a0304180892b2aa9127e57387a51cc212c424f8301128d10f617a82d1139a272c5848d432f561c0c49342f586d20c0c90c82d12eba350a168c2f506d20b444b68ce519ea2b2414b8cb319da1c8cbb742f585a20c0c1b4923112450b46168870b03260d2ca9c84a52ffe2b22168c2d1087a0bd4a3d8d1e85eb0bd4b658c4b2fee2b5a21ec36906065da49188d8a85a324b416889cf16150b461b4896d19ca1cec37c82d12ac25ebc447889523f648d438f843d0b51251e5828aa5266a2bea496d76919ed248ebfc8d1c85a3272c4e697ab292e2c220bbc38905a205dc3b085590eb624b46758923128e0d5c6e8895f19920624b8586fd278e33ca4afc5590d024f9c7cd494785a205dc3ad892d1246160cafc85590182152c1c486d10fbf495c2dd814d0fbd248e67595f90ec20c3c0c9896912be2b3c2cf854b0ec2160c0c9897522aa57e4272855901820594bfb91c72f0a5cdc90e814912462704092890d051a050c4a3802292eb1394b1d916a92bf33fc181858309ca167c4af86cd22d619347c5495f82de160c78b895f291125a618785832bf2) (q (ReplayFast.packedGroup 6 0x2fe417d85cb05221bbc38c85832a06452c16691551f123e0c60d864d2aea133c30c8f8b10fa309c5e4866b103610841e680832c9d031638c85832a8a0eac06282910546157418882cd17f20ed417d83372bba1fa43f587ed1036476c8fd880903464abc24f80b50e3e191c1559265184d0aae26083cd268a11d4084868707ed03160a480c522a906e6aff84a481b7473c06d40f7810e44c206dc05900ca1d6c5f597ff15150316aa284cf09ae135481893f1262a16cc2da931680d3016403480da80ff42cc7f882c92121019602c807f00d2031403280f7239e1d540dc82ab0b265fe45f642ab97f2440460341b985565fe4482870b29f200fc1d286c90b161514188829f05322ee45e68745069a4ddc39c86f52c7606e2155c75517d503de3aa91cf17ea5fe46164065818a1d5407b824300ca30ac1b4824317e612dc24841b39532506c60340c5818a06cc06d41b98cae494a0d9d1cf02960bda06dd1cf17c9031667a82ab17cd01fe0348059018a06cc03f80db239e06e2160d63f288106e65f381b90522361c95082a306d20bec483429194462884b658a1283732f9c0dc947517b106e615486e30b3a2f9c5108a130372440450d8a150522210c8a882c08523162444f88a109ca16a42d184ab143228748c981492dcd01fe03f82910776060c88387a123b6067c8a88843095a4e021ddc3672f124adc4f54291852201fe5f383bb00fd111618492a0877718c4a3a8a8c80ff279403f8a1285f31914b6f856923c10b469048a8a82ef194c05f963728ca157c22240c580b205dc0d982d105f203141dd843daf1232da1ddc1b92f120eea204d63f0b450eee4a58caf268e441cb308cac871b057c29d84bd0bfd03161c480c50ed10cdeb658c1a859b308cb658bf0818b2fa41c48bd9018a0d5c1be942d05f6428a062cbd90552151423582cd066e031404284cd0dde47fa062c4090d9a1b0c35880c50dc64f54377866d071a0eec5f0438d8992240c9f988fd121e0bec25e8619216d0cde0dc8be109ca16249478149144e10f48ed88fd0fd62f4a166c46b018a2f641c686b1066e0b341af951907250b3635886e327aa1bbc336948d059a0eee32684b71dd655d219bcbd908d60e3436186b101820aa4371859d0a8a13941c483bb06be4f54240971b066e170c304853102c6059ca808f9d06ba05248c680230496418a19bc67f229218cc19b847906b912061668d6f279655d223cc0d505190e36371854503720b3491f86f50dc60eec1af93d50c020e32235cbd9010611ac242847908121b3436186e327aa1bbc33b8679224a380c240448581062f64371859d0a8a18948c9848106be121420e841b093612462d4884f24f65dba242c083047d12061549413047d0cde19b9479067911e6235808308f21bbc89244798dc62f641dd835f27aa11ac04185450dde56fc2ce84e516965404272859d16960304041874f2292418c0cb9049004608fc0b3917888d72f643718545037246b437a861f071a020cb9682a902922f8421ec4e50b1213242149275251e03cc1d2918c871b1b8c2ce854509ca2d2c1c693d508130d7c1ddcbdf2ede485c2d1438d8e9e19fc8a485c5057a418c51391db108a168c5ef42cd983a0b345e042f980b206cc5f3978919690b460d9805905a20be4a0f94e885f30b4417bc92f15150b461488be6836705dc0a583890ed205dc02c81b3239e0b445f486d105f22a3c8fc8a95247e0bda17cd4d124110bde4e98a9285a32fa436894a31b32151437197cf0dea0bdc54586e30a7a0b4430093d506be0314bb642f78a8a1b8c37a97cf0c3e2a2c168d209108a476c513853d0b7224043c78be0859b12ac9e48bd2836705dc0d982ab82960a46a828aca836701645f341a9a79a06a48ed85051da905de034805901b505c625b972e81ef30a4bc48d1c81b722f467a8be500cb12dcb2585a880b30b443b082d102ee01a41c4805901b601940a5875b06ae0dfc38089d080cb33dc3ad8a3300b2152c23c806501ee527206dc06902ee0b4402c80db02e21d6c51b8acd2ffe3524588818905460c0c0ae8361071a1fa43f587ed0fa2476c92a8e8f252249dc6938d8508d635f20b8c2d101b601a40bb875b00b206cc3ea8171052257b496c92ee852348bc8ed87eb2e8505c60b88aec83671d6c17c8a3882e305c418182a30d620e5c4b587ea82e30c0c95e8d3f27b248fc69c40db80d233dc034817714660b4402c854b0eb6036c67c80f7968e57ec67240dba93a28cc67c80658df20a8c21e928480b3152c2cf819300ca13942c1805902ca471cbc2814922aa052c0b880f709021214afd95650366036c197840912ea0c74beb86eb18fa55148b2829082e3160c0a484e501825e3c05683bb227212948b581f113825f2c63e828b051a0c74a5240adaf1e03048aa858309ca152c26d88790df610248bc80ad065a0c747bd8f5305ca3e0a02cc05902e25ffc566429d994e1e920e1d735221905c6660805880cb01640328cf714660bdc0a8d24f059a5bc2032c05900ca24b4585406594661f5402cc75b00ca33e451c805919fe471c1af81650eb6054489c829d07261fac8ed904d19d50546bc2915502ca05243ad84db27de03e40a1867080b35e148e391550b0624440b2814909ca064c3ad830f0a96167c43c814b25da57ec060978f2e6a1bec298917900b2) (ReplayFast.packedGroup 6 0x46023ccc6ff0aa6588237fd55f04ba144c37f834706e60e643cc87a1910631c23ccc1d305fa3fc237fcbc505fa4e7a33bc6770ec6241a33bc0811146026c33b86ff0f421e6453347a183061be43cc963714bd1bfe4878823010232d233bc08119f6020451a86770306228c37c9457013519de4878907010219dc50f955f0dfd19de48789070102228c04d8cb5017219dc3ac87d1284621f44438503241e1e6c99681a106be06049828be68cef02e412e81490b1224443d0835b0cee51dc601467782ca19dc7688ef924660b14779482381022f9c48380811046228a3ccc79919f52446987945d0bad243e0408aca8cef167c33b93d72f65241e17580818ece020241bc64f0ca22c02040c8a3013602043b0883690df3adc7648fc305920c7c75e483784ba016441b8669120621bc12e835d00b221fc4838d5a90df016412e835d120a240c487887f10dd243e0c1805915ee0c44578490584ba0164482483780b220dca818ac091fb04eca5c483780b220dc52988838c9e21fa41bc6310f33060ca4c44f3910627b2040c8a301361b3c3b088fd04ba01641ae879917de304c60786f928461aec3e885030a6e21f44438c09241e20b439e84f30cda0eac3398c0d2baa4d7c88f967d01024d2499e866929c91e6612e835d00b220dca8185590cd2240c3cc8907817e3f4c783479980b2356c6838ce51aae1be43cc87d0906f09741ae8059106e241606e88f30cd23c1c481c64f0ca2356a41bc54b0b0a57ec2d6849b106d23f63b0805917ba09741ae843d02ca05248aa88fd2a06487433480df29c923f624d825d06ba20dc263866901ba539241bc16504ba0d7402c8903017220dc3d495cd292a19cc3ca94771a1120de02c9785106e23f2481c05914a6293c37c939728d123f641f88fc91e7016447948fd8d023c22479c0b9017e293245ec0cd10be058c0b392c0914733f43b3870090431d9c65a409b9146208404d8cfd0ec6060cbc646ff8dfe29a2458c18311424d6c3c992ae91470bac410c761104122861b9969e913f0164667489b9a7a34dcb9e8d409043026c3b3882091271574695418b8306062a441c18300b2062c2ae8af32bf62bc2437d5031ab6573cafc8d532e7a358a410c70100b21f8e9748cd48317062c33981a7135e1444410889326d5026e04d87630fc6026a41fc673199d1e56b718d2c8c5f10a4bcb40b780b232ea056d1410c5d026e05680b70ece2f9c04d8c848eeb0d141cd409b8ede05bc04d8cc48edf0d1441f471da69e499a38dc4e50f2902de05680b705d51ae62538556816f1b6405b86dc8aaf14fc2ab40b782de02dc0a946b580b2334205bc0b70c63016466a40b78e02160c02c80b7053a0f448a58a2c87a301641e88a4b1a9615646a6849f89421c6a1e8c6f900b214fc1e88559093e29322adc53f0df2155e33983cd0aad0f4629f86f900b20f446ab849fa82e19343ba43d18a7e1be433983cd2712156c94d429d8b3205bc02c961d28ee29140c9829d149614fc37c858300b2505c3c5878d241e47eca6488e90e3e02d43188a4e816f016405b855d199902de38080b706ae0bfc7c140b782de16640c9829d016e152cafd40b78df2016405b8d4d0dbe23a433984af111e224424f9255270e1404a0b40b78df2165402c853f10de26944d4815d0dbe505c94d878b0f1a156c0c28187241e20bc38e94c90e7a17e41e886b50d7202dc3b7486f80ce041c0b786730d024dcc73f48538a72220a3f9c78d24cd02b605687630fe5208ea3b955f19891fce05687e38ec20baa056c0ad19091f4635d91d08f53016469894771a151e96a3b8c148f3347b447446dd80b232aa056c0ad0f321b7467e47998f3202b456587a1aabe2f9a3ccc0ad05d7016466940ad815a1d9c1754751a8ee2afa175c05905d61d445fd8c1528ee2fba3a8c37f00b24c140c08cd719765dcc65542eb80b22b7c569947715f102b63b3805917ba0164367854d238e5e141af80e3015a156492d875105d6343468491111a0d1d466b68d632222356a175c5592f0a471c38086f90a9a496c071835f00b24eb436f888f23f654ac38f91d10c8e1ac41758ce528fa357a175c54d24b61664272858322aa175cafc89c1024a0baa380c05919ad02b68e3835f02ca5e142a681930b3201646558cd5145a335c9d6855d111e3334a9592ed2bf602b466846d980b22f72367c05915811b0606080f5138d19fe12e825f04c23cfc9fe8ec08cef03742c496e08933167c1d383a90182531407a84990ea206f2338c6f92d0919ae33991128ca758640984249a34e0922318c64724c918bea22833c87c338641f046178d9e538a30ac58d207517fe06a92708beb1c445e145cb84f64d2a2dcc025202d164e38992788a1f1b8436044db8246247a258c5d518790f3e3ac8b8887470e8c1e744ad8aa25e6a254c5bf0db112462d99004891316542874485874a52d2087ce6b2b52043c4ad448185ba48fa188c653062111e60b3853088d718ec244443da61e18521ddc0670952048219bc1932bad0c4605f8799296d0bde1898f130e3d0b3615192ba85570d8c3d340db8a361bd2062d5d12ae901a68a0901b0ba101969458a2680b30194034805901b603141558761029610f2155d1070f52225c0a595612f121d6c65c4291858e3d92062c0c50ec22fa2062c75b02961c6406286b12402)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10e435a48a3963a2e145c785590c9a3c8c37c8b87131e228c43e4c298ece2c346148c2298771c6463d866901ba193c4798efc98572954526923d148930a6666855d1475308e3b38b549843016414c8b40983f0d24446866917ea3dca60bcb2128de2c6a586cb0d07e6305a3d3c64f05325994ae187a6983b0164ba78a7097ab01645a08bd50ce1305e3ad8adf0faa2ba2601d6f117eb016414c82a313f12f962a58059162e0dac5f24bf380b25bc415189ff1b2a27d25f7c0592bd52f9637c80592bf638ec9424b0d8eb62f9457440c5a3f603145864bed80b22c5c95a8b5097cb2b7c6898ae697ab222493d8059162e51545a04bd380b22d8c5e6cae71787156402c97e916b51f5602c87d513f52f0602c8ba316d628145c4c2a306d12d1e44787eb00b20c0cab095dd14192c3602c86bf2aea2dcc35d8bae96170164b2a4b0580b247ec06286bf09762832062c64d23f603145824b0980b22a144f186bf06d65602583c67319452c1640991fb2be1122e193848a960319cc2578bd489df19345804369aac20da427747738c9a1dca580d1fb1e452bf602c897695f712bc98c42cd80b20b345054ae98ec22b2217ac36b02b6475c2b082f495cf01645ac42ab82b60aaa2b1c183033a1e5c3ce8829111251cc2b1490583061be4b1b890495cb060c88a4ae380b22c5a56fc05916c52b6608981191cc9045e08b8eae95af019c6654ad3982656146984ad18a9a4e8a564c05916c12b0e1b58b16956f01645384aa780b22cb2552c05916ad2a8e09e82b892d34b743579104875335bc4b443a7874e0ea4553422d8c7208b441d4a9b802250ba54bc0591ac12a366fb8e2904d636aa116c70b123508ae115907120be08b474a4a69800e5f1a533c25d04ad291e0528277285528ee5168a1f80b227ea43dc04f10f528760af8ee481b3097406c405380a6272a509c5450a9e458a4fbc56b22f927be2b5937c88c3113c23049eb99a6276602c8b5e915f130445749d1a9b20aea112c4292a0d088611090031d1208b47f74221844a08841118ea4844b089485349cf89ca33624e6c0110012023a40fc81f1625272e2cf97be837f4cbc0df460b815606d408240c98472182c02840c7a21e2cf2048c039008211ba000c0c700020322046c08d0122154c87e422b84563a9411390a6845708ac1148e9a93930f9c1e249bb809a26ea4d7c411135d26fe0128e1d0b7126f601781291c2103ae001806a8187025c08680c28097025c6b8804b01d526ee093808c935f180411a92e281870fb421d85d3018526a636f9578934b571c66940938a9e024a4c8cb85171e2e1c9c68b82931f59dc5c7436196aa0d845a9498196aa25de5a9836516c525b65aa82a313f525ae71d8b6292d353fc6bb84b31afd19de33b8cfc92bf4aec5d5481f93ee29bc59b881f16650aae0c682aa92b718e48cb80e104b52526b2d8b54928f51bca199228925f0dc41b58d30911b223463e865117412236327888c925b465c8c1492b976219345cf49278a9a249cafd80c0924f1534baf96f92bf65e3a491c5b70b8a199248fc6410e2d243e02c8559107e4dfa483c08509ae55ba212c14b02825eac0c98425134124169288d5a8f6f383c60542ed8756017c18282ed18ca200c89883eb1aa90bde0c492c906de223c8ed87e123f60bdc0d047018ab20fcc6b18d5b0ca7108433984a10e0111de9df8652884b153444e855902ca4e8cb9b81b700be1edc07189ab133611dc4d343d38a72138c0c4859525924e2444783cd07a6476c89a88310342311c212802b27ed1e56696879511471284bc047a3a47a339238ec0670a7e202492a871c8ac7138c62387a30ac510e6271818928de21f444388330f3620b40d08439188d208e0ae8f6d02e6499c632805f264a355240ec059247a302a3d4d2c906de35e2123d2c906de091a380c59510622074447977f08e9062e02c8bfb148a34c40c58d2c87a301147cc429d80b202043b0876319a5026e1358f3e8103026c04080db053a32d41e880db0136020414e88230136020406d829d02de09743d48669248a3e64760864f0e011ea612e88792d7a3cfc7b4825f04da3d7cb5d8f988e0302fc6c1443d84ae01121e8c0810136036c3b4829d8ece0164655816f02a61d9c2c18701114610f43d486f91a2e0a74482914b07a1228e380805911622f72425c19d0df250d221ec70102de097402c843d2c3a15644818669107e1a0486b443d8326097421e858309ca1664482887907823b849b194e481b7036c42587630db9212e04d80db196a09743b3835c90471d644298cfa8f4313e48b44799ac760f0206dc08102de054c04082ff013602040b7825d1ece036c005813b1ef21e6479e826d04be0b247c58f5d1f1e18e439b479984ba4c3ca2d95b924ea3e2c92286ff84de3afa33bc67319dd036e7b3898d029e3cf401b826b1d7d02060408cb50cee241c48788230dfe0204451809b01b65fdc3cc40db8aa609743d080db2805208e48386ff01361f4612e876306b51e86a3b8c548dff19dc48380811146026c487955f0dfe1e662a9825d0f32020c9d8851b02ce2ab401e896103e51e662a9825d0f32036ea6593491096036a3ccc5530f321d8c3d081d31bee074c7178fef1fae56d41078fbe8f33500c5e246ff920e243c33b80811146026c2a9825d0dfe020c28d879912c2) (ReplayFast.packedGroup 6 0x156e6048059163d091e5f98247163914de525805914050e8e35b86b309c614dc1d193e28aaf35ac37c8d6b19ca357c33997e70d7d10fe37c8b0110c610e690788e883172c343b3818b16a90f4e960847085db056c0c1859709c614e4428819d0f2e476c92a882902e60bb462341a7830650c20c5c1a70ece062c21f8b0d0b421d6c3b0854b053a496c1e9834918f619a448182cf08721564283c68118963ed221cc54b24b631ec334890317ba21441718f7e87a7062c2a5925b0ec21d6c0d38767161a155c2ac83d31ada34c46ad8d630e021c0c33984210942141a1e9c18b0ece069c2ab875b161a152c92d89c50b420a7415785830da257e43ef42afab9a156421c8d5d1a56267c6ab8ce50f5219cc29c82af09e21adc1e945578ec2152c92d875b161a122c2ab892f10a1155e0c1854b24b61d6c58695cd0f2a193438f887d110e45443cd9339033e038c05a812a891730542ad8c12834f1d9c0c58b0d0eb61d840d38ad107e6192c57b41a78ece2c342ab81a7158105de60a8c0b0f6e1be40bb41a7831616843ad829d0296152c92d8147120e146c16e86f502fe059c29182d902821d845868767069231ec33489c50b32069c011918d278616ac267848b1e71155e0c5854b24b61d6c3b08767161a0d642ab8a9115f22bdca678af08aaf152c92d875b138a168414e87610a3605fc0a5814105b20b740a381670dea241c2ab471d982a156e40e8bfa8aaf051c0d3941120aa008c09580ab051a56844ac41a78b76170cb968626831730a43b38a3b0b421d6c14e87610ece2c340d3834918f602e40c583bb81ba19a44818ec68317062c58687670b421d6c14e81a7069231ec05c854b0ec20a6c2ab8d6d02ba1b7c2ca92ed2bf6354c6b1853f00ce0f341dd8d930fed155e58687670b421d6c14e81a7069231ec14d818b0c564bb46aa80671ce9062e58687671146062a0d3c76703162c3445185a10eb60a742a58761161a069c368855689e7062438e95450756168414e8481038e355491784c109e5155e8aa849b0aae06242ad871d833a1e4c90792c91ada19d62ae8d5c8ab7455424d954507564bb40e38d55245e13ce38e8796834f1d6c3b08b0d0a9613cc24d84bb0b5a161469581a719c913ce2a584f30aaf34c469995cd0aba34ac97695fb101913ce27981a71ad61e8c6b444f38a964bb4afd81a71ad6353c6af89150aad069e0c485391942067435887930f2e49544148c47075619d4411418b8ece2c345aa8b4d0ece156c35a8767161a28b43b384f3161a062c2ae875b0a96302c60a92ed2bf6302460680670ce61a0473f418b89e61d9c586818302b6062c1a48c7b12ca1e4c8a881a70eb6152c173c9650f3a22242ae86711aba57ec6b2418b89e61d9c586875b0a961c642ae879525da57ec173818b1a650b9e8e48d5505ce3592637c53918bb5f949174ae586963352434c18317f513ce3b086b50eb61d9c586854b10d22be42798a9090d3152c0bf82d902b22b9460a8a55030615740ce8d5d0f264bb4afd9151103635544348d6495cb1be4572834918f6193c68b8c5c98d7302cafd8c0c95cb0d646dc86f905ee1b7c5728bfa98cf193c62e4c6586323ce262eca1714aa21fc5294c4b907e335a44dd2c924d2226a624cf6b1d86045473d4c439cee3f2c75f492f925e35b21b8c37117b91e662728798925f24bc6094c3f815654ca0dcc599037130f6071933a98771b7c996926906be4aac58e443f887e30a65868c22887f10fc5a6c5a115af1d6c06d4a65a04e17d2284c34b1975141e2838509270d1c060c487030e0110fe21f86b4921f1d9c3b08cd48d6b1d843b38b0d19a910fe3b3843f07e61ad22b1cc150306158c6b584811aaa067429f93ce8ac7056c2cb8563255248ac95746b58a961d6c2ad843f0b0a2c3435a92ed24c257ec24d88a3121e29544f68a4b14ca293c50b814b0dbe49a40af83cd146622442718b4c921f243c1a48c7b131e30546b2818312ca03943c993a128ad263e37c8671292a21f4339915121f23032487c381121e3054699836d1f09243e6fe8f8491472b4456046b5887e2c3435a480d9a52155c69646b594764bb456b8e768c571be468b455b961a2d5221fc43f0b2e2c343b3875b0a96156c5aa818311463574578899f1342268c37c86b50282052c0bf8ce502b2059c0a386df24d2138c4838023111e22546a58095226a47ec41885372dea3c8c315880d0d661adc1d146b598760d2435a48a38ab62d540c1854b299e2be42ae8a55029635ac0a389072052355240cd20f24d1156e2ad8ccc8f2b357435ad1c91a55156e3268b550306156c1a48c7b017e58dc1888c930df235aa2adc1832b9a50c438f443f887e2c343b3875b0a96156c3258a91182a302c35f814b110e303c0a3882d289a241c604464b95a2156457c8af12fd22bca2adc767161a308c2ad8c0b0aba285a2adcad115e215744f6443f961a1d9c3ad8c2911462f7438c843f069231ec3278cd7069219a4487443f8ab2573421f8d5d133e34ac6ab87a9055e4b24339888f23f63c8c32583d30d6a4554afc849b0ab6352a21fd5cd0ab2271432684390e3e1b4416c91552a8a57e4443814d09360eac8e693f1262a206421f85b50b6e16ec85e84212d4a317221cd5cd0ab2193438f887d08721e5469944398ab2062421c8d651ad6138c3df44398b2a)) (q (ReplayFast.packedGroup 6 0xfcc24582af0ab2160c36895f924ae16cc2da963b1cce4c5a090c0ff0eb61c640ad8767024230ac0e3870082431d9c38c812102b71d9c0c5805f14aa34cc0c4815d0372056c6b541a78a7205ca0adc6d109e504862c2854b2b9a4bb4afd85ad0936071c40640ff813a0482072c05916a503163ad80e5018a03fc0d380ff01ca031402c815b16c5069e3b0805916e22ed418482f482b706945f640c581ca01643b3818b018a03fc0d683f3034e056c02c805f129208cc37c824716f2193435f95c510fa221c444830b241e451c405927b165e1cfc1c980870a061434348868f07f22dda123c059128e2d62119c0591702251c5d141ad95d203920d3c34916c606945ea41778b0a498207fc0e500b2027453840c581ca016404e818b00be1d842a581a7018a05dc5da82cd14162e841b58b7f01fe54fa0bbc0e500b21d9c60f8059129205dcb0882a30fd60aac8fd8b810d7e2de20bbc0590b56251c50240c58a961d8407280592bf603145da8a0b035a2ea2062c0e50316017c3b3809d00b206943b0854b034e161497695fb24c2126c062834917ea2f945b140c580b225240628177176a0b345bf417780b208cc0bb818d16ed031602c8a07054603120bbc53f00b208cc2b0818d02ee27fa119c059092e2c1c50641a780b22a0c54289e3161206b453d95fb14f904863b38ac081cb1d84119876716aa04843ad8767069231ec04e818b00be152c0728a2d034e33540c1890515f235740ad8311037235aa0d3c767034e33520dcc5392459069e3b384d50b0a27140c18349034a062c02f81a715f226d42b1815b05da35ac0dc8d550a7e48b20d3c183109631ea072cc7b020e02e41dd81a5020e31ec05c92ed2bf62a6ca8d91671d5603941738d6282431d9c5aa875b0ece0d5c04e818b00be04846b68af91a66056c0d3946f18de1e546b584811aaa14fc62e41218ece069404e818b00be4ba457b8d3102b62b4c9d585030f1605ca07fc299097602f41c98787024102763b0809c818b01644af8b7a813b0274123818b01fe020c042875b1592540c02c8bd3063a0c1c5898b1f018a2c8218ec05917462cfc5cd80c58c9a0a7c2598619018a2192183d50306d60c74ae78d1300b22dac59a8ce5060e0a7c35d838f253a474218ec6f900b20c74bf486bf16da2cdc4448307053e4b8218ec05916d62e7459a8673060e0a7c1ca40ff813a1d9c1ab824701fe1d6c02c831d15920da45068d1314090da6151805906d22dcc5958ba3238e0e8c1af87eb2dc90da65e095610746223a18eca3b00b22d841b487eb00b20e8c18e8ba2874712ec062436985462c2c1c9431d854601641b583930fd647ec16ec6bf16b103fe3ad80fe823f01645a840ff8ece161404e8357048e01642a6818b00be57ec2d6849b01fe0b745948a0b023e2ea216ec2dd06d2165a07fc54d2bf6062c2cc8193238e5e14340831d009a03fc82280092e3d0da615180592de22caa16ec54d0b0a16b424d92ed2bf6016402f82dd0a6e27f45068a07079a1be41b586730e82223c44891fb1012474479186b10d7628ccaa283ab07ee1a541b442dd8a9a16142d6849b2bf601645ad811f8546039408f878116162bea123c09d04671d9c5aa81f78b421d6c14e409d83ee016404e876116c107de04e87670316017c12381f701060214a81876118c6354c4138d5a83ef1d9c04e8ae5013a1d9c16e82330eb615340c58761028235b469889b31362294cbaf80310e0606241af83a31ab602ec0d08793241e44b439f8d630db607da1d1c76714a635b42a695fb1ac644b49f642dd8ec22e32119c76715ca08ca123c761029635a2119c75b0ece1d846b68d311b2a304a0d7c05916b9027604e87670eb62b7c66b4177879a0a8c1c987e90fd61fb43f7881b23f620243c2871f07ea4a1c090864707561a1c05a923908e902763b3873b029608cc4e29503013a0d240bb97ab084a2f0c2ad41778316020c3b39503010a05dc3b9957d0e3222343348f7282ef1cec38c805918f624140bb409d8ece05040a5809d2a061cec4e297ab0ab62f0c91e8986813b1d9c0c59503010a4d0c041873b070202744c081af26862cb414f894f20ed06be5c283cf13222e0c1d684cf0966436204ec7670e760e0438c8359031601b4a81808500f2020c4e280590e3a36e404e881910fa1afc2ad8d2b08ee1ea40fd868118961f7204ec18300b21be439d85950e32126c26785571136057c271888f112a47ec41891df0d7e474479181af133e352c324809d074508ce12383490ece1c642a6818b0f2e064c8e39785062e0c6418e82d909b608cc3348fc318f908ce0c5804d05ba1d9c39d85990b0a4bb4afd926121ba1a0424d90450a421bd4119879b12da38223cdc7670e761be402c8a3b18f6312ca4a47978e3215343cb80dd0f3622344718773970a1dcc61d479b8e3219a402c8c7b120623cc76347978b0a57ec930849b0f2e300c5008c7b087e2e1a3cbc73b0e32016463d898f18cd1c0602c8892848f1d9c39d837f0ece091c49387010d7e21f490792c92ac226244c3975e8e03156cbaf89a300b223b22adc9a100b223aa123c55b048e3654325cc0f00b22c92123c55b0c96091c40e92c923da305a123c55b25da091a325cd950ab7156c5fd8059163516ae522805913fd156e5f992e916e9091e6ca855b048e165e50b805913e9) (q (ReplayFast.packedGroup 6 0x1d6429a81610ce221f4443920f246a20b439e888b29624afc17790650cda126c1d581bd0ada15f470c84db244211a44c54161927a24ec1789220813f31e43388887246a482455f408b932e26645c08c970c9e0aac52497ab15da4824a94884480c303240eb8061069e4b2444791fb2d0e36540e38b1480c30d3c030814b0eb214d465e86fd0b221b7c964836f28a2223c26184ab23f65a1c7918649011627e446c88db2f55022e964888f226a4afc1cf87e123b622441b786df09e21adc35984e30dfa06243d495670342071404582ad013e00ac0b083d680c30d3c37e86df25920dbca73888f23f64744b43946f0d624b2444a923517a251045588aaf13ce134c88c806083af02fc0eb834f05da052c3ac82cd094a2d3a166c189094a0b345eb42ed85da2cac7498a8485db1bf4a0d8a9905da2aea0ebc34f017e075c0a587590a6a0c0c5a788f911f60bd4bd58a0c8607052c16dd2df0eb1075e1a780bf03ae2d3c54296870a7a221c65e82f506d248d45d18a0d1756168c21492411735075e05f834f0732506c55d88cf11a20aac25289f30eb2053496740c9817e014c3b440bf81920fd405f40c98192075c05f805905b60c0c5948c8705320d9c1c988550a6a052c5d6430395c60d9c02c8c212eda14143d38b4085b702fc02c81d716c20d2402c8ae311fe2d4a0ebc6e3017e0e24064816503ae15641ac41d7819202fc1a4814b1cba01641c4836105b625b40eb42dbafee5eac46a85070396072410441d7aeda14d489540c9817e0e240648359061e01640eb8a70859f3fdc53d41d78a7a169c427927b00b20c0c1cb8299077503261a480bf00b22d4c05f9757156d02fe3ae805319a6335437184250a22032430884250a061b8c167834917ba31ec0eb93d50cda052c5aa81830c9e02fc12190fb1092219c34e8295186d075e1a48c7b06be052c0eb83cf05b613ca0ebc18303ad0b6e2b0940c85b314d472f42cf8a06109466d8bdd03ae06a40ad41d7829606a4a0683ce8193014c669842503ae03244d88987069231ec47282ab115a020cb9640c9801e1b8c186835918f60b3c16c82db019201449ea90cf18c90b6e21286e305b2154c30b8c7b0a06167402986252d220b6c1be83192fa63ce428589e110ba147cb41437d8dc64f5437794a327e50b6e26f8e1f02023c62167c42501061b8c2a982cf0dea0b6c12042cf861a0d64167831906be109463d85030e9e189438881410dde528c6528147074610bc323837d09363d84b3c442f87461914b6f842f1ade240c1be43a3971a06a40a8437d8b52210c422915123b647ec38f8561255e4c2c58e42cf884a1b8c2a9894d05b20c341ac86e327aa1bbca518ca50c7e10944f08c7b2f863f0c0b382cf23b90c361d181d7861e140c1be830f084a0814281816f05860d6412e81dd0296336c7c28f41061a1f6c3d695110382075c7618f9f07923e8a281c42502ca014c37185030aae34bc1a4855986f6490c9ab9351059e17d22abc4251cba140c29b97ab0aad14de0e781cd0a6d155e5aa8cd5197628b41a482ab18f514de2fa89868a07014c2818cd28a23154c4a64503884a39740a5850325be2d52283d7ab113a16ec2e186268a07014c6b383cf13560624bd5943a89e7193c89490fa894b47ccb4340bf8c9e02fc25b9378892f12f42558aef24da2bca245d2ad18a512060078ca4884b1d740298cd30eba109223ac00f248d109666a84251581110637192430dde0322212c42518f614f42d3884523b647ec327871f0ac206745aa443f8a8a493493a4425869e2d541a4834f07f33b8c65d43f580a627621ddcb4106922d4a1d1c34919750e5625f84b91a950da6b4384ab28950c7602982ea8627014c669431182960c1e9e681570eb10bd694c968685db5764b4242e780a62d7a166c36d28190abe029834319890aaea20934d1089091ead9920884670d145a941b99056157c22041af86060bec53941ad8df21c0c5bf418d80b233320c5c0591459056e0c68b7482a3304c02c8b288243560c6dc40ff8df21ae2062d2c91ab9027683090af0d2a42b2045c7030625014e3b0875b00a6022c0628ac915c62b7c1f98bcc80a703fc3ad876103161d9c04e80c501160d5c0908ac900b205443ea88fb11f228345b99419168e2ebc1d180531745054602c8151165504860458059013a2a0c53989e317122a1207fc7610eb6022c062809d031603fc09081ad0692056c5648ca700b21f5447c8053168e2c145d141ad8ece03fc04580590316017c4c081ad0faa2b220d6c059141a584418197b6824303fc04580590316017c090834917ea06b45da8bad0a72487a0d6c0590faa28345d78b4f0a720c0c0ae92d32af5056e02c8b2917aa2caa090c08b1592022c07f818b15be039450f81af0a720d9402f96110fd21fb49079255265a14440b940ff813a2adc045c0ff121d014e2c1854b006213940c9859910f2129437d8a9b00a6022a07fcc230b422b5c062876702420d2407f875b18f6193c38c8bdd0ab20fcc334850681ff048407f875b0ece0d2463d815b11e6068c3ce88890ce219d452a415b8ece03141a48c7b0a96056c0c9818b00be16640d68a55136a0a6c05c815d136e345ca478561098206e46aa84a51ad506b63b3834918f618ac51d415b942e305421f855d18d5048609080ff018a1d6c38c87670a96) (ReplayFast.packedGroup 6 0x742cf800f1296130c1558c77068a1ffc36f88e918664dac658866d003e1b3436186ef0dd602b41ef89cf25f24124997401f898603a400e801f195e02ec2214393803a054a16ac1bb06ea0284904884523f6476c074801d05aa290c1bc8853255e1c7c3588759003e193453042d58376028416a88530eb20074074837506f21ac400f9209108a47ec35f8a3085ab03a400e8a2883770284904884724aa14f4a0b80a1003a06ec29e92cd1a09070e2728fb881431d743b18acd05aa125ca4380a10eb1007e2a285890386007ca4f40a1a88221148fd855d05562b3c050837501d200748e886b115560d14b208ac50387151427281930b1221e448c949f02d20e4c0e140a18eba2afc3b1848f05aa062400e84972046233425189db13a60282251d4771621125e07489e8891f0b543ac853525be2bb4a11876315d503a624780e9091714f4245920881d303a4367448f803a1b74074c75d01d112363df84ff1979122e4239255282d0bc600e86dc85ab007455e40e985aa482442392550a7a03a400e8059282e32aa16ac059158203a63b180e883772f4465440e9803a03a429e92091086211c92a82d503260dd444c81bb282e038c65c866b19610b56074801d2412211c92a853d282e4b3465440e981d21dbc16a42e9ab6a07f4272834885ab007455e8751159d03a616a819306ea22640dd80e3159e2b1c33984ab01d10b561ad90fe81432b5457f947715c1007600e8755092e007427882f12412211c92a8845226a210c29e859105661b2c956805905aa335a00ec01d092e0184281917304961c44178819306f653bc18780590a6e13c4904884910ce167c0508e350a5e49bc02a9027091e123433681590a46121c47882e90916162494a89a31b2e28944d942e9a412211c92a8845226a14f402c8c4710b205cc1d5805f1f4e5a44b2182e91ea9028624b850305e20c3c02c85370e22064c1bd806122e61b8c921859f24de524428e852301ea45240608601259e02840a6848b8b424bac21b824285ab0b5461b44418d961c1c38484a5194a07946ec401d892e00743aa82b309160bc4367805919ae48244239255108a44d4421853d0d96164416ac05919a2057436f8c47055e05cc1d596a71995007624b848b05e20164281830f00c20dec25191730dc63264921853726ae18fc28e8257003a0c4436882d50881140e178894489170bc402c8c3709e248244239255092e122c15982f100b2057418292a919a113c617886ce892f0bc43678059283632ea245c2f1092e1684030876909161b8c64c8e3489170164a0d848a892f01641788c7b00c22bdc54f82ab0c9e0a544f696c720e62bbc33484d3092e41ba26ec00f252912a692a91528097042c025413f80c204fa252c06129b10e9e1d3884c835f01640d7447b820e22ba217c0610fa1036e03080da884f015430544258a9e275a134c26914d10fe63ac864a87d7052c99343d780c24a4a170c06105c10d6e030835a86bb01841ae435580c20d521abc06106ad0f3e383850e877b01843dd43bb80c223021d1c0610f810e5e0308da48727166c23d437d89ba053a1b8c5210df50be62da82f886d30b0c8b843618ada4b0a1acc36518ad0d4e030876a86a313ac5a5417d806205f21a7c06122ed0d2e38a901a86931b9425443378b3e0cda1a1c2c3257107d60fa83bc8623164c65286f4861b4c84181c37503ba2ab48c582f582d64d5a178c2ef05db01841cd42eb8d621b448f88758859b47b43384199860a3e0a030c053033201841a889ea855b14d429e8a7e83330664030814b055a0d4c175805918420b341c942eb855a01843aa8059069625da0ccc1990eaa01820ccc06106a60ab4610834b00b2066417581d514e9066602c8a850a7a0662175c70318390b363f892352ca10ab603082ad06a22d52156c2cd00c20d441a98c7b055a0624175814b05da0bd496387551aba0bc46b542f59816192c178c4b70c250bb6175814b086e4b7c12142eb80c20d4477142ad80c20d2c1a882ad19750b3603083510a110ab61668189055a01840a5835106a631eca1d90fb108a476c641806106a228b2166c06106a20ab40a5889d05b24b32157c4e3188e20bc1f58172855b01841a8834b07f1078e38184bd0b46539c42386db0a1a20249b441d799ae33447128cce81e710a4264961501e64b020e3c1652e4d071659580591829068603d81e2819321f482b8886817f0d941b8406180a6018467d80c9017e014c0308cfc82c3304402c8b2681930184173805300c20bac03082af069e0184642806100a62d7c550867080c30184064863116c103260d0834300c202fc0648bb51a923d6c61740c981920684030814b0eb214d41a18161192230120b0c16127fe2ca20d0c061017e33fc064806102961d641a78343198e321c5b08165084e0bbc0de80e31c4a28dc07a8cf082c34b1c5f440c980c20d0c05f80c9176a2c44a0d8d48819301841a187d3198d027e90e86c12501022e045816080c302fc03080c90686027c0b0834f068606845a28883163506861a783430342052c3ac85350df21b7c6488bcf0ce221f4443920f246a23a439e85a3296230043368bfd2cfa2ffa0d0c1a10ce221f44439151246a43e49048a8e83434ba45e741619702301ca0f831115d9027e1a7834301161be41a783430dbe027c0b288610296)))) (q (q (ReplayFast.packedGroup 6 0x1e608e807913b61a8203cc24700f22c4425e8e16848f5a1ca0d88872c522bfa0ebc14b0da2507c91f81bb93a62bfa0c6c01d180e30bc511891d17ae5a1c1238887153248d49a385a3183505ce0b9801d28b206a20b9c11d003a05cc50a8c0512122f3c3388887246a48242d18a8f268e2ff20b9c01d02e6062ea3b8bd882e704740a586d1247e05cc963941f157d05ce00e81730f3a48bc6028bcf151e2ff437c864f0a7a27520b9c01d109e0b4208ec76301f901263ac9487009103f63ac95530eb20124a4380b680930c1c02440e7992233fa03cd2c71af9012600e8bd90eba00745f48759003a14d42d380611086483c1cd835f275a2faa010c7592aa60082013c5a3183100863b18759004202dc00e948717b100863ac80210eba28e4a96807880430c1c3ac801d0042009c3b18be8804f154c0a0875d003a2fac3c181470a6a1b7c37c801d1202003c01182ed06be5144a7384ab17be563c5f1402180421d741618759003a2a2c5f59209108a44d4623884724aa14d40ae8173004e4ab48f885db1086483c27185910dbe0abc417804900d61ddc3bc88390d7a16bc35288e9074100863ac85350042169c4239255108a47ec89a91db10861d7400e8a8b05d64abc95680e717925a140d08bd7100a24fa073c15d188e0eac29a801d0b22522c36f8daf055e43245ef40b7803a2fa2010c75d004101e600e8a1080431d6416d8cc90a6a32445ed801d80f20bdc02c801d0eaa335a00ec2f70b42007401080b7018b47943b4407981ce01e424780c5003a5bfc25c80bb081e2112062c0c501ce123c17b80592dba333203cc0e7003a06ec39d82f700b201e40a480fd028625540c9848a81cf075cbf580e705ee0632073c1d7018a06ec21b8243091e039c890853509860472073c2f700b2333c21b824303761b7c14b40c58e7606ec06280e703160b6402c82f7072a16a4422801d05ee016466680790176103e364848c85b3139439d84292ab201e20c5c18b05ee016466582f700b233449e08ccc83c717042e3867d1c31062e02c82f7018a039c0dd801d091e16343858193031610dc12182d902ca04744ca93570cda0d7c36f840e823b169c427878905ee038c08e91370e89047602c811d18f5062e2d096f281cf031417b810700b2062c2d084df0e760bdc02c8681107e3eb2062c1bb05ee007402c81e303761cec00e82f700b259e406289a7133653d4bc28c4b01ce210a062c1d7003a052406081bb0326050c21a80c4891f1cec03c41d78e76075a246c5470fce0eac9b241d785ee007402c81bb03c606ec00e82f72f0a038c02c81d6891728b421ac1651dad0a5e29a8e250ce612ac071840f06be52420f1c297145906ee02c82f7004232ea0ced1c527ca06f20c5d68d2d25055e25b84ab134e4d1c6ab40c585ee062a010c0210312031437181e30eaa1c3417b8189003a059402c8a5325be50ec4ed9595149a123452740c58042062417b805900f206ec0ab96dd018a06721d2c4e50d9253e41fe86f486a351dc52a40c58f26476c907884506a25bfc06241578312055a0e7c1cf03920b821c9c6ed25e10d4ea55829282af06740ab943a86a34b2452a41e385ee06ee02c96910f8901e617b8944804306ec3aa81bb061e0bdc02c8021039217344da947712fa1b2c25240218376007418782f700b2078c2a993a300f200841bf81c6804300841d294f902a9078e2a9814b0d965eac4d6889d274626dc4ce853500be0dbc0f141bb85ee01644aa801d02ca0bdc2d087692f86154c0dd8499061e5eac17b8357003a059402c889d27465554b9c818f036e03d409196792e3207641c942f78eba0bbc00e809f260a060438642f1800e004c1be42e98d0e421216ad0a5045241ba0ddc59f1c5a54c4ada40a1ae361ee401e9034813f1d8c00e80a12abe027c51482e92abe0b549c140a1813e0074aaf814b0eb214d49668a2a813f0074050809f029606ec3ac42e9916a51dc45442d5916e51dc45540a1803a0b0c0b28fe90b3e00742a981652f860ba43c186c1243a2184018955f05aa050c42f96170b76170c0e6905b041202844928931126a0d6c37e82f6813f2184aaf8165113a0bc40de81b706be063c04f898312f625fc381954685e3167c0b285530f062184018971f29361b0490e82d51296217a16ac8610246049c07a86c102ca487444e97c30062154caaf859f0b423f540aa92cf2e520d44178858f05aa11c41e391632e9216d41049717073230c216ac5532d7256948a682d50dca159437a42d5a71e0b541ad85b520b602821a8c5530b7e1b841a842f19faa048c09380312e3e0bc41a98d6f086a247c221d1970b0110d6018839307325b121c9c35b2692250a1a9d3bd08e2465c1e391632e9251b452b42f1ad7256948a691690e2e160421a82d50dca24da16ac5d1271e17841ad80a085571b9498041bb8a6a05940a5814100c2218401885532abe1684be1889d013e1d8c3c181fb039e16ec2e181c9039a17242e683c720b60d4c252867d226a2114445849b014206dc2b6857d092a0ea42348d0308cd028609182091861007e00794f2803b007c245801d0d9d007e178801d8eba1d8c00f801d196e122c050401f8142482442392550a7a505c00f801d1971007e16a81bb0142482442392550a7a505c1c986f906ea064c0509209108a204c421920f0a7a) (ReplayFast.packedGroup 6 0x1ee401e927d0bad0bbe262862e85d7092c05942d18b7607240e685c90cc60a2a00bc76705ea005c17782f705a2018400b839b06be0baa17bc76705a20bd40a580fd002e33ea168c2f5072a0b4217ac01716c10b4600b875d05a20cec00b877506be0dd4175ccfb002e2d8417592b717d10bbe17b8cfa85a31d7400b82d105ea05cc47a88f714162ed45bf930d27062ca2168c75d002e557c67d8b61146e2fa40af82ef05a10cee17a81730607123c5bf42f5853a2ec216ec23906920142160cb7101fa348a153c92d04b506f69d29138802f1d9c00b40ada2824634011833b056e02b2039c0732981039e8c69143049618b2064c15d23d1005e07382dd002e05cc064875d03ba33140de82a681930b7424c801781ce03240ee8017068a0b04aaf8375060659041b4803126aa4dd417a436980be557c2a7862500a216f42e086e506222b2c0ae86b10da247a43ac42c1802e1d7428482dc8193005c28282dc802f0b7407382c1003a1d7400b8369039203241c6837885b30b6417f8bd8871b047437c8ab3081d0de600e94411086454448b8bea8193007408e8a390df203248e88ab31e461ac41c6864d247e286a1b4c01d0eba0da43128b4900a2062c54586e5235a1ac41bc4369803a0da421cc6f915662f7c29d948a871b551c50c436986d200745f58ce1098628721b4c01d14460e3452d42c185ba047400e875d068a039c1af9641002e0da41db82c1081f0074bf5944117c2211420791fb2f4e48fa1b4c75d06d1103e37c858910f21514272801d17be14ec41e85ef1086211435891db2d6e289c21c928f17c50ede1b98a1086d3007451c82c117d50a9e74e886d054e1ac4170431582760b82186cb2717662df49ed8b6e85bb2d7c4fd875d062a039c16e848d16c613fc42b42ddaabe51044239255108a47ec421920f14e22d8c0ae853d0df21b7c9b588e90cda2d6c16e830d16a10b760ae82ff19022d5cb3e82dc862b2c5c3ae8b6309de27ea155c54f05550bbe1b98cfe85a34fac8a88843288106f61b78cfc833333f40c58bea81f32c3c0c58a9881cf1d9c073875d01f22cec18381cf16760c1c1ba82d081f31d7407380f9033200746d781bd0a7a4adc5e4948b178d06f600e8a8703662aa20cccb2d01cf0bbc0cc80e70eba03e40de83b6860f036c1cd42ef81ce2d7a0ccc0e701f20d140cc8aca837b103c1828f6681cf1d7407c81bd003a0bac90480e7108e12a450842eb803a2a2c0d98acc837b0bac53840f98ece03e40de8061068a1d74177817318aa31cca3b8c4c85df4a5c46a88d7270506f607c839b037a073e17780c6837b03e43ae955f05a20da4596811d02960c1a07cc76701f106766ff8b5e81f313c407c819d068a05cc67d419d81f213c467d811d05ee1d740a58be9196e0bf47ce831519fd03e627880f9068a05cc3ae80da81f313c428185050eba14342838be7122621840b28553037a4c140ce80f90af2437497a86eb039e4bfa286d55f0a132f9c283c18324a233f2282c75d0539140e278811d02961d7417b839b06be140c9d6889523be43e41b48bd88a070da465c44f189e22d821c9c3932f5113c63ae84f109ff003c46e938289e32d8c4fd8b1709df5a745af40c7a56205cc0634049985e30b40248b2a897356bc17044a58d323e5a24cc75d02e60a7224bc49727fe12621cac75f0729128e00e829c89332cac9018b72892f2cacbf78b18892b2a1453693db14e5123e5da8b712fde2a0a246cb5306de2d8a245c57d0ada11a41428466887f12dc5d1440f854228d21d0ca2f14690e562d0808086db2144507434388aa4fd2183cbb918a24ba462742eda7f25b12175d6a313f50b6e58b8b632d4229c216cd47f1531039e0c580e70a7a2b32168cc73178a2cec9748c70855f386c6cd4297897a2d5a123c4ab0986281a00bc017138d075e349869720e106ee1448293049a198a0d9c75d0317507c0c5418d8dda181c101805b00ba273a0c5d2e9159d05ce3ae8078811712dcb7e90f480f3022c663808b00f200745ed92e902e234fa05bc4b70b5213bc422408b816e4b1c0458cfe816f02dc045c07901164b1c08e941b02e6052c8fc92031a3105ce8fc8b02811701e40458173003a51dc5f54173803a2fc491e8bf8811704740a5941b003a47e454a407981160b0403c408b803a2f6c3ec80798eba022c664801d023a01e4045817303160db40d4418b8b12301c6178a23123a03549a38c1b0a76168c25e925d108a211c32391fb101258549128c270d620f3493a843f07564c8c28d4173811605cc0c1818b283a2bb20c5ccff023a276ca0d81ba82e700740d9408b81164b1c9748cc6811701e408e8589003a022c50a8c051212035437c8173268e2ff42d18843108a483c8fd8f230c8e58544748c0082e7035408e8589003a2a3c904884523f61be4a0e8f230abe191ca7596151801022e045811d029600740c5408b803a2fa408e801d13b6022a081c3b5247e109426986c30205022e966853b0a7a2a4a03cc11d10f216241ad8173031a060c03c8d49132e26645248c970c9e022ca0e8aed122222f47cc96bb1dbd01e608e8173031a00742d08079190e075c9018b4280f304740b9818d06b6075c03c829713b6091a14bc589122205242a284ed204a29ac4ef8d270f0622f41a18edf2f7a050c61f4247ad0e221c91a85a319c1)) (q (ReplayFast.packedGroup 6 0x14f4184943c892b123c02c88dc891f12244aa448d839a0724ad88edf06890a2e14588010689122600b8345039a072479c85c90b76005c3b1866488f71d141a244778b66529a21cc63b05f110962b59492883b003c0e6942887d31b745a841cb83960f340fd4015802a0bc21e6c01701060bc41e683e91559103e8ae82bb0d5a1ce21f4d5932d790bc6007801105e10f3611f96bf046d0edebb9818120c90e8600b890d06890a3ebeb828f06890e5613f9312871b01147cc8f5f0cfe3da21bcc42b22d2119a1b5cbdb19920dac65d43738f3e4a921b7c7032d910d166428b41003a2f2c5a0818300b231ec3b18c870eba4944644433b85fe520a186d367233508ce119824c860b1944181415782ae0c0c2508a97174d0c0e6ac8059173d055e2558157096e0bb602c8b9c85d7162c36942e9839a5112173c01d16a10b6e066842d1fb90b665de8059162509ee13d941485a32a9c61b42af852e4204844868921150a5e14b86930d1a423214bc2e92105093687086910d2e439a119c68f0d324392109c2c91e7907a60f48b728417433c2f0905a83d31be427941e3a1de095a0ddd4e5237a20020d9d20b100106b68ad820a83574c3c86f419d8b1258ea0ccc13b1319062e29e853b14f1040e43c88be81f3510490489e2818340b483582070422084c7fe8ea1187242fa00bc763002d027e39682e080f3065c12593b2804f03542c48102802f005c3ae802701b603e400bc0790eba009c1a28061002e041c04f80c1176a2dfc18181ad06de1b7c44e94e717310306013875d00a6005c03c8107013e0d1403080c106762d9437c836f2592551c447889516d247ec91a889d0e3e1afc5398b6b261259b434b88bb060a5dc2060c0170eba01e4083809f031603040cc97ef14e106663ae801700f2041c04f8b628317009c3ae801700f2041c04f823281831d7400b8079020e027c27f407980f21d74013834500c2014c06d830c80f31d74013834500c205cc03c8bb516522dfc9ed8b7080f3009c3ae834502e6018400b807903162d945b98b1926f61bf49349547111e2da48fd8d2128de2daa03cc0790181062e013875d068a05cc00b818b16c64f6c58b418b97022c6c37c887f06e619342078d2116f103e6173802681cf16242eb4027a1fe009a050d13523b6066cb378c4680f30de424b8b8106e62c6a024c2af0411010e1da8424804f1d741cd8043004e0d7c3b3819d00f233ec0248cc523922f9a024cb0f10a230b2021c04300920e6c013835f0eba1d9c2474043802e03e4168804907360284021802706be1d743b380fd0a8a0514368818b03ba039a0c5c1b3031503e6024839b004e0d7c3ae8767091e005c06a804907360284013835f0eba1d9c07e86d1247e56ac07c818b959a4adc9568bc681f3062c0cc86f9083a11ea073ce0b09720ca4ad0828900a2032c376818d2f9e3d3a060c49514e902863ae8049053a01241cd802706be1d743b380a1159a482495b884727c22fda050c18b091a062c16c80f880931d9c5af82db004f009c1cd875d070d009e3ae80490296028414e81490286052c27680170736154c3c1835f0eba009c16880e70182078c4e3849b099a038c0d58a890872173a013c0d51a4256c40f480e3035610e40dd849b09922a246129753004d06eead881e30266008c041824b05d906ae0d48bea8143012400b85530f061d9c0d580a116bd06ae276875d002e0e2416880e711de23ec47694cf11a5039e0a481430296008c82a824b05125b1414781e12b42567487680e6814301240a48143002e0e6c2a9878306be1d7406a8d212b6207a40718b6301422ca447b8b99277e1b7c0af853b17520f3424440a1802e34841cd835f0df20e3437c8c3c80931d9c02480fd19f6005c3b3875d0aa61e0c1cd804901fa02840a08cfd028e1d641af93ad111e44d40d582d10b1e06ec2fe93ad112a477c44786f90b2a138c0c18831083e54944e3802320aa463417541ab912a477c06a95b103d2038c0d58be683d303541d0812a8143012407e875d010101263b38b5f16c2005c3ae85530f060e6c0248141028e2d8c1af876701420b442c781bb076e126c6b781e308ed06ee02192830eca148c06089c120aa4634144976103d245aa050c0170eba0e6c3ac8b630a6a0d7c690829680931d6400b839b06be1d743b3804917662ec45938b6f275a1aec43f888f125644d469096f5172d01265b087590a6a138c00b839b06be1d743b38499049a163c0508049076e4eb49f1888f226a4afc49083e881433f549a98553010a12141ca9283288e058c31080a1297206ea126c0170eba1d6424c85351faa4d4c271839b0aa61e0c1af876701aa34841db849b026604bc04182ed0f6a041412684a907964f8c02444a983c605f498d80fb24a5126629a8b73124244d442294b10b462e8c6908b9a86f314f41bc8302891f2b2c67d8199275a22548ef947117cd06ce0d98199091b2a2c20ec41d241111eeaa38a92883b48449d64379a9160de2207d54716ed0ede3ac85350df2514a1cac54f010e189411f82dd083a579a16dc75d05b5012602486f907290a5e37c86df052e51421d0c0d5138e4a048c6824b2d290e5607e838daa8e2c7a1bccb81150a5e94595437588f60e821b4c61f047d0d262bb85710c0a4b7219dcb73003a349200bc763002d0bde1db8a3885eb) (q (ReplayFast.packedGroup 6 0x302c02c8b2080a359e46a884a71ac1012637193d4800f018400381530aa600b4029818d001e01840039037013200b41ae828304fa0d5c24a805300a20aa437a86b1077a17a4b5c96db2b3a17d421b80490ea6418c8c68031048236c410480b7167247c459d404980c2014c1af82dd009202dc0ed8b391662486c59d40b780a6016405b8c60800f00b402980070b3a1da2003c21b013200b40298007031b1b8c3b44007801e1514272802d06ba0a0c13e828706ae018424a80530dea1b0c27c8769048a0aa49c7800706be0c6c3a7837b0b024a3c0248449085a063412082392a121c6a0c6c4e500c256d430783db07c60414124818d0286023c0958c43147509260188149025a207c621836d13d1001e03082a909ca1d4c3048531026e43b42fa9063032e0634003814902d9086e0078545013200b41ae828306ae018424a80530ed2167415486e30dea1b0c27c824504364e3a122c59d2b1a0c6c4ba421b89ca0124ad0929f0435012610280488437139410d818d002604dc0a1949b047220d210dc149209220d20c6c00f092a053c01183e308f1026600780990c0218cc0c684950bc246242e8418d801e02643008061092a178431985d129fa00b41ab91412a2a139c1ae82830dde4854190813b0de645fc93a903702aa00c40c641db85f60bf4598418daa2a45fc30085e1019e2ab4947862708b221da0b7d6912de6294204cc6ef013200b41ab80530ed21c4c3739215062e1d4a04cc00f005a0d74141827d06ae018424a805321da026421b938f0c0e180c3778fe104e61da42ce82a90bea1d4c18d86f322fe187c3029275134a54240b781f50d56086c1138e8082df2cb405bc0590486554c5de40998bc200b402980990ed21b8cac540998bc2198c314806121da00b41ab830f06ba0a0c13e828704ba014c18d80510b3a05bc7f0827322d2163c27b80b7031a076c16282cb0436410c84f81c1013209220c6c4ed05823fac7e38ecd1fca3fb42ed802b048a1f0c348876d0ff206347f383b11f760f9c1078db518b2138474281271e3d0b06163818d01830b947e240b7816e3f247fe8ecf1fe63f8c7fd80990d4e0e7c2ed8ddd0f8e17ec0c68fbc816f3f840f180c1059202dc84c9093013237743e187af031a070410386aa8183018482390c3216a02646ee87c30f5e063406081c084e707f46f98e45059238c20fec1fd1bde38120fec2c5059638da0b7c061077a1e84b5c405180a61da4016c01700a248ec31c802d1f4a005c0b741bd8aa61bd20b7c50b06890376a4482bd0be9014600b816f005a012c1a280610eba01440de81e880a33e9400b835b001e005c1a2802d073205bc3fa875d219e248c0258061092a09cc2f487372d72450431b858900a203740fe8dae84e743b42544223ac5619c20fec20503db07f410441bd8b1215140d5850a82df00b400b804b00c22a7431c93410cca1d7443c835b063e05bc0f48fe102a6154c37a851b00621d6400b8345052a0a6c0de8a0b04e62cf20dec06100a61aecb038887105a2484b7a8b3b037a2e5a0f4c75902de005c1a2806100a60b040f48b6e83c7076c77f82c91de1076e16282cb1ded00b6a9b801703c6199491d934100c25094025846308a211742328399086e433c1a283bb06b6076c2b8857f05520c8c43c94b9206e054c9b88137290a5f0c2a981ff0dea05fc104852b09b6124c8a28daf005a07b48048691201907b612f904f20a21a34829402d9fc23f6483c907b20ee00b4bb841db801e012c232801700c250941ad849503b600dc1dd94bb23460bc48c641e3802e0d6c030942503b60eec007863500961194231845d002e018424a837921e2065401b837d2975076e00b9517068905be08e80da805b177c016822307da1ecc0ed40dda92223c40d89102816f0b2c1649040809711cc06e804b002e0184279930f00a60d140f6918121de1ef42db816f03c620dc8768399016e011413982e30112511a171c37509c240e41378f0b1df60b8c77a41e381ba005c1a2806109e60d3c01e83472ae201120b7c01701ba0d1402284f302de0184770801703c510f637f8f6683db005c03084f303d600240f685b501ba10f41a2447389e6005caae434fa6a60fac770430780c2277206ec4b901ba3e2a139c01723565ef206ec01709e6557400b83450ec60d6c02584b91f6e0b1c7bf80b7063e5f1205bc4f3002e144c03080dd276a49140e5912e809712e400b80610ec632347b984b9009602dc00b80610ec656ea05bc0170f7a13ca025c017068a12e413997c5097209cc025801700c21d8c6468ec68097018434c8611002e0d1414d84b909e609cc3b18c8d00a623247d59351009628fc9888a3d016e1d74521404b9e360184029812b069e4c1c0438f5709b211cc025427387321d8c03083070eba32dc00b83450ec6018427987cf20fe4fec2f380b5191a4c3c0e884ff1a323c8c4438885246a1f242d182731a1e0a6c92c8087147913fe00780170ec6018427993fb0b6e00e46468495096e0d6cbf193b529b6463415e83410ad61bdc38f8887246a52c4445853303561d62183c06100a60e643ae830716dd13ce25c8017068a13cc2e58f3889e712e41d044f184c637b224cc4991ef913be7f39011058e3fd225cc0170ec619a2254c5b11db112665318499095612bc52f449994c629742618d7e892f) (ReplayFast.packedGroup 6 0x143c21782fd07ad09360e4822322c658743b484e50be6167c26e83d50a1e07c40c7813b070e158c1e785bd0c12120474b860b088e08ce15782330d2a0932305d61d0ed21b2423d80d5070e167c645872904b60a3a2dec5bd0856071a304c255139d181e30780208c07143c23345ff803a334a2fec2152031008e37086e5023a008c39c425d84ba36b2183c25d060d0d1612e918e80f301e41a242eb85d60d122fdced306890ba61748344804f009c1a241ab84ba06aa0ddc25d037502b605683448bdf4b941a2448b89160d122edd46106890c6e18d834486a70d4c1a2434386860d1200bc01706890b8e1718344845b097411645d184ba38fa2e7c25d2a19173612e892287d709741f545cb84ba4d8a2e3c25d11190b061608344850f0a1c1a243c184ba0f020bcc25d02f1170e55a83448b830974b3945bb84ba3f4a00dc25d003509a612e82688b63097470945af84ba5e2a2d3c25d2079164612e94ba8b1f0974a15456584ba246a26dc25d09b5158eb2c83448ac317fc1a2455b84ba264a2acc25d22b1155e12e923a8a6f09744bc453384ba5ba2297c25d2729144e12e89e08a23097442d450f84ba4c3a286d3b90689142e12e93fa8a130974b87450784ba5c0a282c25d2801140e12e945a89ff09749a044f7abfa0d12279c25d2b2d12a612e95b88923097441d41cb83960d12244c25d2ae1121612e8e5688fb0974a89447984ba4d42239c25d22ad076612e81d888a30974aae444184ba46fa21ac25d238510be12e915a8047008c1a243d38cb20d121e6c65706890ef612e90ee850b0a141a241df83be0d120f3c1e7068907ce12e81f285030a041a2434d869a0d1213bc277068909fe13f834481af035c1a2427984f20d1213ac2750689093e127834483bb07741a241ef84ba07ba0f5c25d03d5094e12e825281bf097406f425984ba0962149c29306890a3614683448763197c1a243a98cba0d120f0c1e106890a261448344873f0974332435b84ba0d6a1aec25d06b90d5612e83548197032c1a240d181a20d12125c24b06890e769658344870f19841a240d581aa0d121bec48106f3095437a43779b8638a412f8df686eb0b1c7a64371802e0d141b6cf991e7e09b47b4434f94e62b6c56e801d29410d267878880867f18fc010400f801e0d22174c00f05d1009e0078026815b003c0564323801e10d218dc00f2e950c4600794ae85fb003c22042f1801e0c42079c00f01e50b8e007896885bb003c4e541bf801e06fa16ac00f0e350b36007872280d3003c03442c1801e599a143c00f271d0a0e007837084af003c3c74255801e494a128c00f289d08ae00795fe8447003c997420b801e5eaa0f6c00f296507a6007973883cb003cb9f41d3801e5ada0e7c00f24d5072e0079054838f003c9b741ad801e46320d0c00f2279067600793f2823b003c96e4103801e1b1207ec00f0d8d031e007927e8103003c8854023801e4412010c00f0ba1005600a8017068a0084217839b0eba5fdc1c34021801e0054041911702c6154c039851b2e5a005c1e681a1155a01840f2918d00460b4caae96b70622094419f40158ec6003c00a875d0042031c3b385470912071c08e934701022ccc59e8b3f16762c4c29d84bd0df2484c2d24081818e1d7407e814b010103f600780150eba031c3b384890292151c3c18021038e03f4081811d80960e6a081c0150912005c1a29347188a088c9748bbe81fb003c6388c75178e05cc0c1918d073a5b5c4508673096e1bdc63681c318d1031e0e58767023a074a010c76706be1d7400a8017068a2cb401080fd023a31c416693ac8043003c00b8015018e13942a38783091205248c680210cd206742c481030f960f02010c14909120082081c00f0b1205242a38783002e463401087992a2a3792010c3990041031e00a8017018e19a4a8181ce818f1d9c00b835b002a031c0b2939305160724b2b8147004103f659f80fd18e500860e580150ece0084081800f002e0d142a388bd0b1253940d696568043005c1a2810703d200840a59657270a20020f4c76703a7005462041cb802a2cb2081c11d188103ee28a852302fd01b60b19190802b040c10280172cae051c0f785e70396085c042814b0bda16d400a839b06be0d143b380fb00da126c09489bb051e095412b83770ec6154c4b0852b0db6449c14a81d319ba19dc30c908a83a71d6408e85351116210c9078b630e8656449f3406d801e005410280170206595c0a381ef0ece179c0e58217010a01b48ad85ed0392154c0a08961250214ac6e481e90752074a0f4c00f07a503ee3a780fa83a70b5481941cb8206081400b9657028e07bc2f385b3002a25cc1154103802a005c1a281030516539405282570b6a16f405281cd040a154c3c181ff0412189c82d9283090a086c8df4103840a005c3b190cf03da003c33490cf2476082c2f086270aa617240bf84d32ea2258c0b193c30045005610280170a26040c1048061002a072a081c00f0dde1d7410280170a26018427984950ec600b400a8bbb1bd20d140e984e524ea040c45e8149028612447e1841d08f9074e3b1801706b600b4102851300c20d140f481d3050623f414a8fe085073f0c18f8fe111c2242a0d9c01703660d1213ec14f02a600fc3f3424980a6519a122c733000d086e296851d25ed063617e88348133))))) (q (q (q (ReplayFast.packedGroup 6 0x62e0e6818a860f0c1c13a4079869a01e219ccfc305190c36533801685133b7c14442e390de02e2149c3a905c50a0e293828282335394149400d80120034005830c822737dc729826d1c510436026841c8217042c0868eab02323c52086c113236504260848e7d06720434737435180b22b0c5b1411786a22802084c109022d026e7b4809b1d810d3e1c3847086970074598433986724cdc73e433f8a0a160219cd33715b1095e0c983548317180419f40438086062c115825686170c2c2d343238a0a11b20fdc32503f5097e299812c83fb3cec16582c51f01078e16282cb03fa51240f180371fc209b412f90a120860e5419c91bb064e468a185c58b0b75078e16282cb03c6417216bc2d705960b1471c42d79c0e0b1c6f842d59c8e0b246fa41e384d6078a11ec2d704790aae6de8dcf058a372a11ec6ef048a005c11e827503be0aac2a980731192005c16a830b0e5e0d5a185c053002e0d343b442d5892a1d541ab874f035a418a155c06100a6054cb7d86c906ae1da4831874f119108f63778061092a014c00b832306163b8478784e50a8a1b243b4859d047a090411c8251026e526a11ec061002e0c8c18586c906ae014c37787690b3a1bac3618f0f048a0b54155854509ca02e4029945f139e526c11e93550802565424c42ab89f613e436184e51e1e1254b47836104ae517c15542d58a8a01847708495006e43a411c814f2df604dc16a432381721bbc030849500a6005c2a98073069658840b78f7d09c2137c191859b08520eec18d845b02721604154872b0ed10d2e89c808902c64644a234323886e1ac41228053002e369cb4784f913d647c49ce430b80c2054a17eccd70fc62f72167c059059d023e1f3808e85db11d43a9411b802e0d5a088ca491c46295202ec05d29350436089810d1cd104260888108822f3acc08d8116817f0dac6db80bf01f22faa10bce1d21d505be029816f01f2085c0b042db96aa0b3e07c8b16857f2c4c07c8b30848b091405c42b3857e09ca109cf8f04263de2112c22504050abe2cd8482855b3ebc7c382cb1e890a9622c91ae84f73ea40938e8282173dbc762810b1e3109362bb96b30681085e26184bd1431060e25b84ab05da060a105c053178a03e4630419f80a20164074418b8d8648fa0c1c4b70956355a0afc0610a1616d413d40f981720bec0af80f906e62b7a0afc0f901720bec0af805900a626a45d9415782860f5207cc3f506ce02e417d818302be0e443f8923523ae060402c849500a65aaca1f85a9033e055c167818b01f1055e03080b9287e14ec154805900a6510425b84ab02ae03a40e18b9082af0184154818300b20e2424a80530416281c01381568417070c5ac419f86ce02e417d83910fd250fc29d87f1246a16a490d91512ca6038c02c8b95096e12ac67291211749060e1c481830eaa0d720c1c0b905f60fd41b9836700b20e241ae943f0722486c29d87f1175e2e6c91a96dd087e16a205cc0530172018465a40b980c2085c655875d0ec6018405c8015069e0934105941f0ec6018405c8015069e093410596a116e502e63b1806101722dc415289fc81730934105876300c2060c05c8a4324a2290205cc24d0416060c00b80610172067c3c9915121f232e2152c0170ec60a6c327802d1ee5093600e806116a1085e1c4806107d1082e0308bd882134cdc75981091dd907fe697805916f906de2f6839e835f06bc53b82ff16cd062e0db818a83f70d2c2b241eb8bda0d120dbc0270559064623884690bda10ac1cf400f801e43fc00781c9073203de01e91f681d300445d384a7172d004625e84ab1725003e01e8011001e134c2a780e901ee1b2c0c8842f010e498a0c8c4d301ee1b2c0e481b7219217b40f740f78a1e03dc0f540e989a616340e4859f070e15842b185fb05b617cc2ba842b0446095415583fd0cf608ca008c3f30ed1003e00781c90b3e1634a7c801101d20e1c06a8563036e11bc23889ef0aea107c2be842b085a088c0c8873924fa1bc407e913b06d209440939198832307241a684a30416064437981e9130227ac5ae8a712fe20fa20c8c4a3039207ec0f885b30322038c07889bb03fe085c59f8b371676389459c420b96ea2e2c5c7954f170d07eebfb815281d3003ca7c81c901d206dc0f597f702a606de2c680610d961ce496b842513de04940668191844606da074c00f29f209243968727039213cc2f681ef0caa08540c8820b01d106462c6859f03f616040c8818f07a9085628a84e906f907ee10594d681e70dfc8fb4011a9f216340e4805309aa16b4a8191f70a2a0044074955906fd03a60e491f70afa141440293b306fd00461c385ee801f07242cf916309ca58742c487690d92284c0078011003210b40c895590646160437b872705b603cc24d82af04fa1a040ee89cd03f60dfc12682a5042a2694074818b0b4a260455c8b62842b3a6483e9021042a30d2152cc4b00b22d8c538830b054909361bf8681049a41848348afd189509361bf89a501d22604858868b215d003e8b1961d14261da42f981c90b3e088c126800f088e143c21782b305a60bf41e783d7010219541f18608888f284c3648589070e035422389f707ae1ee2007c6c9142616242f981c908aa0abc22387b900c20f5c011800f0de9111e00981dd2fee527a157c4e5088e556422a8a130392) (ReplayFast.packedGroup 6 0xd34394873504921bb437986ef00aa02dc03084950172036c2cf82570946076c132816704e64f140bf86050a62189c03482cd07b20ffc18c85a7060a060c461417f82d2059479840db8182014c0318769069a1ca439a82490dde015405c80db02fe087423681e3202a404c3458fe0843b0d340bf8201863e0c840cec33900c20eec47e851129f105fe05c82d7063e05fc70082cb1cc505fe0bf84f11bd505fe16582671c41036e06080550dde018c12480530ed20d34132834d01b6059e18f8fd081b70d3405c80531fc24e7c14c826f0d2e0c2c598952305b1024e7e880b908da40fa031c6ed0182018c9ea924306be120a031c75501821bb43778055016e1d3c0318871032601841ae860101b6093404980070bea0a3409d849503960c6cbef949081b70ba418f921480c71d3c05b80c10dda1bbc02a887100c20aa405c86e902fa43b4b5982d1019e111c031405580c2015474840b388e23e9c29283d928d5015606d80550ff603040298769069a5e7202ac7fb03be036c140827500c230e406080b7092a05fc300874b0e9e1bcc3aa862506ae0c8402a96b3033a0adc06782af090e11fc05983d502ce26320ced6b30b3a12540ce82bd002604f49f440558b3a087409e852d0a46018424a82bd00aa0b74a7b80ce80ab14b424a820100aa0f541368dc9019d09b60b78f6f1f4240747c3838b1459087603096b30a6245b49ab8201825a04240e0c59701f228b20bfc0db08b6070206dc0c100c200f4b9180db06ae1fec13a80530c4a1da42fa82db022301640298bdd199610244f540db80c200f4b9187fb048a09d461c80c1092a1cbc39a87290de64f143aa86250902036c2cf93a32e3e5bec21c815281b7018424a803d2e464f142408625069a091413a8c3901720e04090909d20b21a2c34b80db0402436a06dc275048a00f41a683810242087405c909d20b21a5c030971f0502014c31e80db22c64e6c237863b0b36136472c40db869a04841c08143069a125405c817f00e6312429483d5191602a416080db02210876030971f2df6054c17c8dd70c75084e02c80530bfd081e312916284031254029862509025b7c57a84d88183005c06087fb0ec6046c18f83ce81831bbc00b87fb018202e20fac2d7040d07a60be80b883831d5408d417d842611b47a682c503f902de2f185e70b6e018405c90ed016e030600b82ab042602e205bc0b90bc6179c03085b721da09cc7f085e50bc216cc02986f30dda188c31080c102fa12648f181f50d2e081c10086ab043a42540e0815303d22cc462d82f718be0eb405b41e9892a01645f781e9057d070613681c10f621ff427694f907661934b0f8c62843b014c185849501720b2424e82f32175081e16a8e3283eb09cc7f082070d56368c10e974682fb02e47f080c104e601846fa8ff904021aac1ba81f529f621ec1a4817d07ca1a2c34b8ffb055e3f021bac0b906ea1254029830b0d2e13bc24e82f380b22fbc15f81e905e65a5c537449d80a62cc417b82f312520b62060c27308da0b5c0fe8201058a030224cd0b50592424a03fc381024201fa241c053059e334c5aa81a917b911b616582c706e9116e18b8048888f5424b16443f815e453a217cf9b1f2e1a3c7b4442d81b62832185cc6100b22cea132c70b017201847218e411ff21cbc39a90c10592425c18f813b06420994288830b2972039c8cf41fb86320c7c0fd41b981762104a2683ad0371103e0018e26876f4474207435b83920734145434b920601642e3411b86b6046a05ec8f301790d1e385850885ff1c9438b40bd940202f45c242f7869631820eac0db14a905ce74a85fd20bd045e31f86330515036e0b9811701b607541a382f713c627c400e92e913c90bde05c815d05fe216406d41d585ee036c00e8a0101b60bdc00e817303aa278a17bc2f702e6036c50b81d513c90bde0b980db01f25a844f6417381b605cc00e82f71162165a17bc0db022e05cc17b801d068e22c451042f781b605cc17b801d25d2165a17bc17301b6007439d83b710fa483c17b93ac876f19c400b4173943e045c5008017068e557c505888313e9045e0b980db01721cec217842d003a5fbc4f183b706de045a217c17327b602e2216d47713e905ce06d89ff0b561d8c0b940db80a61cec06d8a0886030c0405c441f8bb201846e94401853e2d52130cdc31b56098471443f397160a8c50443e98776374a1ccc4b7098628121bac1fd1fc50aae15581e306ea07f21c6c4f30c050cb61cc83cf065a0a2439680172fa2117476d85370dde0fcc8254379a8920de2196c017079e0e6414483e307d20ddc6fc839b0b2215fc3a48727078256dc19682e107190f061f191690782199c39391a287e71a3434c907487d30f3c1448015006e24e43b1801707320f3c14497d108c649d21f1c73108ca5f421e7c763005a0e6679c801686f30b8417341a1a9120c440d0424786f2091c2578ba68713440c47382228507145c14186f486f3091c50440d9af9a036423280a321e2094e39383c081c3141419785050a0e0384129411f823e2d9a1b9c63906190b9e1f4882106e60b9c5ec43738eba32e41bc837314510de63ae8cb909865b5a1b9c0152d422af20e9c49503a5085624a821486d712541bc40dd86f603721a8c35116a90da600a970486cf5cac1444361893a4cca003c0070171)) (q (ReplayFast.packedGroup 6 0x1f67bf8fb7058e3e2a028c07d00fe003402d823d00a102de12d86830e1d01fe05b800d00b6001c03f971b1e8d02de03e805b000e02dc028c011048a01840f491a100a102de12280b9131a04ec04c818d013b3e2434a8f8a81333ddc1488f66811b153c37a407f84160afc16c80f9283e2a7a03ec04506b9014e28f84e90c0d014618f828c8023011408d400d801a014c02287691c6a046a006c21300a601143b486e300b60184003807f0a3a05a40b5800d02360d740d7924300221b8c92186f51f0e54042438a6480234eec030849501da03d406780dd04ea09ec06d82d0801b01fc1098053008a1da402d800700a206d40d8852302b214743718061092a014c08d835d0552490c1228011001a03d403e80e8801b126c5048247097613040d08303001a2e5a008c35d048a167c24a80b900a6130c04692eb0022278c51991eb1415004624d80f523ee0034008408d80a6023407a80c4811b091c0e1839880a301fc0da851d0426125400380531716091424d84b70956130c51680f523ee01440068d5680ff014c022876924de046a03ec0ed0236125402985230a5a088c03e841909ee0ee419b405b80fe01140298769013a01641898007013a01141ae86e300b602dc0e082450172510442291db279a154c02c815105b21574a4382a10132090c0a4808d1c3e040478a408d89ca1b8c2ce82ef2b6a023410c40b7813a02dc003831d017e22e444f40c5892a014c0cf8027030502fe8c28110816f1b6404ecb5501f22c5c03fc0450236014c062405b847a06f2022c75500b602dc022834d0ec602e404e8b75171e01fcbb9409d80b601141a687630e66001c04e405b816e011402d8275069a1d8c39987290e6a1cbc00380b900c21d544c080f3201602fc15c8fe10d2a4272079c7630eaa01141a6837e81b7094411d40bf8b3e13ac0c78442816f1d54022834d00b2036a02dc05b016e01141a687630eaa02fa05bc76316aa016e022834d0ec602e402c80f30eaa02dc02d80f70242111454241218ec601141a6875500b62bf43b18045069a03dc02c80b90242111453a41218e66001c38182a3118e4a1207bc05900a607fc5d98a810e060d9418040b7816e03cc3aa8045069a1d8c399800701a2035407c8495118e0fd407b81c502420d7c8fb40f781f2016424a80f706be0d948fb8b1a81ef016405c80f726ba125c53a412180b202e45428ba3096e5a5a07bc0590172225444b923524f65de41c8830914f503ce3aa80b7024201141a6805901f21d8c0e280f7130203cc6c3805a81e701141a68763092a03ca090c059008a0d345a9836f017103ce06880f281ef03e402c8045069a1d8c05c805303fe2ecc593836505f65dcc9648181112e0da493d83f3071d02de3b1805313d61d5405b8733008a0a3402c8045069a1d8c4c08d8701ee016a04ec059130202e41c082fb013903de022834d0ec612541bf80f7059d02de3aa80b7008a0d3406dc763017f018414e84a3017204840d487a517f502de3b18b54808b02fc05b873300c2011448683bd01b502fe3b183550e6a1ca405b80bf008a04fc6dd8dbd03f504fe05b815f0089036e0598a6681830c7c18340bf816e099c3b1873306aa030405b82670e663d8c05f876306aa1ca439a872f01720eec0fd8de70592372a060c31f1ec502fe3b18355016e09c40e887330e5e0b8a05bc0b70ec61ccc39487350e5e02e40308fb71bc2377c7a482c91efe03047e190f111fa02fc220835509ea4672060c763063e0d5205fc06111fa175c8d040b78e661cd43978f8b1f6e018428780b9058e3dfc01e813b0c3502ce77083eb26a5024e669801d16a901fe03f818910d101fe0ad8b1c80d305240ab40638072179c0f9405d840e1ee202dc42d00b2075202ac1392971002e0638752800f0154031805d000e1ccc39a872900160c8418f834d0a520672005c0611545001e031805d027a002c31286f30dde015406080b706ae0d7400381d3063e0c8403485290a46125419c807f0126072c037805b046d024e05c8053012501fe05c80d5089605bc1564069863e04f424a816502d60ce455681cb06365ed202ec0630016189437686f30dde0154060806100a601a41ab950f0ed20c5c22d805d26ae45b4b59853080bb0d5c22d862500fe159c02e8357063e001c030833911fa46842c480b280bb017429840b38172014c11b8083012705bc27082ac80ff0c8430f80612d665e54235853080d3018c37780550182018439987350e5201a41a6923280d304fc100835480c71bbc02a81e880171bcc3778055018202e4030806302361cd43aa800b026e05fc7988069057201fc090846d03fa0b14807400b80aa1bbc03180db02361bb437980b70172018404981f50015024e04980550dde018c06d811b0eaa1ca439a80c1048a02dc03080bf016504fe05c8de71b7a0b2c6e740bf81720e0c05f8dfb1c7a0b2c72d40b3857616fc31385c50dda1bcc1c983a507fa0ffc9a9939b11fa02ca049c0550dde018c06d80b70de61bb408d80610b3e002e0058093095a189a06dc0b900c20aca049c0b900c216fc30282bb04e5002e13e8153001613aca7c83a51d9501a60b2838080c71bbc02a80c1016e014c03182490ed21cd439480692a2a024c18b8321063e018412680930c0204fc33e4093869a4f140c5809280d3030402980630ed2) (q (ReplayFast.packedGroup 6 0x26e5738306801f003c04d413f801e04fa19ac00f06950cce0078630823f003c08f4161801e05820d7c00f035d0cc60078350838b003c0e2432d801e312a139c00f04e50c9e0079328864b003c1cb4321801e543a18fc00f12ad0c7600789528633003c6064317801e3582189c00f15e10c360078af68617003c3b44309801e0e0a183c00f19990c160078cd28607003c5604301801e2f7217ec00f07090bee0078cd6837312d40dc42f99d060bde11d82cc803318e45338533001200641f0406982861624034831b22c10bce09c963885df003c66742eb801e4caa174c085059d0b961b088250d0e201a171c417059d0b7600782fc85b7022416742d9a5da0b3a16bd3d3059d0b5610482cc81cb003c0728cba81e7003c07942d18c9a02f2167caa5001e332a0d1c79303450b3600782d08127003c04942cb805e00cc08042c7801e27aa025c45102fe012c08042c5801e2d52160c68b1189036e24082550379001e00380da857f001c75c407d800e01f205cc007017109860038260857b001c21742bb800e0d6a0b9c00702e50ae600383b6822f001c08b42b7800e0dda011c00700450ace003850c855f001c1ce42ad800e1232155c00705d506ee00381ba815b001c056429d800e176a148c00706a50a3e0038342851b001c5464221800e0882145c00725ad0a2600385c28503001c9d9427d800e24e213dc0070ab509d6003836684e7001c4524271800e45ca137c0072e8909b6003911c84d3001c4dc4267800e5912132c0072c81096e003893284af001c70a424d800e552a124c0071e09091e0038daa848b001c7284243800e393a11ec007200508de0038e4c8463001c780421d800e3ca210cc0072189085e003906c8427001c7c9420b800e392a103c0070e71080600390ca83ff001c86841fd800e41d20fdc0071d5107d600390d483e7001c7cd41ed800e37da0f4c007200d07960038ffe83c7001c71441db800e38aa0ebc007218d07560038d9c83a7001c6cf41d1800e0cf20e5c0071d4507060039070836f001c7eb41b3800e41ba0d8c0071d8106ae00390008353001c7a941a1800e3ba20cfc0071d2905be0038f2682cf001c795414f800e3ac20a4c0071ebd02fe0038e708167001c790409f800e06dc54e86350c6e323c1308580811b193c05e4081817e097201bc03d01661222006c037029e05bc006809e806f053c3658315000e0a2424a800702ce053c0af808108ba1d84393803702920f54134819f1db5020632a865b04aa118ca7c845d0e4e1b2c1d1858d011a18740409639006e13a487881e4833b001c866414f800e053c144419982c60f520a7c0070516001c0a780d302ce196c39684631bf20ddc1e0813901cd053e0b3858d02be1c9c0a7418d800e3e520a7c007029e0a220c1c00702fe1174145417f800e0a220b7c0071002059a0b5c0071f0505a60038dd282cf001c1c3828a82af001c839820502ae3a9c8548229041e434c6d9902e82af001c0ab907282bf001c145415b801e28ea0acc47d04ed055e11390a8817b001c7cc409b800e026c05e8157148e0f4205ec09b2f9a0fa4388859d08ca164204dc0bd000e02e40038061153a026a030c00700c102f6388859d017a0fa42d785ca82af0464a9b8110817b001c02c8157017a3b020abc59d0b1a001c6e98007017208b40304151800e3c0a0a7c0071bf20ddc2c84149800e02940518df906ee468a09fc0070b16322c28b8397035637e2098c0071f2d04860038e788237001c1e84119800e4eba089c00706f10446003836c8203001c08c40f9800e0a3a07bd17f2cd503ce2008b2c81d3088caab40e7829e039c0aa40dd8052085a06dc5bf0b6e04741ce40d98c720e7a062c87b07a90306106901e817f16d42e7407d83ae433434a906e802f00e42f680d8801f003c00ac0071ed1003e03e80bf2a6e01f405f80a5039a005c003836d1ba600e4a6d858f002a003c6ea839b061a030432086430c7e036cb1c8139089603147d58fdb1f69036e2c48145065e534a062c68b1f35030600b8373061a0ef41b640bf80fa005c00383d10972003422e8f6927523cfc7bd89c31f06001c7ca80bf05ca3d4a05fc0070462129203ec017000e01f405ccec12faa3da203ec007002e374c6ea806101362a7400b8731045901867cc8f6904de3b02021c2d32cd1003e0f6800e801b010c169800c808700342548016801b005c003800d00860a2408c804b8c721cb427f40438086001c1b84045800e026a006c00d0ec6005c2e68007065a0e6c19489d0808754dc196402d8afe15cc2bc856d06661562008c7110a110036003828b001a0ccc19a8119014a005c0898e55006e172c22080151272162419f400d8366001e006807d079e0114016804b002e001c0088325064e02e41dd80a50b960054a6a844b29aa0c94193806102a6070c24a88c9260611e411c813100860d2205cc02d074101f60068017008a00b403e800d002e1144030850f009601fc2e58015013349d40a9407f9dc2039c9a9407d88a202e4be280c100f9016e034854700e5014601984f2801b014402d819900a20264228807f001a08f204cc051008a02fc022811b00a201141ae807f03c200f402d806102a65bec062809900fd031600680070a8a0cc205fc35d04e902662a281d3068101f604c807d04de10f475e82c71d91) (ReplayFast.packedGroup 6 0x442ab41ef80220e7a0f2c01108f506ee00897d0832f00441574079802201e20bcc011055505c60088512829300441c3413f87ce137a096c3e7078d047620d82ce8237104c1674117882a0b3a089c4c5059d044620282ce821f101c1674109876a0b3a06fc4d3059d034e26682ce810f021c16740cd88060b3a062c411059d01c603882ce81630f7416740af87b60b3a024c54f059d009e18f805911bd003e02480590602003c16e82fb00221b24b6b847b096e026a007c05905ce0cec18186e3001e4f541af8928801f167402c875502e20c1c2c4871109ca4a7c43c8027005a003c11b834508e6057a013c05902e20c1c247963f2882168c0ad8027059d012602c83010092084c0a583032d421d5417d40498296016438c82dd0e220c042478303256e0d7c05782cd0a8a1b44371942705e2538c02483450c7e046a024c05906021c6416e80af059a0c0c95b835f091e01240ee85450da21b8c08b82f0815f0164956830281470b3c8a5815a8113189416740858e9e0c2a041c2cf09ae056a03ec08302b501d6008858d070e0d32030c4d1059d00be03e80bc80471f5c364802f0082008c9bb87b8804701042f98e8d005e45940e4801105a6018410380230c3a0a4a030d165005e17cc0e480a2805f07242f987d700823a348b28543005d014e084804b825a056a017c0110d92008c37a401b81f210740954017806a005c00d85f30fae4594746814b01120bd200dc873002e006c0a5895d005e159c2bb8206805f005c0bd8017006a006c0a583c30112102c03a94e1059a0c94ade82088037005ca708011005e0f341d4895d0a8e006a017c017006a00440178085052100be9a1858b0572044a00bc04b02a6005c017815f0b16012c364820704da15c42c584e505163b84153404b805e005c01a8011064a012c1e2931d26860aac14584e50b161c2c06297b515360a9c19c404b802e00d4025917b0daa2014170404b881600bca7084fd07ae1c2400d402f92ba5f642a1801107520f34a70801a802f538400885f30fae45942a18017079a006e364836a802f459401a85f31d1a1f5ca7086c90a86081c384836a8023005c030802d002e0b2c00d81bb0ec2043c00b802f040e004408d402f805a005c16586cb0a05005e0668491005e005c016810f0e1602bc02885ed064a034c0258261253e10cc333404b832e014419285ed006607bc11782ad0c7202c42c0852100a614bc025828281a705e4066c017017102be00b80ae805f005c016810f0199005ea9b802d005e006c08780d3001a11740a4841f002d034e00d97cc819b12141a140a78462079413582168147187408e401b8036046c00d813f0146536c08840a3814e006c09f80a3019a1b2c1a940a78036046a051c13f01a6006c06680a701460d4a053c13f0036043c0af84510a1e081c10d84248147140c088401b827e028c0668179014604fc32d80cd005a00bc094801b021e00344e1814904a213ac09c83c0814704fc016802f01be0e541158485284a0c9405180a7021e1c9c39690f10a2e259a115c10f056d006e115801a827f0184022810f045a04fc05c423781061742116c325095108ae0e481cd0019086e094802c821f1634087873100c1043e398810f0235084e1998b6083c7132c16741db8aa20b3a056c265015907561208221059903160808129031a057c08080a50222034415d832503aa3dcc6ef8699018a3ec20eac3250d261a5c6e38f71018b1bbc37686f3062a03120e9c23905a9071e4a082ce82d32d6c02c82ee827f05a41164011814a0042031d1b5061500e64b58059065900de2bb8571006d00b60168063007200ec23185eb0792006c06f83950146029cbe885b1023a04fa08cc419059d00e6031802d0232509419285ed007207241f181c70242084c0b483c10afe170422e818d07de0b3c10d822b25060bca08cc063005a54dc08c41cf862e01645d341c7802a0a6c0ad41498ade0c941c6406380c602f4160802d086a046a031c0630221043e052844080c7005405e868b04c6179c016806303e605240c5863f08a21bb42c9825c802300441a3830a81c31d8419a402d80c200b405c40378afe094a016c10f04be00b408781c708b2115426982cf006e2a74070822d048a08dc1f881d281c3075410583f1048500de0878037038e0a340e7830b0c72116412d80e0839f11641a141c7afa2537c057c731068500de26a87612fa100b60878533025a076c31c85570e4e1784333804b08920ab4379802d04b202bc14a82cd0c3e08540e38325006e096a016c5e1055a18e412a86670096155c2c68295059a120430f82f1278a00b40e784a904b5076e31c85570e4e1784333858d03b6078c2b2410f82b60184087853301710d4e2c68347040d045608a81b086a31d1c185434d8e0a081a1a5c69501790b061608fb28693048409883f1042509ee0cf834903810386070827a868304042f48340821704bc085815a862704048a6817e825704ac087815a841b17dc10691a483fb0c4c34b868903f90c4e0d9868b03fd089e113816a861b0c4c326830c86930fc410b42b7aa2e0adc39390f0840306cc0e083ed042d07ee0fd820107e207d21a1c17f04b60a3411643418202568c0bf407780ee0b3a19fc3d9059d07660ec80b7049e5c5a19ec549059d0cde24d84b305ad0c6618c80591645)))) (q (q (ReplayFast.packedGroup 6 0x14162409181b6054a030c58d0292003403b80930122018400881f12e461ee430a80d5059a186415081c080ef05240088289001a17c403c80610022077c09680770b1a052424a87250ec2041c214846f206e0c6c2758055251d028e15182c480f315140a486c90fce115c07c40778292004406a80f880c30974024800d001e16340a4849500c2079403c82810afa065404883d524fa02c403b80f908ae1bbc08c40618eaa018203ac13702a9018608980750146052424a80c9001a018408980752e36028c2c6814904e602bc07c84570232038616d815280eb00340a48495000e01d40cb80930e1203843848011092a07841be40e18b1a0524006809103e25c8c2d99316819303f434096de8177052408040a38e121c14118400f801e1b240a488fd00860402050c1490022016606a8100801f16340a482b8800b00140fb800e800b001402c8301001e1d6c02c88b105f501960fe80bc804f12cc0c64005801e02ec0bb8005004e02ec0708065001e016407480d1092a0c1c11180a101920baa050c059060e019406880b50142003c8aa80e301ea048c0b484a108420b9419e80a3022e161c1e58875042503a6002802701760384007806500b20c1c09780f9020204cc0f3810d01d252243ad891281d3125402c80e9044608bc07180f524de0d7c0b4911105f5038603280ed019604ba05dc027000a003c12280830472003c02c8307017603263ab82d1042502ee0b4800f00b20bec89f86b4804f003c0028059004e091404182390eb61d840b48213060e44fc17d4027801e009c35a40a1801e45540ac4027800a009c007854b0eb6019c0b487192b4201641838951007252a2033c5ad0ad203d4249852d0fc90196013800f01c20982013c00f048a05da002c0ff00b20c1c0338005001e019419e80ff0b32051c1098f3701ca064c0ac8583029a25d40a280270af6003c02c849505f6127c0b481e3067e0c442494027801e160c27281930c9a02ec25d859900b2160417d849f02d2078c2188da91e19001607f809b00ca003c02c8157004e0c740ae806705f61b7c35a85950a7202ec271864d0df2371435986b70142157c0c2818703461dc4907882f102a4dac2fc92550cde00140d340a18df2165429c84e3033602843c9878d111e200c41981a708464daa033c75b001d019607f806500b24c7c0dc830680cb019435884c101fe04f4007954507560164181830702ba4e443f9406582da039409e80ff0192003c3b0800f0b0615042cc82130dfa019c05e872100ca25d2033c18900b20c340ae853f00ce48b20b6c0ff001e064c0b6817b0e161b5c0bc9545029a27220bdc059060e003c2c185410b32084c4ba864d0da23eda0b6c13d01930164181931f00ce03220acc059263d055e09e8059060503fe0078761027a003c2c2826302ee131c109800f00b20c0c0b4875b00b203fc17d413d801e01642a6813d25fa0184afd8169028e084c3ad82fb064e00e436f86f901c626120a3c761001d04f600786b500b20c1c05d84bb02ca04f40b484210ee2204440b9397110a0beca378141a3ca039209ec49502ca003c2a693ef009e051c039814107a904c604481bc812715a42bd8206801f01641828093060204f41838131263e003c07292c705f6055c3aa821282af003c07292cd0a7604244659274826301641828535012604c209ec059060a12dc02c8305012616a442291db279a0c02098d3dd06010486260818c81b317b406c8278822b11544e4410b802a045409041038c0225ba066c0870265023e25f82c6809f0b34010c015044e056409882050242023c010815f01f2179c0668129137a0994150804f1b8e0e4a066c0cd0042055a066c229002a1a5c7aa820f1f0d00861028021138609aa047c2291b81008600a8131024205640bf8c39064a00cc15685e104520814150817b011e26bc300863304ca042c4b7810304aa013406682510a62008409e83d501da05b2047c22902f604c40908205011e06a41078f590d223d520d4d6471f19023e0628265011e25ba0bdc2691b7d023e098815902fe30e4192803302f6023a010c2ad0bc218043198021242a46220acc159024208a40d48211002905660ac826b845209ba052c0a51b510566114826502b236fc6e38269841e3732132c6f3026105660988205006630e42f3832502b2023c4b7817b82f61812047c131040a023c376887a82b304c461c8325040a056401985e7018a042c0868137026208141c94229826208147244131802a05ac114813084c70cf403085ac84c306ec05e425f815e14c212ec10929f1096e00880d50435096603e911684a70cfc08d415b811204fe024833f0239045e08e956d022d041e083813e826704cc0ad412f825e056a06fc0df02b5034e069815a810f021c0ad407180e2056a128c2e902b5035606a815a848b13540ad42438992056a11cc4cf02b50496092815a824f049c0ad41298252056a03dc07b02b501be037815a8247048c0ad40f181e2056a07ac0f502b503b6076815a8197032c0ad40d181a2056a077c0ef02b5027e008809e846f14944b84191845a064200cc1cd0031036e24a80da806f15ac01b42318d520bfa117c1cd071100760a48268801f00740074081810209da003c011000d036600880d8845b00441a741eb802207aa115c0110565086e0a48fdc8413) (ReplayFast.packedGroup 6 0xcc026805a80bb15b40c8848a80b75a540df404d809a03b4a4483d4806f00bc099400d805e0084006803700b6012c02080e5053a006c057807506c6072c0eb83ef04310106156804107620f4c063871127aa0174030848b04f20742030c1d52316040a02ec711055a01041d883d3018e4f542ce845f089a006c0bf81d509ce062c9ac86ef2789016e01782ad006e01041d883d3001a008402d817f0036122c6ba81d10016039403480af0036080407081dd00fa028c03a91d505cd016e01782ad006e01041d883d3018e003409781d9009a02ac9ea85dd0cf202b4021c07b009d00de006802f004200b401b8471020203e49b385f30b1204b201bc01902fe17b40f58037284d006631c80d90412018402e400d805e00843a7875b00860034016801d00ca121400c817e801b003405340438e9e1d6c3a687490b3a010c036801d005e05fc00d80910082191c01086110dde1bcc93a805b011e041407f80e103ba4d4a07fd55b058d023e017817f0036024402d848b0082012cb4a8033046a023a036c02f0082036407f86ef0de604bc03680ab229a0414194805b05c25c7a07fc02f020e010406c82ad004203fc14381090c1a074a084c02f0c1e542c09740ff89d203fc29886f1278a15540e94107884e04ba07fc4e90b7e146402d88b2808700bc020874f0e920ab4b45931b07be0a1c02180d9229a0ca49e282250dde074a021c02f00820ab498d83df050e05fc00d848b038600743778043278903e607c832300810336197895a804300bc01080cd0599033e16384ab02d1024e185825b000e05243658092814b18044a8407f88ee033c300818b12a201fc238402f81aa00bc05240a781ee06ca017c18d01aa00bc26d802c805f129c25e80d50022084c327802f017a05c4232968b24c2073a017c0d50022029c231802e814f035407b8201014d03de14c80ae814f0354052c04f010e00b2048c5670aea11a2047c2ad04ea0f5415a8287026e1812020c04108e101fe00d8338801b129c006406daa8200c402540698c02017e11a896e80bb054405383ed0491016e43d91b10095015612580e480a700046d0877c8077031c17640238046006c088810f03a9008e01f803b004600fc02993150076006c080812903a9014e00d828e8047006c14780228083006c080403b8bd60452011c10102be00ec052401f8202057c464812926060be200ec055057e1a6434881f480370374048801d01ba006c02f806d222d007606e87b9011e0074229845708aa006c011841f039203a402e80f906160c84154843f00b5007600e85f3008201fc06e87b9003e0b6c04481310a56047200fc0dd0f72023c00f85f3008201fc0e4812d00e601a200fc01d0036023c06e85f3008201fc011841f03920a141e9845f089a09540748c3906420c2c02991b10552007c2c0401d8be6010403f80dd00461ee420f81c9003a0a1427d812d00ba40dcb6682db023a1aa40298525003e03da00ec77f01ba1ee4047801d0be6010403f8023083e042416d80892d9a04fc08e86a90a4a055409c84610466452407c401b811e0b6404792fd011e17cc020812d01ba1ee403f845508ae13ec0e4814300b601cc00d823501f2093c1b5408f81ba1ee42f980411392023a074d1b70615023e16d80890a3621cc0de4023800e008a02fc0dd0be601043dc83ab00be01f416d89c9011e126c22a82c7107a211c40480e906960052047c07d05b6023c0c640fd853e05ca079c0f9176e0a9c22985890266103411940e987ee14041fd40dd83ba013a002c00501b9038600280f281b700140d740d7800a0cc2064c005137d030e00280c2817700148ca4001800a0002051c00514e102860028bae810300145b14077800a2d7203ac005162d01862f581ee80ab0afc0ce868f03fd00be0468212803b0194300802e801f0014051400d897a073a003c005001e047c006858d0292004424a801d01aa0154003819705721c24030815302420972030c0db03c205f202ac011003a035cb8f800f001a1d542c681490d921c9437886eb0dde054c02a8075251e0184233856f0a6208dc1194061889e1dfc2c082db0a4a047200ec00d0292125400e822d04364d4c0a99037007e15d42b7842b0126154c1ea80fd0dd61dfc0b1825e801f001408f800d0eaa16340a48495001e007411692fb26a640dc3dc803f07aa04ec040400f800a047c006858d0292003c0cb82b900ee1092007c0050022035cb8f811f0eaa163436487252b8223f402a928f01010036030800d2e360014050800d059a047c030800f0eaa0a843778081022602c630c81c0801b0184364800d0b1a004439286ef0ec2054c05d80d501ae0154b8f8241251e041c16d408180721a0412b400d80c200342c681490022125413b85f1083e077c04080df01621b24096846f27be15bc21586f10dde03f411f81f9227604dc1ea40b1810201f4048c005035e05aa040c011001a09dc030858d02920204237842901221b243b0810701c10246006801104ee042a040c06109f61dfc8c88153021e04dc88b407f83b6151c0964079916614c2030c00d00c201e40f280810f7208aa03cc005001e05f408f40778f7205f2030c1970e1215c42bb81490516079424a8007001a1634153935300fe3b841df80da801b004424a800d00f201dc00381970e1201840f08090815f)) (q (ReplayFast.packedGroup 6 0xa000c7190076000431c863500061d6c00582fd001d002e057800300021d6c0068266800700bc3268719017a002c00180170bc2011401e8637036600bc25b84a1066e33ba00bc02f0016193405e8719002e12cc25b84a10092006467740178006002c0d94003805e02bc005864d017a1c6400b801d010a00f412685eb0005005e005818d015e00bc14f84b3096e0224620400b815e0054163802f015e008432680bd0e32005c01d8639008600b4015800b059a45d407e400b805e193405e8719002e00ec31c8043004200b4015812502fe0c2c012835f01c61bcc2e48001006e077c04480070b4603bc421800b22a2028cb4c8074805b04a4062805f02fd00ae057802f0e32193405e80170076099c1af80210de6172424d8001006e04ac05a80cb01a2013c7a880750016497c0514021805e1c6432680bd002e00f415e4017805e193405e85e90e3217840318545009203a42f68037004609f40188348800300bc32680bd015e1c640008015002e00840218685007207ca010c75b00030b1c38c85a1061600bc8fc800080330144129400584a24e8a000c0050dc6008400c866d005e1934045800101790016057802f0dc612dc32682a3288221248fc8867000900a6bbc802e804b1b8c3aa8040800b001434f401781ea005c2be82392cbe019a00bc23901ea203c0334013800e0632002c66d0031000e01784b3094212dc0b4802d058d000602580170baa013410f8001000609fc0d84003812e0012000c04d0d1e000400181271e3a000c0258001009a005c10f82cd00f601bc093827f01b20734009805507aa04d40a784b1006a1eac0b38791027600ac0b74013800600040268017043e1754093804b04fe3aac00280950025000e02580010046015c001802507e20872012c00100ae02fa001c04b04fe01343478017043e0004011805700b217540699303004a39947368029000a000c10640258baa16e401287b10ef6014c03580471d5901663088e731e5a3ccc75a840f0191015e0258023009a005c10f868f01b2184402d82cd047607ec02b82030c1a071a000c001031900ae16482b0802f000400b80d90355005e026868f01b23d2c02c8639002e03647a1805d009a012c13f80d900c23cd40158eb680c3036402c81271e2101768e0874f04ce02ba02dd24905ed00ae0158a590175013606c81b70096013413f8eba809b00040d9804d0baa03640258611004608840cf827b042e103c002404d8baa012c02680972e0e0012026c0010166049c0d940358e5a0132000c699000200d431c805b002e085a02dc03500b3184406c81d4806b1a4c05e40018d321a4c24d805900020a5c23c8f25018610d47774001806a016434986990ba60fb40008eef04ee3f7c24d82970c220eac1718071010e0b346d880c080b3012c13f86990ba60fb40d08001806a10ec01583af22be0002016c33f0059005e00b85eb0075014e075800480a317acab5803d05ad005615180148023004401b8212800f001c3e64017800e005a026c0070681012e00381ba808b001cbcc4043800e5682020c0072b1500f600394fc8077001c3314037800e06ec0464035897600ba019c007114d00be003809a805b0cf408d402184e2039200fd55701c9006692180e480270c3c341400f83a20392006c30f0611002e88b80730331001e0038009801e0052003c00900160044003400b80120914185800b0012090c009801f08ba011400c8009048a037c00580130486060c00f845508ba0d2422c82050b3a10dc010959f012a00344ad82a9058600b402981b0805b08f40db868f06a207a2006c1ed041600341234021839a1674388824b001201bc03d81ad07aa13ac15240198016002400c80de8027002c00480df0026006607080b10599004e10980090026077407b864f1ee6117406c80b880270064009800b01b602747b340198552004c2ce800908ba17b4010812b00a200cc1e9801927320852010c0090bda11540098127005a077c04c8009055216749cc8019adf60a92009c6e303921674005800901be01f488b81bd01f6154c03981630efe114401e82df063605541ea82a9025647d405482a4801b177c002400b8012090c00986470c22091424d80df0292084c052800d00160b1ca78884910ce1a6c01c859d108a47ec07080d5055a0f4c2f0844908b2008c12a861f090213a401d84750dde033415286af24ea060c195807703ba0394a0482e680270064010802f007a5c8c2ec8009001a008c12180df0c3e1bbc37986ed0642039c009813700f100be00680dd0043003402c401980120034003c02301aa08ac3658006801b184400480df048a126c008821301ee193c005c6a310d648d4a7882c6801300240bb8092801300bc006859d055a0024097813301e203b401a83d5044613ac0c7926f01e60c4c22f809f0035002601782ad08e2008401b817f00320ec46ba8639009a031c02d8009016e002c0218040801705fc15686390016012c03d86e90206074a02dc02f055a11c4010803702fe00641d88d750c72013400580c7001a016c0ec83a700fe4c0c0e9405b809a00bc01b817f045e0032026c02f004211c401b817f003200341bd829d025d00de017809108e217b401b804d005e003409981b50b3a1d3c00e82350de60e4a026c02f025d00de017805d08e2036400682ad006e) (q (ReplayFast.packedGroup 3 0x400480210eaa00140128160800b076c0024025838a438c18c402181a6002a00ec003003a0b1c00d80291086069404080d700724e2a00ec00300220004005802329f20b1c03b800b00120054069401b8eaa0006000821280330d64057401782ea02ba00ad3c1005d003e259802e801b000410980110b16052c17394f90d92006c0be803f00660ae2005c04f00160024043815a8017009c01740038d6a0006017864d017a1c6402180010c66002c33e4001800600042f485eb0bc2551403b801d015e00bc00a823901060b940b44001805e00040c0856d0012000c3ad9261010208e437c81690072378c329400b8eb6) (ReplayFast.packedGroup 2 0xc1638001005214f44239255002d0006051801d0006000403a800902ca007c0a080f5000a033c3408039000e3eb2000c021001a0b1c008800102ca0024007800b002a008c12c94f9059a006c00c80a0801f003c009400d80420584006801507f1001600480048043)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33567 : (runProg 6 (evenMask 217) (s33567,get4 s33567 0) p33567).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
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
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4619 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5965 := (m.poolC false [3, 15] [40] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6281 := (m.poolC false [15, 54] [40] 0 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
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
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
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
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h23 h27 h30 h46 h56 h64 h74 h78 h80 h87 h88 h92 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u91 := (R u27 Z1360 27)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s33567 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3642,(R Z7455 u30 30),(R u1 Z4 1)⟩,⟨(R Z986 u91 91),(R Z4758 u78 78),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1870,Z5261,Z1870,Z1870⟩,⟨(R u113 Z2602 113),Z6336,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z182,Z3875,(R Z7673 u88 88),Z182⟩,⟨Z1138,(R Z4916 u78 78),Z1138,Z1138⟩,⟨Z2026,(R (R Z5424 u23 23) u87 87),Z2026,Z2026⟩,⟨(R (R Z2837 u87 87) u120 120),Z6779,(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩⟩,⟨⟨(R Z350 u87 87),(R (R Z4198 u23 23) u87 87),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u27 Z1418 27),Z5034,(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R u43 Z2212 43),Z5600,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u45 Z3119 45),(R Z7002 u30 30),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z618,Z4452,Z618,Z618⟩,⟨(R Z1621 u91 91),(R Z5147 u78 78),(R Z1621 u91 91),(R Z1621 u91 91)⟩,⟨(R u109 Z2328 109),Z5822,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3392,(R (R Z7351 u16 16) u80 80),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3684,(R Z7509 u88 88),(R u65 Z32 65)⟩,⟨Z1003,Z4782,Z1003,Z1003⟩,⟨(R u45 Z1892 45),Z5290,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u124 Z2668 124),Z6444,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u65 Z221 65),Z3984,Z7728,(R u65 Z221 65)⟩,⟨(R u56 Z1220 56),Z4943,(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R u56 Z2052 56),Z5489,(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R (R u56 Z2865 56) u64 64),(R Z6846 u92 92),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4258 u23 23) u87 87),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1498,(R Z5065 u78 78),Z1498,Z1498⟩,⟨(R u107 Z2233 107),Z5642,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R Z3183 u30 30) u46 46),(R (R Z7109 u30 30) u88 88),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨(R (R (R Z696 u10 10) u30 30) u46 46),Z4558,(R (R (R Z696 u10 10) u30 30) u46 46),(R (R (R Z696 u10 10) u30 30) u46 46)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5170 u78 78),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2435,Z6008,Z2435,Z2435⟩,⟨Z3462,(R (R Z7371 u16 16) u80 80),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3756,(R Z7578 u92 92),(R u65 Z71 65)⟩,⟨(R (R Z1041 u88 88) u92 92),Z4836,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R Z1965 u46 46),(R (R Z5335 u23 23) u87 87),(R Z1965 u46 46),(R Z1965 u46 46)⟩,⟨(R u113 Z2725 113),(R Z6554 u92 92),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z268,(R (R Z4068 u23 23) u87 87),(R Z7764 u92 92),Z268⟩,⟨(R Z1306 u91 91),(R (R Z4969 u23 23) u87 87),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨(R u56 Z2068 56),(R (R Z5535 u23 23) u87 87),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R u124 Z2973 124),(R (R (R Z6923 u16 16) u30 30) u80 80),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u74 Z488 74),Z4336,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1518,(R (R (R Z5088 u23 23) u78 78) u87 87),Z1518,Z1518⟩,⟨(R u107 Z2269 107),Z5736,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R Z3235 u64 64),(R (R Z7299 u16 16) u80 80),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4620,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1775,Z5200,Z1775,Z1775⟩,⟨(R u113 Z2513 113),(R (R Z6240 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3519,Z7405,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z146,Z3823,(R (R Z7644 u88 88) u92 92),Z146⟩,⟨Z1098,Z4882,Z1098,Z1098⟩,⟨Z1987,Z5377,Z1987,Z1987⟩,⟨Z2780,Z6684,Z2780,Z2780⟩⟩,⟨⟨(R Z299 u78 78),(R (R (R Z4136 u23 23) u78 78) u87 87),Z7833,(R Z299 u78 78)⟩,⟨(R Z1355 u92 92),Z5003,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R Z2101 u120 120),(R (R Z5558 u23 23) u87 87),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R u124 (R u107 Z3028 107) 124),Z6963,(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R u43 (R u27 Z532 27) 43),(R (R Z4392 u23 23) u87 87),(R u43 (R u27 Z532 27) 43),(R u43 (R u27 Z532 27) 43)⟩,⟨(R u27 Z1573 27),(R (R (R Z5113 u23 23) u78 78) u87 87),(R u27 Z1573 27),(R u27 Z1573 27)⟩,⟨(R u45 Z2311 45),Z5769,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u128 (R u124 Z3302 124) 128),(R (R Z7327 u16 16) u80 80),(R u128 (R u124 Z3302 124) 128),(R u128 (R u124 Z3302 124) 128)⟩⟩,⟨⟨Z922,Z4732,Z922,Z922⟩,⟨(R u107 Z1828 107),(R (R Z5227 u23 23) u87 87),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2549 113),(R (R Z6280 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3591,(R Z7432 u88 88),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3654,Z7462,(R u65 Z20 65)⟩,⟨Z991,(R Z4763 u78 78),Z991,Z991⟩,⟨Z1877,Z5268,Z1877,Z1877⟩,⟨(R u113 Z2613 113),(R Z6354 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z187,Z3879,(R Z7678 u88 88),Z187⟩,⟨(R Z1142 u88 88),Z4922,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2034,(R (R Z5430 u23 23) u87 87),Z2034,Z2034⟩,⟨(R u56 Z2843 56),(R Z6784 u30 30),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z354,Z4210,Z354,Z354⟩,⟨Z1425,Z5042,Z1425,Z1425⟩,⟨(R u43 Z2217 43),Z5610,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u109 Z3139 109),(R Z7006 u30 30),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u45 Z628 45),Z4516,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1625,(R Z5151 u78 78),Z1625,Z1625⟩,⟨(R u109 Z2360 109),Z5852,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3399,(R (R (R Z7357 u16 16) u80 80) u92 92),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3710,(R Z7526 u92 92),(R u1 Z41 1)⟩,⟨Z1007,(R (R Z4813 u23 23) u87 87),Z1007,Z1007⟩,⟨(R u109 Z1918 109),Z5298,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2681,(R (R Z6458 u30 30) u88 88),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z231 65),Z4006,(R (R Z7737 u30 30) u92 92),(R u65 Z231 65)⟩,⟨(R u27 Z1255 27),Z4950,(R u27 Z1255 27),(R u27 Z1255 27)⟩,⟨Z2056,(R (R Z5510 u23 23) u87 87),Z2056,Z2056⟩,⟨(R u113 Z2924 113),(R Z6853 u30 30),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z392,Z4284,Z392,Z392⟩,⟨Z1503,(R Z5071 u78 78),Z1503,Z1503⟩,⟨(R u107 Z2237 107),Z5708,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u128 Z3188 128),(R Z7138 u30 30),(R u128 Z3188 128),(R u128 Z3188 128)⟩⟩,⟨⟨(R Z747 u16 16),Z4563,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5176 u78 78),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z6044,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨Z3467,(R (R Z7383 u16 16) u80 80),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3761,(R Z7599 u30 30),(R u1 Z92 1)⟩,⟨(R Z1068 u23 23),Z4858,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1972,Z5344,Z1972,Z1972⟩,⟨(R u56 Z2736 56),(R Z6572 u30 30),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z273,Z4100,(R Z7773 u30 30),Z273⟩,⟨Z1316,(R (R Z4973 u23 23) u87 87),Z1316,Z1316⟩,⟨Z2079,(R (R Z5541 u23 23) u87 87),Z2079,Z2079⟩,⟨(R u124 Z2984 124),(R (R Z6930 u16 16) u80 80),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u74 Z500 74),Z4368,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨Z1550,(R Z5095 u78 78),Z1550,Z1550⟩,⟨(R u107 Z2273 107),Z5752,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u128 Z3241 128),(R (R Z7303 u16 16) u80 80),(R u128 Z3241 128),(R u128 Z3241 128)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4670,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1782,Z5207,Z1782,Z1782⟩,⟨(R u113 Z2517 113),(R (R (R Z6248 u16 16) u80 80) u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3531,(R Z7413 u92 92),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z160,Z3830,(R (R Z7649 u88 88) u92 92),Z160⟩,⟨Z1105,Z4897,Z1105,Z1105⟩,⟨Z1991,Z5395,Z1991,Z1991⟩,⟨(R Z2784 u120 120),(R Z6719 u88 88),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z318,(R Z4156 u78 78),Z318,Z318⟩,⟨(R u27 Z1365 27),Z5007,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5564 u23 23) u87 87),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u107 Z3042 107),(R (R Z6973 u30 30) u88 88),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4401 u23 23) u87 87),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u27 Z1579 27),(R Z5118 u78 78),(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u109 Z2315 109),Z5777,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u128 (R Z3314 u120 120) 128),(R (R (R (R Z7334 u16 16) u30 30) u80 80) u88 88),(R u128 (R Z3314 u120 120) 128),(R u128 (R Z3314 u120 120) 128)⟩⟩,⟨⟨Z927,(R (R Z4737 u23 23) u87 87),Z927,Z927⟩,⟨Z1838,(R (R Z5233 u23 23) u87 87),Z1838,Z1838⟩,⟨(R u113 Z2553 113),Z6296,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3614,Z7440,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3671,Z7477,(R u65 Z24 65)⟩,⟨Z995,(R (R Z4770 u23 23) u87 87),Z995,Z995⟩,⟨Z1882,Z5272,Z1882,Z1882⟩,⟨Z2628,(R Z6368 u30 30),Z2628,Z2628⟩⟩,⟨⟨Z192,Z3883,(R Z7689 u92 92),Z192⟩,⟨Z1146,Z4927,Z1146,Z1146⟩,⟨Z2043,Z5441,Z2043,Z2043⟩,⟨(R u56 Z2850 56),Z6801,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z360,Z4220,Z360,Z360⟩,⟨(R Z1489 u30 30),Z5056,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u43 Z2224 43),Z5624,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u109 Z3147 109),(R (R Z7053 u16 16) u80 80),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R u109 Z659 109),Z4534,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z5157 u78 78),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5868,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3439,(R (R (R Z7362 u16 16) u30 30) u80 80),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3718,Z7543,(R u74 (R u65 Z63 65) 74)⟩,⟨Z1019,(R (R Z4818 u23 23) u87 87),Z1019,Z1019⟩,⟨(R u109 Z1931 109),(R (R Z5313 u23 23) u87 87),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2700 49),(R Z6494 u92 92),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u65 Z239 65),Z4032,(R Z7745 u92 92),(R u65 Z239 65)⟩,⟨Z1279,Z4958,Z1279,Z1279⟩,⟨Z2060,(R (R Z5514 u23 23) u87 87),Z2060,Z2060⟩,⟨Z2946,(R Z6892 u30 30),Z2946,Z2946⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4306,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1507,(R Z5078 u78 78),Z1507,Z1507⟩,⟨(R u107 Z2241 107),Z5715,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u128 Z3198 128),Z7160,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨Z761,Z4582,Z761,Z761⟩,⟨Z1755,(R Z5185 u78 78),Z1755,Z1755⟩,⟨(R u49 Z2505 49),Z6112,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3495,(R (R Z7388 u16 16) u80 80),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3765,Z7607,(R u65 Z117 65)⟩,⟨Z1088,Z4863,Z1088,Z1088⟩,⟨Z1979,Z5351,Z1979,Z1979⟩,⟨(R u56 Z2750 56),(R Z6584 u30 30),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z285,Z4120,(R Z7784 u30 30),Z285⟩,⟨Z1340,Z4980,Z1340,Z1340⟩,⟨Z2086,(R (R Z5545 u23 23) u87 87),Z2086,Z2086⟩,⟨(R u124 Z2988 124),(R Z6937 u30 30),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R (R u74 Z507 74) u78 78),(R (R Z4380 u23 23) u87 87),(R (R u74 Z507 74) u78 78),(R (R u74 Z507 74) u78 78)⟩,⟨Z1558,(R (R (R Z5102 u23 23) u78 78) u87 87),Z1558,Z1558⟩,⟨(R u107 Z2277 107),Z5756,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3255,(R (R (R Z7310 u16 16) u80 80) u92 92),Z3255,Z3255⟩⟩,⟨⟨Z883,Z4688,Z883,Z883⟩,⟨(R u43 Z1793 43),Z5215,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2521 113),(R (R (R Z6257 u16 16) u30 30) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3572,Z7421,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z174,Z3847,(R (R Z7655 u30 30) u88 88),Z174⟩,⟨Z1114,(R (R (R Z4907 u23 23) u78 78) u87 87),Z1114,Z1114⟩,⟨Z1995,Z5410,Z1995,Z1995⟩,⟨(R u56 Z2792 56),(R Z6739 u30 30),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨Z331,(R Z4168 u78 78),Z331,Z331⟩,⟨(R u27 Z1369 27),Z5013,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R (R Z2178 u10 10) u46 46),(R (R Z5570 u23 23) u87 87),(R (R Z2178 u10 10) u46 46),(R (R Z2178 u10 10) u46 46)⟩,⟨(R u128 (R u124 Z3090 124) 128),(R Z6982 u92 92),(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩,⟨⟨(R (R Z586 u10 10) u16 16),(R (R Z4414 u23 23) u87 87),(R (R Z586 u10 10) u16 16),(R (R Z586 u10 10) u16 16)⟩,⟨Z1588,(R Z5125 u78 78),Z1588,Z1588⟩,⟨(R u109 Z2320 109),Z5791,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3327,(R (R (R Z7338 u16 16) u80 80) u88 88),Z3327,Z3327⟩⟩,⟨⟨Z933,Z4749,Z933,Z933⟩,⟨Z1853,Z5239,Z1853,Z1853⟩,⟨(R u113 Z2557 113),Z6308,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3618,(R Z7445 u92 92),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3677,(R (R Z7503 u30 30) u88 88),(R u65 Z28 65)⟩,⟨Z999,Z4775,Z999,Z999⟩,⟨Z1887,Z5283,Z1887,Z1887⟩,⟨(R u56 Z2647 56),(R Z6416 u30 30),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z3918 u23 23) u87 87),(R Z7694 u92 92),(R u1 Z200 1)⟩,⟨(R u56 Z1216 56),Z4936,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2048,Z5474,Z2048,Z2048⟩,⟨(R u56 Z2859 56),(R Z6826 u88 88),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z369,Z4246,Z369,Z369⟩,⟨Z1494,(R Z5060 u78 78),Z1494,Z1494⟩,⟨(R u107 Z2228 107),Z5631,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3158,(R (R Z7062 u16 16) u80 80),Z3158,Z3158⟩⟩,⟨⟨(R Z665 u78 78),Z4552,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u128 Z1655 128),(R Z5163 u78 78),(R u128 Z1655 128),(R u128 Z1655 128)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z5984 u88 88),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3455,(R (R (R Z7366 u16 16) u30 30) u80 80),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3733,(R (R Z7569 u30 30) u88 88),(R u65 Z67 65)⟩,⟨(R (R Z1037 u88 88) u92 92),(R (R Z4825 u23 23) u87 87),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1950,(R (R Z5331 u23 23) u87 87),Z1950,Z1950⟩,⟨(R u113 Z2714 113),Z6528,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z261,(R Z4052 u78 78),(R Z7755 u92 92),Z261⟩,⟨(R Z1301 u91 91),Z4964,(R Z1301 u91 91),(R Z1301 u91 91)⟩,⟨Z2064,(R (R Z5520 u23 23) u87 87),Z2064,Z2064⟩,⟨Z2964,(R (R Z6919 u16 16) u80 80),Z2964,Z2964⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R (R Z4316 u23 23) u87 87),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1514,(R Z5082 u78 78),Z1514,Z1514⟩,⟨(R u43 Z2246 43),Z5724,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3209,(R (R (R Z7295 u16 16) u80 80) u88 88),Z3209,Z3209⟩⟩,⟨⟨(R Z773 u80 80),Z4600,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1770,Z5195,Z1770,Z1770⟩,⟨(R u113 Z2509 113),Z6156,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3501,(R Z7399 u88 88),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3789,(R Z7635 u88 88),(R u65 Z127 65)⟩,⟨Z1093,Z4871,Z1093,Z1093⟩,⟨Z1983,Z5372,Z1983,Z1983⟩,⟨Z2770,Z6608,Z2770,Z2770⟩⟩,⟨⟨(R Z294 u78 78),(R Z4130 u78 78),Z7797,(R Z294 u78 78)⟩,⟨(R u74 Z1350 74),Z4986,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R Z2096 u120 120),(R (R Z5551 u23 23) u87 87),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨Z2997,Z6944,Z2997,Z2997⟩⟩,⟨⟨Z512,(R (R Z4384 u23 23) u87 87),Z512,Z512⟩,⟨(R Z1569 u78 78),(R (R (R Z5107 u23 23) u78 78) u87 87),(R Z1569 u78 78),(R Z1569 u78 78)⟩,⟨(R u45 Z2307 45),Z5763,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u128 Z3294 128),(R (R Z7317 u16 16) u80 80),(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩,⟨⟨Z906,Z4704,Z906,Z906⟩,⟨(R u107 Z1815 107),(R (R Z5222 u23 23) u87 87),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2529 49),(R (R Z6268 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3579,(R Z7426 u88 88),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z178,Z3866,(R Z7661 u88 88),Z178⟩,⟨Z1128,(R Z4912 u78 78),Z1128,Z1128⟩,⟨Z2020,(R (R Z5420 u23 23) u87 87),Z2020,Z2020⟩,⟨Z2830,(R (R (R Z6770 u16 16) u30 30) u80 80),Z2830,Z2830⟩⟩,⟨⟨Z344,(R Z4186 u78 78),Z344,Z344⟩,⟨(R u27 Z1386 27),Z5020,(R u27 Z1386 27),(R u27 Z1386 27)⟩,⟨(R u74 Z2200 74),(R (R Z5576 u23 23) u87 87),(R u74 Z2200 74),(R u74 Z2200 74)⟩,⟨(R u45 Z3108 45),(R (R Z6992 u30 30) u92 92),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R (R Z591 u10 10) u16 16),(R (R Z4420 u23 23) u87 87),(R (R Z591 u10 10) u16 16),(R (R Z591 u10 10) u16 16)⟩,⟨Z1608,(R Z5140 u78 78),Z1608,Z1608⟩,⟨(R u109 Z2324 109),Z5806,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3352,(R (R (R Z7343 u16 16) u80 80) u92 92),Z3352,Z3352⟩⟩,⟨⟨Z972,(R Z4753 u78 78),Z972,Z972⟩,⟨Z1862,Z5246,Z1862,Z1862⟩,⟨(R u49 Z2587 49),(R Z6316 u30 30),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3635,(R Z7449 u92 92),Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3649,(R Z7456 u30 30),(R u1 Z8 1)⟩,⟨(R (R Z988 u87 87) u91 91),(R Z4759 u78 78),(R (R Z988 u87 87) u91 91),(R (R Z988 u87 87) u91 91)⟩,⟨Z1873,Z5263,Z1873,Z1873⟩,⟨(R u113 Z2603 113),Z6340,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z184,Z3876,(R Z7674 u88 88),Z184⟩,⟨Z1139,(R Z4919 u78 78),Z1139,Z1139⟩,⟨Z2028,(R (R Z5425 u23 23) u87 87),Z2028,Z2028⟩,⟨(R (R Z2838 u87 87) u120 120),(R Z6781 u88 88),(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩⟩,⟨⟨(R Z351 u87 87),(R (R Z4200 u23 23) u87 87),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u27 Z1419 27),Z5035,(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨(R u43 Z2213 43),Z5603,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u45 Z3121 45),(R Z7003 u30 30),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u45 Z622 45),Z4466,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R Z1622 u87 87),(R Z5148 u78 78),(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u109 Z2356 109),Z5830,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3393,(R (R (R (R Z7353 u16 16) u30 30) u80 80) u92 92),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3688,(R Z7512 u92 92),(R u65 Z34 65)⟩,⟨Z1004,Z4783,Z1004,Z1004⟩,⟨(R u45 Z1898 45),Z5291,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u124 Z2669 124),(R Z6450 u88 88),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z3993 u23 23) u87 87),(R (R Z7733 u30 30) u92 92),(R u65 Z225 65)⟩,⟨(R u56 Z1221 56),Z4945,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2053,Z5498,Z2053,Z2053⟩,⟨(R (R u56 Z2866 56) u64 64),(R Z6848 u30 30),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨Z380,(R (R Z4260 u23 23) u87 87),Z380,Z380⟩,⟨Z1499,(R Z5066 u78 78),Z1499,Z1499⟩,⟨(R u107 Z2234 107),Z5645,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R (R Z3184 u30 30) u46 46) u64 64),(R Z7112 u88 88),(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R (R (R (R Z697 u10 10) u16 16) u30 30) u46 46),Z4560,(R (R (R (R Z697 u10 10) u16 16) u30 30) u46 46),(R (R (R (R Z697 u10 10) u16 16) u30 30) u46 46)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5171 u78 78),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R (R Z2456 u46 46) u64 64),Z6012,(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,⟨Z3463,(R (R Z7373 u16 16) u80 80),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z88,Z3758,Z7586,Z88⟩,⟨Z1042,Z4837,Z1042,Z1042⟩,⟨(R Z1967 u46 46),(R (R Z5338 u23 23) u87 87),(R Z1967 u46 46),(R Z1967 u46 46)⟩,⟨(R u113 Z2726 113),(R Z6556 u92 92),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z269,Z4084,(R Z7766 u92 92),Z269⟩,⟨Z1307,(R (R Z4970 u23 23) u87 87),Z1307,Z1307⟩,⟨(R u56 Z2069 56),(R (R Z5536 u23 23) u87 87),(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R u124 Z2975 124),(R (R Z6924 u16 16) u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u74 Z489 74),Z4350,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨Z1546,(R Z5089 u78 78),Z1546,Z1546⟩,⟨(R u107 Z2270 107),Z5738,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z3236 u64 64),(R (R Z7300 u16 16) u80 80),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4632,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1779,Z5202,Z1779,Z1779⟩,⟨(R u113 Z2514 113),(R (R Z6242 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3521,Z7406,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z152,Z3826,(R (R Z7646 u88 88) u92 92),Z152⟩,⟨Z1099,Z4884,Z1099,Z1099⟩,⟨Z1988,Z5380,Z1988,Z1988⟩,⟨(R Z2781 u120 120),Z6696,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z300,(R Z4140 u78 78),Z7834,Z300⟩,⟨(R u27 Z1361 27),Z5004,(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5559 u23 23) u87 87),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u124 (R u107 Z3031 107) 124),Z6967,(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4394 u23 23) u87 87),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1575,(R (R (R Z5114 u23 23) u78 78) u87 87),Z1575,Z1575⟩,⟨(R (R u45 Z2312 45) u46 46),Z5772,(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩,⟨(R u128 (R u124 Z3303 124) 128),(R (R Z7328 u16 16) u80 80),(R u128 (R u124 Z3303 124) 128),(R u128 (R u124 Z3303 124) 128)⟩⟩,⟨⟨Z923,(R Z4733 u78 78),Z923,Z923⟩,⟨(R u107 Z1830 107),(R (R Z5228 u23 23) u87 87),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2550 113),(R (R Z6281 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3595,(R Z7434 u92 92),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3658,Z7463,(R u65 Z21 65)⟩,⟨Z992,(R Z4766 u78 78),Z992,Z992⟩,⟨Z1878,Z5269,Z1878,Z1878⟩,⟨(R u113 Z2614 113),(R Z6356 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z189,Z3880,(R Z7679 u88 88),Z189⟩,⟨(R Z1143 u88 88),(R (R Z4923 u23 23) u87 87),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2035,Z5432,Z2035,Z2035⟩,⟨(R u56 Z2844 56),Z6788,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z356,Z4212,Z356,Z356⟩,⟨Z1430,Z5045,Z1430,Z1430⟩,⟨(R u43 Z2221 43),Z5615,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u109 Z3141 109),Z7010,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R u45 Z631 45),Z4522,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1630,(R Z5152 u78 78),Z1630,Z1630⟩,⟨(R u109 Z2361 109),Z5855,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3432,(R (R (R Z7358 u16 16) u80 80) u92 92),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3712,(R Z7527 u92 92),(R u1 Z42 1)⟩,⟨Z1008,(R (R Z4815 u23 23) u87 87),Z1008,Z1008⟩,⟨(R u109 Z1924 109),Z5302,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2687 49),(R (R Z6460 u30 30) u88 88),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4008,(R (R Z7738 u30 30) u92 92),(R u65 Z232 65)⟩,⟨(R u27 Z1258 27),(R (R Z4952 u23 23) u87 87),(R u27 Z1258 27),(R u27 Z1258 27)⟩,⟨(R u56 Z2057 56),(R (R Z5511 u23 23) u87 87),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u113 Z2928 113),(R (R Z6885 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4290,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1504,(R Z5072 u78 78),Z1504,Z1504⟩,⟨(R u107 Z2238 107),Z5709,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3191,(R Z7143 u30 30),Z3191,Z3191⟩⟩,⟨⟨(R Z748 u16 16),Z4566,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1731,(R Z5177 u78 78),Z1731,Z1731⟩,⟨(R u128 Z2475 128),(R Z6066 u30 30),(R u128 Z2475 128),(R u128 Z2475 128)⟩,⟨Z3488,(R (R Z7384 u16 16) u80 80),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3762,(R Z7600 u30 30),(R u1 Z100 1)⟩,⟨Z1076,Z4859,Z1076,Z1076⟩,⟨Z1973,Z5346,Z1973,Z1973⟩,⟨(R u56 Z2745 56),(R Z6574 u30 30),(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨Z276,Z4104,(R Z7779 u30 30),Z276⟩,⟨Z1322,(R (R Z4974 u23 23) u87 87),Z1322,Z1322⟩,⟨Z2080,(R (R Z5542 u23 23) u87 87),Z2080,Z2080⟩,⟨(R u124 Z2985 124),Z6933,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u74 Z501 74),(R (R Z4370 u23 23) u87 87),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1552,(R Z5097 u78 78),Z1552,Z1552⟩,⟨(R u124 (R u107 Z2274 107) 124),Z5753,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R u128 Z3242 128),(R (R Z7304 u16 16) u80 80),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4674,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1784,(R (R Z5208 u23 23) u87 87),Z1784,Z1784⟩,⟨(R u113 Z2518 113),(R (R Z6252 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3546,(R Z7414 u30 30),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z164,Z3831,(R (R Z7650 u88 88) u92 92),Z164⟩,⟨Z1107,Z4903,Z1107,Z1107⟩,⟨Z1992,Z5396,Z1992,Z1992⟩,⟨(R Z2786 u120 120),(R (R Z6732 u16 16) u80 80),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R Z323 u23 23),(R Z4158 u78 78),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u27 Z1366 27),Z5010,(R u27 Z1366 27),(R u27 Z1366 27)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5565 u23 23) u87 87),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u128 (R u124 Z3079 124) 128),(R Z6974 u88 88),(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4402 u23 23) u87 87),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1582,(R Z5119 u78 78),Z1582,Z1582⟩,⟨(R u109 Z2316 109),Z5778,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3321,(R (R (R Z7335 u16 16) u80 80) u88 88),Z3321,Z3321⟩⟩,⟨⟨Z930,Z4738,Z930,Z930⟩,⟨Z1841,(R (R Z5234 u23 23) u87 87),Z1841,Z1841⟩,⟨(R u113 Z2554 113),Z6300,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3615,Z7441,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3672,Z7484,(R u65 Z25 65)⟩,⟨Z996,Z4771,Z996,Z996⟩,⟨Z1884,Z5275,Z1884,Z1884⟩,⟨(R u56 Z2634 56),Z6372,(R u56 Z2634 56),(R u56 Z2634 56)⟩⟩,⟨⟨Z193,Z3884,(R Z7690 u92 92),Z193⟩,⟨(R Z1147 u88 88),Z4928,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2044,Z5442,Z2044,Z2044⟩,⟨(R u56 Z2852 56),(R (R Z6819 u88 88) u92 92),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z363,Z4224,Z363,Z363⟩,⟨(R Z1490 u30 30),(R Z5057 u78 78),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u43 Z2225 43),Z5625,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u109 Z3150 109),(R (R Z7054 u16 16) u80 80),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u109 Z660 109),Z4536,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z5158 u78 78),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z5965 u16 16) u80 80),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3451,(R (R (R Z7363 u16 16) u30 30) u80 80),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3719,Z7552,(R u65 Z64 65)⟩,⟨Z1025,(R (R Z4820 u23 23) u87 87),Z1025,Z1025⟩,⟨(R u109 Z1936 109),(R (R Z5327 u23 23) u87 87),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2708 113),(R Z6496 u92 92),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z244,Z4044,(R Z7746 u92 92),Z244⟩,⟨Z1287,Z4959,Z1287,Z1287⟩,⟨(R u56 Z2061 56),(R (R Z5515 u23 23) u87 87),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨Z2952,Z6895,Z2952,Z2952⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4308,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1509,(R Z5079 u78 78),Z1509,Z1509⟩,⟨Z2242,Z5716,Z2242,Z2242⟩,⟨(R u128 Z3199 128),Z7164,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨Z764,Z4584,Z764,Z764⟩,⟨Z1756,(R Z5186 u78 78),Z1756,Z1756⟩,⟨(R u113 Z2506 113),(R Z6136 u30 30),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3496,(R (R Z7389 u16 16) u80 80),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3769,Z7609,(R u65 Z118 65)⟩,⟨(R Z1089 u87 87),Z4866,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1980,Z5363,Z1980,Z1980⟩,⟨Z2754,(R Z6586 u30 30),Z2754,Z2754⟩⟩,⟨⟨Z286,(R Z4124 u78 78),(R Z7787 u30 30),Z286⟩,⟨(R u74 Z1341 74),Z4981,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨Z2088,(R (R Z5546 u23 23) u87 87),Z2088,Z2088⟩,⟨Z2989,Z6938,Z2989,Z2989⟩⟩,⟨⟨(R (R u74 Z508 74) u78 78),(R (R Z4381 u23 23) u87 87),(R (R u74 Z508 74) u78 78),(R (R u74 Z508 74) u78 78)⟩,⟨Z1563,(R (R (R Z5104 u23 23) u78 78) u87 87),Z1563,Z1563⟩,⟨(R u124 (R u107 Z2278 107) 124),Z5759,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨Z3263,(R (R (R Z7311 u16 16) u30 30) u80 80),Z3263,Z3263⟩⟩,⟨⟨Z894,Z4690,Z894,Z894⟩,⟨(R u43 Z1801 43),Z5217,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2525 49),(R (R (R Z6258 u16 16) u30 30) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3574,(R Z7423 u88 88),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z175,Z3849,(R (R Z7656 u30 30) u88 88),Z175⟩,⟨(R Z1121 u30 30),(R Z4908 u78 78),(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨Z1996,Z5411,Z1996,Z1996⟩,⟨(R u56 Z2795 56),Z6745,(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z333,(R Z4172 u78 78),Z333,Z333⟩,⟨(R u27 Z1371 27),Z5014,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R (R Z2180 u10 10) u46 46),(R (R Z5571 u23 23) u87 87),(R (R Z2180 u10 10) u46 46),(R (R Z2180 u10 10) u46 46)⟩,⟨(R u128 (R u124 Z3095 124) 128),(R Z6983 u30 30),(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩,⟨⟨(R (R Z587 u10 10) u16 16),(R (R Z4416 u23 23) u87 87),(R (R Z587 u10 10) u16 16),(R (R Z587 u10 10) u16 16)⟩,⟨(R u27 Z1591 27),(R Z5126 u78 78),(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u109 Z2321 109),Z5795,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3328,(R (R (R Z7339 u16 16) u80 80) u88 88),Z3328,Z3328⟩⟩,⟨⟨Z934,Z4750,Z934,Z934⟩,⟨Z1858,Z5241,Z1858,Z1858⟩,⟨(R u113 Z2558 113),(R Z6310 u92 92),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3619,(R Z7446 u92 92),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3680,(R Z7506 u88 88),(R u65 Z29 65)⟩,⟨Z1000,Z4776,Z1000,Z1000⟩,⟨Z1888,Z5284,Z1888,Z1888⟩,⟨(R Z2652 u60 60),Z6424,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u1 Z206 1),Z3976,(R Z7702 u30 30),(R u1 Z206 1)⟩,⟨(R u56 Z1217 56),(R (R Z4938 u23 23) u87 87),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2049,Z5480,Z2049,Z2049⟩,⟨(R (R u56 Z2861 56) u64 64),(R (R Z6839 u30 30) u92 92),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z372,Z4248,Z372,Z372⟩,⟨Z1495,(R Z5062 u78 78),Z1495,Z1495⟩,⟨(R u107 Z2229 107),Z5636,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z7064 u16 16) u80 80),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R (R (R Z693 u10 10) u16 16) u46 46),Z4554,(R (R (R Z693 u10 10) u16 16) u46 46),(R (R (R Z693 u10 10) u16 16) u46 46)⟩,⟨(R (R (R Z1672 u80 80) u88 88) u92 92),(R Z5164 u78 78),(R (R (R Z1672 u80 80) u88 88) u92 92),(R (R (R Z1672 u80 80) u88 88) u92 92)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z5992 u92 92),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3456,(R (R (R Z7367 u16 16) u30 30) u80 80),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3735,(R Z7570 u88 88),(R u65 Z68 65)⟩,⟨(R Z1038 u88 88),Z4827,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1956,(R (R Z5332 u23 23) u87 87),Z1956,Z1956⟩,⟨(R u113 Z2718 113),(R (R Z6536 u30 30) u92 92),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z262,Z4056,(R Z7757 u92 92),Z262⟩,⟨(R Z1302 u91 91),Z4965,(R Z1302 u91 91),(R Z1302 u91 91)⟩,⟨(R u56 Z2065 56),(R (R Z5532 u23 23) u87 87),(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨Z2965,(R (R (R Z6920 u16 16) u80 80) u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z4326,(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨Z1515,(R Z5083 u78 78),Z1515,Z1515⟩,⟨(R u43 Z2247 43),Z5727,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3211,(R (R Z7296 u16 16) u80 80),Z3211,Z3211⟩⟩,⟨⟨(R Z774 u80 80),Z4616,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1771,Z5197,Z1771,Z1771⟩,⟨(R u113 Z2510 113),(R (R Z6234 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3505,Z7400,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3794,(R Z7637 u88 88),(R u65 Z128 65)⟩,⟨(R Z1094 u87 87),Z4875,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1984,Z5373,Z1984,Z1984⟩,⟨Z2777,Z6624,Z2777,Z2777⟩⟩,⟨⟨(R Z295 u78 78),(R Z4132 u78 78),Z7805,(R Z295 u78 78)⟩,⟨Z1351,Z4989,Z1351,Z1351⟩,⟨(R Z2098 u120 120),(R (R Z5553 u23 23) u87 87),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨Z2999,Z6960,Z2999,Z2999⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4386 u23 23) u87 87),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1570 u78 78),(R (R (R Z5108 u23 23) u78 78) u87 87),(R Z1570 u78 78),(R Z1570 u78 78)⟩,⟨(R u45 Z2308 45),Z5766,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u128 (R u124 Z3296 124) 128),(R (R (R Z7320 u16 16) u80 80) u88 88),(R u128 (R u124 Z3296 124) 128),(R u128 (R u124 Z3296 124) 128)⟩⟩,⟨⟨Z907,Z4706,Z907,Z907⟩,⟨(R u107 Z1818 107),(R (R Z5224 u23 23) u87 87),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2530 49),(R (R Z6272 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3582,(R Z7428 u88 88),Z3582,Z3582⟩⟩⟩,⟨⟨⟨Z179,Z3868,(R Z7662 u88 88),Z179⟩,⟨Z1129,(R Z4913 u78 78),Z1129,Z1129⟩,⟨Z2021,(R (R Z5421 u23 23) u87 87),Z2021,Z2021⟩,⟨(R Z2834 u120 120),(R (R Z6771 u16 16) u80 80),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R Z347 u87 87),(R Z4188 u78 78),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u27 Z1414 27),Z5023,(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u74 Z2201 74),(R (R Z5579 u23 23) u87 87),(R u74 Z2201 74),(R u74 Z2201 74)⟩,⟨(R u45 Z3113 45),(R Z6995 u92 92),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R u74 Z593 74),Z4426,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1614,(R Z5141 u78 78),Z1614,Z1614⟩,⟨(R u109 Z2325 109),Z5809,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3357,(R (R (R Z7344 u16 16) u30 30) u80 80),Z3357,Z3357⟩⟩,⟨⟨(R (R Z983 u87 87) u91 91),(R (R (R Z4754 u23 23) u78 78) u87 87),(R (R Z983 u87 87) u91 91),(R (R Z983 u87 87) u91 91)⟩,⟨Z1863,Z5258,Z1863,Z1863⟩,⟨(R u49 Z2588 49),Z6320,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3637,(R Z7450 u92 92),Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3652,(R Z7457 u30 30),(R u1 Z18 1)⟩,⟨Z989,(R Z4760 u78 78),Z989,Z989⟩,⟨Z1875,Z5266,Z1875,Z1875⟩,⟨(R u113 Z2604 113),Z6342,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z185,Z3877,(R Z7675 u88 88),Z185⟩,⟨Z1140,(R Z4920 u78 78),Z1140,Z1140⟩,⟨Z2029,(R (R Z5426 u23 23) u87 87),Z2029,Z2029⟩,⟨(R Z2839 u87 87),Z6782,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R Z352 u87 87),Z4202,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u27 Z1421 27),Z5036,(R u27 Z1421 27),(R u27 Z1421 27)⟩,⟨(R u43 Z2214 43),Z5607,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u109 Z3134 109),(R Z7004 u30 30),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u45 Z625 45),Z4468,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R (R Z1623 u87 87) u91 91),(R Z5149 u78 78),(R (R Z1623 u87 87) u91 91),(R (R Z1623 u87 87) u91 91)⟩,⟨(R u109 Z2357 109),Z5837,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3395,(R (R (R Z7354 u16 16) u80 80) u92 92),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3707,Z7516,(R u1 Z38 1)⟩,⟨Z1005,(R (R Z4785 u23 23) u87 87),Z1005,Z1005⟩,⟨(R u45 Z1904 45),Z5296,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u124 Z2674 124),(R (R Z6454 u88 88) u92 92),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z3994 u23 23) u87 87),(R (R Z7735 u30 30) u92 92),(R u65 Z226 65)⟩,⟨(R Z1222 u23 23),Z4946,(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2054,Z5501,Z2054,Z2054⟩,⟨(R u49 Z2898 49),(R Z6851 u30 30),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨Z383,Z4270,Z383,Z383⟩,⟨Z1500,(R Z5067 u78 78),Z1500,Z1500⟩,⟨(R u107 Z2235 107),Z5646,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u128 Z3185 128),(R Z7114 u88 88),(R u128 Z3185 128),(R u128 Z3185 128)⟩⟩,⟨⟨Z724,Z4561,Z724,Z724⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5172 u78 78),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R (R Z2457 u16 16) u46 46),Z6024,(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,⟨Z3464,(R (R Z7374 u16 16) u80 80),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3759,(R Z7593 u92 92),(R u1 Z89 1)⟩,⟨(R Z1064 u23 23),Z4849,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨(R Z1968 u46 46),(R (R Z5339 u23 23) u87 87),(R Z1968 u46 46),(R Z1968 u46 46)⟩,⟨Z2731,(R Z6562 u92 92),Z2731,Z2731⟩⟩,⟨⟨Z270,Z4088,(R Z7769 u30 30),Z270⟩,⟨Z1309,(R (R Z4971 u23 23) u87 87),Z1309,Z1309⟩,⟨Z2076,(R (R Z5537 u23 23) u87 87),Z2076,Z2076⟩,⟨(R u124 Z2976 124),(R (R Z6926 u16 16) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u74 Z495 74),Z4352,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨Z1547,(R Z5091 u78 78),Z1547,Z1547⟩,⟨(R u124 (R u107 Z2271 107) 124),Z5741,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨Z3237,(R (R Z7301 u16 16) u80 80),Z3237,Z3237⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4644,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1780,Z5203,Z1780,Z1780⟩,⟨(R u113 Z2515 113),(R (R Z6244 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3524,Z7409,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z158,Z3827,(R (R Z7647 u88 88) u92 92),Z158⟩,⟨Z1101,Z4888,Z1101,Z1101⟩,⟨Z1989,Z5381,Z1989,Z1989⟩,⟨(R Z2782 u120 120),Z6713,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z309,(R Z4150 u78 78),Z7837,Z309⟩,⟨(R u27 Z1362 27),Z5005,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5560 u23 23) u87 87),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u124 (R u107 Z3033 107) 124),(R Z6971 u88 88),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4396 u23 23) u87 87),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1576,(R Z5116 u78 78),Z1576,Z1576⟩,⟨(R u109 Z2313 109),Z5773,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u128 Z3306 128),(R (R (R Z7332 u16 16) u80 80) u88 88),(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩,⟨⟨Z924,Z4734,Z924,Z924⟩,⟨Z1833,(R (R Z5229 u23 23) u87 87),Z1833,Z1833⟩,⟨(R u113 Z2551 113),(R (R Z6284 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3596,Z7437,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3665,Z7465,(R u65 Z22 65)⟩,⟨Z993,(R Z4767 u78 78),Z993,Z993⟩,⟨Z1879,Z5270,Z1879,Z1879⟩,⟨(R u113 Z2617 113),Z6358,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z190,Z3881,(R Z7682 u88 88),Z190⟩,⟨(R Z1144 u88 88),Z4924,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2038,Z5435,Z2038,Z2038⟩,⟨(R u56 Z2846 56),(R Z6794 u88 88),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z357,Z4216,Z357,Z357⟩,⟨(R Z1439 u60 60),Z5046,(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u43 Z2222 43),Z5616,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u109 Z3143 109),Z7023,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u45 Z634 45),Z4524,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R Z1646 u16 16) u30 30),(R Z5155 u78 78),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u109 Z2363 109),Z5856,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3433,(R (R (R Z7359 u16 16) u80 80) u92 92),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3713,(R Z7529 u92 92),(R u1 Z45 1)⟩,⟨Z1009,(R (R Z4816 u23 23) u87 87),Z1009,Z1009⟩,⟨(R u109 Z1925 109),Z5306,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u49 Z2688 49),(R Z6464 u88 88),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z233 65),Z4010,(R Z7743 u92 92),(R u65 Z233 65)⟩,⟨(R u27 Z1266 27),Z4953,(R u27 Z1266 27),(R u27 Z1266 27)⟩,⟨Z2058,(R (R Z5512 u23 23) u87 87),Z2058,Z2058⟩,⟨(R u113 Z2937 113),Z6887,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z402 u88 88),Z4294,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1505,(R (R (R Z5074 u23 23) u78 78) u87 87),Z1505,Z1505⟩,⟨(R u107 Z2239 107),Z5710,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u128 Z3195 128),Z7155,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨(R Z749 u16 16),Z4568,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1742,(R Z5181 u78 78),Z1742,Z1742⟩,⟨(R Z2483 u80 80),(R Z6068 u30 30),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3489,(R (R Z7385 u16 16) u80 80),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3763,(R Z7601 u30 30),(R u65 Z115 65)⟩,⟨Z1077,Z4860,Z1077,Z1077⟩,⟨Z1975,Z5347,Z1975,Z1975⟩,⟨(R u56 Z2748 56),(R Z6576 u30 30),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z277,Z4116,(R Z7782 u30 30),Z277⟩,⟨Z1338,(R (R Z4977 u23 23) u87 87),Z1338,Z1338⟩,⟨Z2082,(R (R Z5543 u23 23) u87 87),Z2082,Z2082⟩,⟨(R u124 Z2986 124),Z6935,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u74 Z505 74),(R (R Z4372 u23 23) u87 87),(R u74 Z505 74),(R u74 Z505 74)⟩,⟨Z1554,(R Z5100 u78 78),Z1554,Z1554⟩,⟨(R u107 Z2275 107),Z5754,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u128 Z3244 128),(R (R Z7305 u16 16) u80 80),(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4676,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u43 Z1789 43),Z5209,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2519 113),(R (R (R Z6254 u16 16) u80 80) u92 92),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3547,Z7415,Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z172,Z3842,(R (R Z7653 u30 30) u88 88),Z172⟩,⟨Z1108,(R Z4904 u78 78),Z1108,Z1108⟩,⟨Z1993,Z5401,Z1993,Z1993⟩,⟨Z2787,Z6734,Z2787,Z2787⟩⟩,⟨⟨Z328,(R Z4160 u78 78),Z328,Z328⟩,⟨(R u27 Z1367 27),Z5011,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2155,(R (R Z5566 u23 23) u87 87),Z2155,Z2155⟩,⟨(R u128 (R u124 Z3083 124) 128),(R Z6976 u88 88),(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨(R Z559 u91 91),(R (R Z4403 u23 23) u87 87),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u27 Z1584 27),(R Z5120 u78 78),(R u27 Z1584 27),(R u27 Z1584 27)⟩,⟨(R u109 Z2317 109),Z5788,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3322,(R (R (R Z7336 u16 16) u80 80) u88 88),Z3322,Z3322⟩⟩,⟨⟨Z931,Z4741,Z931,Z931⟩,⟨Z1849,Z5236,Z1849,Z1849⟩,⟨(R u113 Z2555 113),(R Z6304 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3616,Z7442,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3674,Z7486,(R u65 Z26 65)⟩,⟨Z997,Z4773,Z997,Z997⟩,⟨Z1885,Z5276,Z1885,Z1885⟩,⟨(R u56 Z2635 56),Z6376,(R u56 Z2635 56),(R u56 Z2635 56)⟩⟩,⟨⟨Z194,Z3885,(R Z7691 u92 92),Z194⟩,⟨(R u56 Z1214 56),Z4929,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2046,Z5459,Z2046,Z2046⟩,⟨(R u56 Z2853 56),(R (R Z6820 u30 30) u88 88),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z365,Z4232,Z365,Z365⟩,⟨Z1492,(R Z5058 u78 78),Z1492,Z1492⟩,⟨(R u107 Z2226 107),Z5627,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u109 Z3151 109),(R (R (R Z7056 u16 16) u80 80) u88 88),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u109 Z663 109),Z4548,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5159 u78 78),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z5968 u16 16) u80 80),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3452,(R (R (R Z7364 u16 16) u30 30) u80 80),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3722,(R Z7567 u88 88),(R u65 Z65 65)⟩,⟨Z1031,(R (R Z4821 u23 23) u87 87),Z1031,Z1031⟩,⟨Z1939,(R (R Z5329 u23 23) u87 87),Z1939,Z1939⟩,⟨(R u113 Z2712 113),Z6511,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z247,Z4046,(R Z7752 u92 92),Z247⟩,⟨Z1290,Z4960,Z1290,Z1290⟩,⟨Z2062,(R (R Z5516 u23 23) u87 87),Z2062,Z2062⟩,⟨Z2953,Z6898,Z2953,Z2953⟩⟩,⟨⟨Z406,Z4310,Z406,Z406⟩,⟨Z1510,(R Z5080 u78 78),Z1510,Z1510⟩,⟨(R u43 Z2243 43),Z5720,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u128 Z3200 128),(R (R Z7293 u16 16) u80 80),(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩,⟨⟨Z767,Z4586,Z767,Z767⟩,⟨Z1768,(R Z5192 u78 78),Z1768,Z1768⟩,⟨(R u113 Z2507 113),Z6144,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3498,(R (R Z7392 u16 16) u80 80),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3773,Z7628,(R u65 Z125 65)⟩,⟨(R Z1090 u87 87),Z4867,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1981,Z5368,Z1981,Z1981⟩,⟨Z2768,(R Z6588 u30 30),Z2768,Z2768⟩⟩,⟨⟨Z289,(R Z4126 u78 78),(R Z7788 u30 30),Z289⟩,⟨Z1342,Z4982,Z1342,Z1342⟩,⟨Z2090,(R (R Z5549 u23 23) u87 87),Z2090,Z2090⟩,⟨Z2990,Z6940,Z2990,Z2990⟩⟩,⟨⟨(R (R u74 Z510 74) u78 78),(R (R Z4382 u23 23) u87 87),(R (R u74 Z510 74) u78 78),(R (R u74 Z510 74) u78 78)⟩,⟨(R Z1566 u78 78),(R (R (R Z5105 u23 23) u78 78) u87 87),(R Z1566 u78 78),(R Z1566 u78 78)⟩,⟨(R u45 Z2303 45),Z5760,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u128 (R u124 Z3291 124) 128),(R (R Z7314 u16 16) u80 80),(R u128 (R u124 Z3291 124) 128),(R u128 (R u124 Z3291 124) 128)⟩⟩,⟨⟨Z904,Z4692,Z904,Z904⟩,⟨(R u43 Z1804 43),Z5220,(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨(R u49 Z2526 49),(R (R (R Z6260 u16 16) u30 30) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3575,(R (R Z7424 u88 88) u92 92),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z176,Z3854,(R (R Z7657 u30 30) u88 88),Z176⟩,⟨Z1126,(R Z4910 u78 78),Z1126,Z1126⟩,⟨Z2017,Z5417,Z2017,Z2017⟩,⟨Z2804,(R (R (R Z6767 u16 16) u80 80) u88 88),Z2804,Z2804⟩⟩,⟨⟨Z335,(R Z4182 u78 78),Z335,Z335⟩,⟨(R u27 Z1383 27),Z5015,(R u27 Z1383 27),(R u27 Z1383 27)⟩,⟨(R u74 Z2196 74),(R (R Z5572 u23 23) u87 87),(R u74 Z2196 74),(R u74 Z2196 74)⟩,⟨(R u124 (R Z3102 u92 92) 124),Z6986,(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩⟩,⟨⟨(R (R Z588 u10 10) u16 16),(R (R Z4418 u23 23) u87 87),(R (R Z588 u10 10) u16 16),(R (R Z588 u10 10) u16 16)⟩,⟨Z1601,(R Z5138 u78 78),Z1601,Z1601⟩,⟨(R u109 Z2322 109),Z5796,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3339,(R (R (R Z7340 u16 16) u80 80) u88 88),Z3339,Z3339⟩⟩,⟨⟨Z936,(R Z4751 u78 78),Z936,Z936⟩,⟨Z1859,Z5242,Z1859,Z1859⟩,⟨Z2575,(R Z6312 u92 92),Z2575,Z2575⟩,⟨Z3620,(R Z7447 u92 92),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3682,(R Z7507 u88 88),(R u65 Z30 65)⟩,⟨Z1001,Z4777,Z1001,Z1001⟩,⟨Z1889,Z5285,Z1889,Z1889⟩,⟨(R u124 Z2662 124),Z6428,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u1 Z207 1),(R Z3980 u78 78),Z7708,(R u1 Z207 1)⟩,⟨Z1218,Z4939,Z1218,Z1218⟩,⟨Z2050,Z5483,Z2050,Z2050⟩,⟨(R (R u56 Z2862 56) u64 64),(R Z6843 u92 92),(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨(R Z377 u16 16),Z4250,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1496,(R Z5063 u78 78),Z1496,Z1496⟩,⟨(R u107 Z2230 107),Z5638,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R Z7065 u16 16) u80 80),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R (R (R (R Z694 u10 10) u16 16) u30 30) u46 46),Z4556,(R (R (R (R Z694 u10 10) u16 16) u30 30) u46 46),(R (R (R (R Z694 u10 10) u16 16) u30 30) u46 46)⟩,⟨Z1678,(R Z5165 u78 78),Z1678,Z1678⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z5994 u30 30),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3458,(R (R (R Z7368 u16 16) u30 30) u80 80),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3739,(R Z7574 u88 88),(R u74 (R u65 Z69 65) 74)⟩,⟨(R Z1039 u92 92),Z4830,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1959,(R (R Z5333 u23 23) u87 87),Z1959,Z1959⟩,⟨(R u113 Z2719 113),(R Z6540 u92 92),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z263,(R (R Z4065 u23 23) u87 87),(R Z7759 u92 92),Z263⟩,⟨(R Z1304 u91 91),(R (R Z4966 u23 23) u87 87),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u56 Z2066 56),(R (R Z5533 u23 23) u87 87),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R Z2968 u60 60),(R (R Z6921 u16 16) u80 80),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u65 Z446 65),Z4328,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1516,(R Z5086 u78 78),Z1516,Z1516⟩,⟨(R u43 Z2249 43),Z5730,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R Z3232 u64 64),(R (R (R Z7297 u16 16) u80 80) u92 92),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z775 u80 80),Z4617,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1772,Z5198,Z1772,Z1772⟩,⟨(R u113 Z2511 113),(R (R Z6236 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3506,(R Z7401 u92 92),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3799,(R Z7641 u88 88),(R u65 Z130 65)⟩,⟨Z1095,Z4876,Z1095,Z1095⟩,⟨Z1985,Z5375,Z1985,Z1985⟩,⟨Z2778,Z6660,Z2778,Z2778⟩⟩,⟨⟨(R Z297 u78 78),(R (R (R Z4134 u23 23) u78 78) u87 87),Z7810,(R Z297 u78 78)⟩,⟨(R u74 Z1352 74),Z4990,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R Z2099 u120 120),(R (R Z5554 u23 23) u87 87),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R u43 Z3016 43),(R Z6961 u92 92),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u43 (R u27 Z522 27) 43),(R (R Z4388 u23 23) u87 87),(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨(R Z1571 u78 78),(R (R (R Z5109 u23 23) u78 78) u87 87),(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R u45 Z2309 45),Z5767,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u128 (R u124 Z3297 124) 128),(R (R (R Z7322 u16 16) u80 80) u92 92),(R u128 (R u124 Z3297 124) 128),(R u128 (R u124 Z3297 124) 128)⟩⟩,⟨⟨Z920,Z4708,Z920,Z920⟩,⟨(R u107 Z1819 107),(R (R Z5225 u23 23) u87 87),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2531 49),(R (R Z6276 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3587,(R Z7429 u88 88),Z3587,Z3587⟩⟩⟩,⟨⟨⟨Z180,Z3873,(R Z7664 u88 88),Z180⟩,⟨Z1130,(R Z4914 u78 78),Z1130,Z1130⟩,⟨Z2022,(R (R Z5422 u23 23) u87 87),Z2022,Z2022⟩,⟨(R (R Z2835 u87 87) u120 120),(R (R Z6773 u16 16) u80 80),(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩,⟨⟨Z348,Z4190,Z348,Z348⟩,⟨(R u27 Z1415 27),Z5027,(R u27 Z1415 27),(R u27 Z1415 27)⟩,⟨Z2202,(R (R Z5580 u23 23) u87 87),Z2202,Z2202⟩,⟨(R u45 Z3115 45),(R Z6997 u92 92),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u74 Z606 74),Z4430,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R (R Z1619 u87 87) u91 91),(R Z5143 u78 78),(R (R Z1619 u87 87) u91 91),(R (R Z1619 u87 87) u91 91)⟩,⟨(R u109 Z2326 109),Z5816,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3375,(R (R Z7347 u16 16) u80 80),Z3375,Z3375⟩⟩,⟨⟨(R (R Z984 u87 87) u91 91),(R Z4755 u78 78),(R (R Z984 u87 87) u91 91),(R (R Z984 u87 87) u91 91)⟩,⟨Z1866,Z5259,Z1866,Z1866⟩,⟨(R u49 Z2591 49),Z6328,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3639,(R Z7451 u92 92),Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3653,(R Z7458 u30 30),(R u65 Z19 65)⟩,⟨Z990,(R Z4761 u78 78),Z990,Z990⟩,⟨Z1876,Z5267,Z1876,Z1876⟩,⟨(R u113 Z2605 113),Z6344,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z186,Z3878,(R Z7676 u88 88),Z186⟩,⟨Z1141,Z4921,Z1141,Z1141⟩,⟨Z2032,(R (R Z5429 u23 23) u87 87),Z2032,Z2032⟩,⟨(R u56 Z2841 56),(R Z6783 u92 92),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z353,Z4204,Z353,Z353⟩,⟨Z1424,Z5040,Z1424,Z1424⟩,⟨(R u43 Z2216 43),Z5609,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u109 Z3137 109),(R Z7005 u30 30),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u45 Z627 45),Z4514,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R (R Z1624 u87 87) u91 91),(R Z5150 u78 78),(R (R Z1624 u87 87) u91 91),(R (R Z1624 u87 87) u91 91)⟩,⟨(R u109 Z2358 109),Z5842,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3397,(R (R (R Z7356 u16 16) u80 80) u92 92),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3708,(R Z7525 u92 92),(R u1 Z39 1)⟩,⟨Z1006,(R (R Z4799 u23 23) u87 87),Z1006,Z1006⟩,⟨Z1913,Z5297,Z1913,Z1913⟩,⟨(R Z2677 u120 120),(R (R Z6456 u88 88) u92 92),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z3996 u23 23) u87 87),(R (R Z7736 u30 30) u92 92),(R u65 Z227 65)⟩,⟨Z1254,Z4947,Z1254,Z1254⟩,⟨(R u56 Z2055 56),Z5502,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u49 Z2902 49),(R Z6852 u30 30),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z386,Z4280,Z386,Z386⟩,⟨Z1501,(R Z5068 u78 78),Z1501,Z1501⟩,⟨(R u107 Z2236 107),Z5652,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u128 Z3186 128),(R Z7119 u30 30),(R u128 Z3186 128),(R u128 Z3186 128)⟩⟩,⟨⟨(R Z746 u16 16),Z4562,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5173 u78 78),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R Z6040 u16 16) u80 80),(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,⟨Z3465,(R (R Z7380 u16 16) u80 80),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3760,(R Z7595 u92 92),(R u1 Z91 1)⟩,⟨(R Z1065 u23 23),Z4854,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1970,Z5341,Z1970,Z1970⟩,⟨Z2734,(R Z6564 u92 92),Z2734,Z2734⟩⟩,⟨⟨Z271,Z4092,(R Z7770 u30 30),Z271⟩,⟨Z1311,(R (R Z4972 u23 23) u87 87),Z1311,Z1311⟩,⟨Z2077,(R (R Z5540 u23 23) u87 87),Z2077,Z2077⟩,⟨(R u124 Z2983 124),(R (R Z6928 u16 16) u80 80),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u74 Z499 74),Z4366,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨Z1549,(R Z5094 u78 78),Z1549,Z1549⟩,⟨(R u107 Z2272 107),Z5742,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u128 Z3239 128),(R (R Z7302 u16 16) u80 80),(R u128 Z3239 128),(R u128 Z3239 128)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4648,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1781,Z5206,Z1781,Z1781⟩,⟨(R u113 Z2516 113),(R (R (R Z6246 u16 16) u80 80) u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3525,Z7412,Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z159,Z3829,(R (R Z7648 u88 88) u92 92),Z159⟩,⟨Z1102,Z4896,Z1102,Z1102⟩,⟨Z1990,Z5388,Z1990,Z1990⟩,⟨(R Z2783 u120 120),(R (R Z6715 u16 16) u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z315,(R Z4152 u78 78),Z7843,Z315⟩,⟨(R u27 Z1364 27),Z5006,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5561 u23 23) u87 87),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u107 Z3037 107),(R (R Z6972 u88 88) u92 92),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4400 u23 23) u87 87),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u27 Z1578 27),(R Z5117 u78 78),(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u109 Z2314 109),Z5774,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u128 (R u124 Z3309 124) 128),(R (R (R (R Z7333 u16 16) u80 80) u88 88) u92 92),(R u128 (R u124 Z3309 124) 128),(R u128 (R u124 Z3309 124) 128)⟩⟩,⟨⟨Z926,Z4736,Z926,Z926⟩,⟨Z1837,(R (R Z5230 u23 23) u87 87),Z1837,Z1837⟩,⟨(R u113 Z2552 113),(R (R Z6288 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3613,Z7438,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3668,Z7466,(R u65 Z23 65)⟩,⟨Z994,Z4768,Z994,Z994⟩,⟨Z1880,Z5271,Z1880,Z1880⟩,⟨Z2626,(R Z6364 u92 92),Z2626,Z2626⟩⟩,⟨⟨Z191,Z3882,(R Z7683 u88 88),Z191⟩,⟨(R Z1145 u88 88),Z4926,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2041,Z5438,Z2041,Z2041⟩,⟨(R u56 Z2847 56),(R Z6796 u92 92),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z359,Z4218,Z359,Z359⟩,⟨Z1466,Z5050,Z1466,Z1466⟩,⟨(R u43 Z2223 43),Z5617,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u109 Z3145 109),Z7024,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u109 Z657 109),Z4530,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R Z1647 u30 30) u64 64),(R Z5156 u78 78),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R Z2381 u78 78),Z5862,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3434,(R (R (R Z7360 u16 16) u80 80) u92 92),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3716,(R Z7535 u30 30),(R u65 Z62 65)⟩,⟨Z1018,(R (R Z4817 u23 23) u87 87),Z1018,Z1018⟩,⟨(R u109 Z1930 109),Z5312,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2694 49),(R Z6476 u88 88),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u65 Z237 65),Z4012,(R Z7744 u92 92),(R u65 Z237 65)⟩,⟨(R u27 Z1267 27),Z4957,(R u27 Z1267 27),(R u27 Z1267 27)⟩,⟨(R u56 Z2059 56),(R (R Z5513 u23 23) u87 87),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨Z2942,(R Z6889 u88 88),Z2942,Z2942⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4296,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1506,(R Z5077 u78 78),Z1506,Z1506⟩,⟨(R u107 Z2240 107),Z5712,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u128 Z3197 128),Z7159,(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨Z750,Z4572,Z750,Z750⟩,⟨Z1754,(R Z5182 u78 78),Z1754,Z1754⟩,⟨(R u49 Z2496 49),(R (R Z6108 u16 16) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3491,(R (R Z7386 u16 16) u80 80),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3764,Z7606,(R u65 Z116 65)⟩,⟨Z1078,Z4861,Z1078,Z1078⟩,⟨Z1976,Z5350,Z1976,Z1976⟩,⟨(R u56 Z2749 56),(R Z6582 u30 30),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z283,Z4118,(R Z7783 u30 30),Z283⟩,⟨(R u74 Z1339 74),(R (R Z4978 u23 23) u87 87),(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨Z2084,(R (R Z5544 u23 23) u87 87),Z2084,Z2084⟩,⟨(R u124 Z2987 124),(R Z6936 u92 92),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R (R u74 Z506 74) u78 78),(R (R Z4378 u23 23) u87 87),(R (R u74 Z506 74) u78 78),(R (R u74 Z506 74) u78 78)⟩,⟨Z1556,(R Z5101 u78 78),Z1556,Z1556⟩,⟨(R u124 (R u107 Z2276 107) 124),Z5755,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u128 Z3246 128),(R (R (R Z7308 u16 16) u80 80) u88 88),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4686,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u43 Z1792 43),Z5211,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2520 113),(R (R (R Z6256 u16 16) u80 80) u92 92),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3553,Z7419,Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z173,Z3843,(R (R Z7654 u30 30) u88 88),Z173⟩,⟨Z1111,(R Z4905 u78 78),Z1111,Z1111⟩,⟨Z1994,Z5402,Z1994,Z1994⟩,⟨(R u56 Z2789 56),(R Z6736 u88 88),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨Z330,(R Z4166 u78 78),Z330,Z330⟩,⟨(R u27 Z1368 27),Z5012,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R (R Z2177 u10 10) u46 46),(R (R Z5567 u23 23) u87 87),(R (R Z2177 u10 10) u46 46),(R (R Z2177 u10 10) u46 46)⟩,⟨(R u128 (R u124 Z3089 124) 128),(R Z6978 u88 88),(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨Z565,(R (R Z4404 u23 23) u87 87),Z565,Z565⟩,⟨(R u27 Z1585 27),(R Z5122 u78 78),(R u27 Z1585 27),(R u27 Z1585 27)⟩,⟨(R u109 Z2319 109),Z5789,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3325,(R (R (R Z7337 u16 16) u80 80) u88 88),Z3325,Z3325⟩⟩,⟨⟨Z932,Z4743,Z932,Z932⟩,⟨Z1850,Z5237,Z1850,Z1850⟩,⟨(R u113 Z2556 113),Z6306,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3617,(R (R Z7444 u30 30) u92 92),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3675,(R (R Z7502 u88 88) u92 92),(R u65 Z27 65)⟩,⟨Z998,Z4774,Z998,Z998⟩,⟨Z1886,Z5280,Z1886,Z1886⟩,⟨(R u56 Z2640 56),Z6380,(R u56 Z2640 56),(R u56 Z2640 56)⟩⟩,⟨⟨(R u1 Z195 1),Z3886,(R Z7693 u92 92),(R u1 Z195 1)⟩,⟨Z1215,Z4935,Z1215,Z1215⟩,⟨Z2047,Z5463,Z2047,Z2047⟩,⟨(R u56 Z2856 56),(R Z6824 u88 88),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z366,Z4236,Z366,Z366⟩,⟨Z1493,(R (R (R Z5059 u23 23) u78 78) u87 87),Z1493,Z1493⟩,⟨(R u107 Z2227 107),Z5630,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3153,(R (R (R Z7058 u16 16) u80 80) u92 92),Z3153,Z3153⟩⟩,⟨⟨(R u109 Z664 109),Z4550,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R Z5160 u78 78),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5972,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3454,(R (R (R Z7365 u16 16) u30 30) u80 80),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3724,(R (R Z7568 u88 88) u92 92),(R u74 (R u65 Z66 65) 74)⟩,⟨(R (R Z1036 u88 88) u92 92),(R (R Z4824 u23 23) u87 87),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1943,(R (R Z5330 u23 23) u87 87),Z1943,Z1943⟩,⟨(R u113 Z2713 113),Z6526,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z258,Z4048,(R Z7754 u92 92),Z258⟩,⟨Z1299,Z4961,Z1299,Z1299⟩,⟨(R u56 Z2063 56),(R (R Z5519 u23 23) u87 87),(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨Z2963,(R (R Z6917 u16 16) u80 80),Z2963,Z2963⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R (R Z4314 u23 23) u87 87),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1513,(R Z5081 u78 78),Z1513,Z1513⟩,⟨(R u43 Z2244 43),Z5723,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3202,(R (R Z7294 u16 16) u80 80),Z3202,Z3202⟩⟩,⟨⟨(R Z772 u80 80),Z4588,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1769,(R (R Z5194 u23 23) u87 87),Z1769,Z1769⟩,⟨(R u113 Z2508 113),Z6148,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3500,(R (R Z7393 u16 16) u80 80),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3774,(R (R Z7633 u88 88) u92 92),(R u65 Z126 65)⟩,⟨(R Z1091 u87 87),Z4868,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1982,Z5371,Z1982,Z1982⟩,⟨Z2769,(R Z6592 u30 30),Z2769,Z2769⟩⟩,⟨⟨Z292,(R Z4128 u78 78),(R Z7791 u30 30),Z292⟩,⟨(R u74 Z1343 74),Z4985,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨Z2093,(R (R Z5550 u23 23) u87 87),Z2093,Z2093⟩,⟨Z2991,Z6942,Z2991,Z2991⟩⟩,⟨⟨(R (R u74 Z511 74) u78 78),(R (R Z4383 u23 23) u87 87),(R (R u74 Z511 74) u78 78),(R (R u74 Z511 74) u78 78)⟩,⟨(R Z1568 u78 78),(R (R (R Z5106 u23 23) u78 78) u87 87),(R Z1568 u78 78),(R Z1568 u78 78)⟩,⟨(R u45 Z2306 45),Z5761,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u128 Z3293 128),(R (R Z7316 u16 16) u80 80),(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩,⟨⟨Z905,Z4702,Z905,Z905⟩,⟨Z1807,Z5221,Z1807,Z1807⟩,⟨(R u49 Z2528 49),(R (R Z6264 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3578,(R (R Z7425 u30 30) u88 88),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z177,Z3861,(R Z7660 u88 88),Z177⟩,⟨Z1127,(R Z4911 u78 78),Z1127,Z1127⟩,⟨Z2018,(R (R Z5418 u23 23) u87 87),Z2018,Z2018⟩,⟨Z2827,(R (R (R Z6769 u16 16) u80 80) u92 92),Z2827,Z2827⟩⟩,⟨⟨Z341,(R Z4184 u78 78),Z341,Z341⟩,⟨(R u27 Z1385 27),Z5019,(R u27 Z1385 27),(R u27 Z1385 27)⟩,⟨(R u74 Z2199 74),(R (R Z5575 u23 23) u87 87),(R u74 Z2199 74),(R u74 Z2199 74)⟩,⟨Z3105,Z6990,Z3105,Z3105⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4419 u23 23) u87 87),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1602,(R Z5139 u78 78),Z1602,Z1602⟩,⟨(R u109 Z2323 109),Z5797,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3351,(R (R (R Z7341 u16 16) u80 80) u88 88),Z3351,Z3351⟩⟩,⟨⟨(R Z959 u23 23),(R Z4752 u78 78),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1860,Z5245,Z1860,Z1860⟩,⟨(R u49 Z2579 49),(R Z6314 u30 30),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3633,(R Z7448 u92 92),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3683,(R Z7508 u88 88),(R u65 Z31 65)⟩,⟨Z1002,Z4779,Z1002,Z1002⟩,⟨Z1890,Z5287,Z1890,Z1890⟩,⟨(R u124 Z2663 124),Z6432,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u1 Z213 1),Z3982,Z7716,(R u1 Z213 1)⟩,⟨(R u56 Z1219 56),Z4942,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2051,Z5487,Z2051,Z2051⟩,⟨(R (R u56 Z2864 56) u64 64),(R Z6844 u92 92),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨(R Z378 u16 16),Z4252,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1497,(R Z5064 u78 78),Z1497,Z1497⟩,⟨(R u107 Z2232 107),Z5641,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),Z7071,(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R (R (R Z695 u16 16) u30 30) u46 46),Z4557,(R (R (R Z695 u16 16) u30 30) u46 46),(R (R (R Z695 u16 16) u30 30) u46 46)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5167 u78 78),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z5996 u30 30),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3460,(R (R Z7370 u16 16) u80 80),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3741,(R Z7576 u88 88),(R u74 (R u65 Z70 65) 74)⟩,⟨(R (R Z1040 u88 88) u92 92),Z4833,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R Z1964 u46 46),(R (R Z5334 u23 23) u87 87),(R Z1964 u46 46),(R Z1964 u46 46)⟩,⟨(R u113 Z2720 113),(R Z6552 u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z267,(R (R Z4067 u23 23) u87 87),(R Z7761 u92 92),Z267⟩,⟨Z1305,(R (R Z4968 u23 23) u87 87),Z1305,Z1305⟩,⟨Z2067,(R (R Z5534 u23 23) u87 87),Z2067,Z2067⟩,⟨(R Z2970 u60 60),(R (R (R Z6922 u16 16) u80 80) u92 92),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u65 Z449 65),Z4334,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1517,(R Z5087 u78 78),Z1517,Z1517⟩,⟨(R u43 Z2251 43),Z5731,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R Z3234 u64 64),(R (R (R Z7298 u16 16) u30 30) u80 80),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z776,Z4619,Z776,Z776⟩,⟨Z1774,Z5199,Z1774,Z1774⟩,⟨(R u113 Z2512 113),(R (R Z6238 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3517,(R Z7402 u30 30),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z141,Z3800,(R (R (R Z7643 u30 30) u88 88) u92 92),Z141⟩,⟨Z1096,Z4878,Z1096,Z1096⟩,⟨Z1986,Z5376,Z1986,Z1986⟩,⟨Z2779,Z6676,Z2779,Z2779⟩⟩,⟨⟨(R Z298 u78 78),(R (R (R Z4135 u23 23) u78 78) u87 87),Z7813,(R Z298 u78 78)⟩,⟨(R u74 Z1353 74),Z5002,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R Z2100 u120 120),(R (R Z5557 u23 23) u87 87),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R u43 (R u27 Z3018 27) 43),(R Z6962 u30 30),(R u43 (R u27 Z3018 27) 43),(R u43 (R u27 Z3018 27) 43)⟩⟩,⟨⟨(R u43 (R u27 Z531 27) 43),(R (R Z4390 u23 23) u87 87),(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨Z1572,(R (R (R Z5110 u23 23) u78 78) u87 87),Z1572,Z1572⟩,⟨(R u45 Z2310 45),Z5768,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u128 Z3300 128),(R (R (R Z7323 u16 16) u30 30) u80 80),(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩,⟨⟨Z921,Z4730,Z921,Z921⟩,⟨(R u107 Z1827 107),(R (R Z5226 u23 23) u87 87),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2532 49),(R (R Z6278 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3589,(R Z7430 u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z181,Z3874,(R Z7665 u88 88),Z181⟩,⟨Z1131,(R Z4915 u78 78),Z1131,Z1131⟩,⟨Z2025,(R (R Z5423 u23 23) u87 87),Z2025,Z2025⟩,⟨(R (R Z2836 u87 87) u120 120),(R (R Z6776 u16 16) u80 80),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨(R Z349 u87 87),Z4192,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u27 Z1416 27),Z5028,(R u27 Z1416 27),(R u27 Z1416 27)⟩,⟨(R u43 Z2210 43),(R (R Z5586 u23 23) u87 87),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u45 Z3117 45),(R Z6999 u92 92),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z4434,(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R (R Z1620 u87 87) u91 91),(R Z5146 u78 78),(R (R Z1620 u87 87) u91 91),(R (R Z1620 u87 87) u91 91)⟩,⟨(R u109 Z2327 109),Z5818,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3388,(R (R Z7349 u16 16) u80 80),Z3388,Z3388⟩⟩,⟨⟨(R Z985 u87 87),(R Z4757 u78 78),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1869,Z5260,Z1869,Z1869⟩,⟨Z2600,Z6332,Z2600,Z2600⟩,⟨Z3641,(R Z7454 u30 30),Z3641,Z3641⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33567 ok33567)
